import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s21832 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 954857689941966892) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424759972) (lf 8043708259921224646714) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 882803394639970342) (lf 14430134423) (lf 14430134423)) (lf 114852675792889672658288700)) (node (node (lf 14228553880) (lf 1080977171206242382) (lf 14228553880) (lf 14228553880)) (node (lf 12685107381) (lf 88521021685786) (lf 12685107381) (lf 12685107381)) (lf 8389369941) (lf 3490079)) (node (node (lf 34636696870927) (lf 6198817661073102192664) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026937276696404162) (lf 111061681373258) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1876131) (lf 3514795)) (node (node (lf 19998916654) (lf 8043555122140730982430) (lf 19998916654) (lf 19998916654)) (node (lf 122609439694991) (lf 1098986071285202966) (lf 122609439694991) (lf 122609439694991)) (lf 16846315731) (lf 837759151089598488))) (node (node (node (lf 237585) (lf 1080959579020197934) (lf 237585) (lf 237585)) (node (lf 1515577) (lf 9372026969911710318676) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 945864786552963142) (lf 14564384969) (lf 14564384969)) (lf 17114816703)) (node (node (lf 117659959230615) (lf 1144052854756982908) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228309023) (lf 115459727441953) (lf 4228309023) (lf 4228309023)) (lf 1826911) (lf 3277107)) (node (node (lf 8191210140627843104918) (lf 6420178592157042720796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 115461875368018) (lf 110514274869385) (lf 110514274869385)) (lf 16712081577) (lf 3473785)) (node (node (lf 11879702671) (lf 8855274911780210950174) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 1125990077131866138) (lf 7583965201) (lf 7583965201)) (lf 139104664461493) (lf 900809546141335580))) (node (node (node (lf 113809185431691) (lf 1116992774085738550) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622837) (lf 134151224230004) (lf 16711622837) (lf 16711622837)) (lf 50033349713947) (lf 3482023)) (node (node (lf 50031738724379) (lf 8043483056850111528976) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 17248583788) (lf 516145) (lf 516145)) (lf 17114587351) (lf 3424585)) (node (node (lf 125906229502117) (lf 8855211860285916020764) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 738675010813771790) (lf 120410416455883) (lf 120410416455883)) (lf 1639378441600868428) (lf 3441023)) (node (node (lf 11879702701) (lf 9372080983420424912926) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 9224281848650087874586) (lf 185823505596499) (lf 185823505596499)) (lf 136355683942582) (lf 878296495940796446))) (node (node (node (lf 10035389090458612408334) (lf 918844288233209928) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 855787295844221082) (lf 82470620110870) (lf 855787295844221082) (lf 855787295844221082)) (lf 138003407855819) (lf 3473689)) (node (node (lf 981871590655615114) (lf 9297933711458680799248) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105533) (lf 90169484050446) (lf 2105533) (lf 2105533)) (lf 1827025) (lf 3424597)) (node (node (lf 162731479400489) (lf 9297996768450533867548) (lf 162731479400489) (lf 162731479400489)) (node (lf 1695823) (lf 738675011350642710) (lf 1695823) (lf 1695823)) (lf 139653681889454) (lf 837759150552727568)) (node (node (lf 837769598330101922) (lf 9371783754641110941742) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 14832804037) (lf 1125997774384349234) (lf 14832804037) (lf 14832804037)) (lf 1702429936701104186) (lf 1134996726899245086)))) (node (node (node (node (lf 110511187435657) (lf 1116987276527599660) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239992635415) (lf 9150566947541339553850) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1126007670123216934) (lf 1777753) (lf 1777753)) (lf 139105067245757)) (node (node (lf 47830836387863) (lf 1135023665269669972) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 1125988427864424474) (lf 12685058221) (lf 12685058221)) (lf 8389369885) (lf 3457321)) (node (node (lf 86441664369572614550798358) (lf 7379409281792660979736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 137449960439930) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1990819) (lf 3375473)) (node (node (lf 103365905588388) (lf 9297942726354516951070) (lf 103365905588388) (lf 103365905588388)) (node (lf 13893165199) (lf 9224263832052555104278) (lf 13893165199) (lf 13893165199)) (lf 68727597867093) (lf 927831143637172248))) (node (node (node (lf 630813) (lf 900818892459933748) (lf 630813) (lf 630813)) (node (lf 8120639543) (lf 9298276025712291807322) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 945866985576218698) (lf 16711885013) (lf 16711885013)) (lf 1056895)) (node (node (lf 10330573028833030774806) (lf 6420151563962208682000) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341855) (lf 141304022728826) (lf 8523341855) (lf 8523341855)) (lf 6376087583) (lf 3424565)) (node (node (lf 270367) (lf 7600770212876601507868) (lf 270367) (lf 270367)) (node (lf 13490512009) (lf 909835985507401798) (lf 13490512009) (lf 13490512009)) (lf 136355549839528) (lf 3219847)) (node (node (lf 855780697969049742) (lf 8043681222930297585694) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 9224119719063502241818) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618382004) (lf 927848736091652124))) (node (node (node (lf 96217938911371) (lf 900822190994817082) (lf 96217938911371) (lf 96217938911371)) (node (lf 1531963) (lf 725164211931660302) (lf 1531963) (lf 1531963)) (lf 104576584825608357357895706) (lf 3211535)) (node (node (lf 1270064576834273307) (lf 6420178585559972954128) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 466993) (lf 1157536168196784198) (lf 466993) (lf 466993)) (lf 17114587295) (lf 3260747)) (node (node (lf 1026919682631049378) (lf 8043564128240474112028) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8634058124478226456770) (lf 747687707626749966) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16175161551) (lf 734170311808974864)) (node (node (lf 11879686313) (lf 9371765739143089799212) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970819895490) (lf 107763280936998) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 13872528070710125068344) (lf 837759151492251678))) (node (node (node (lf 114910844559497) (lf 1117002669690388552) (lf 114910844559497) (lf 114910844559497)) (node (lf 1126003273486450842) (lf 1157559254720086038) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9224371956933029675210) (lf 3244315)) (node (node (lf 1286173) (lf 8043618164838932889616) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 90170020921366) (lf 1450145) (lf 1450145)) (lf 1810641) (lf 3473751)) (node (node (lf 11879653543) (lf 8855419025868775440412) (lf 11879653543) (lf 11879653543)) (node (lf 12322848423588720623686) (lf 7748326147769501958166) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 1657395039200477232) (lf 963859940119330832)) (node (node (lf 1089973376620322978) (lf 9371864822732938641460) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 47834326425623) (lf 13154680940) (lf 47834326425623) (lf 47834326425623)) (lf 139105067032763) (lf 900812295390167080)))) (node (node (node (node (lf 109961364504713) (lf 819750800632234030) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639127) (lf 9372026963314640552008) (lf 12416639127) (lf 12416639127)) (node (lf 5973401625) (lf 891820490304831538) (lf 5973401625) (lf 5973401625)) (lf 1153060609204125884)) (node (node (lf 1252047977422454807) (lf 1144031964036055126) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091053) (lf 141299190890546) (lf 16980091053) (lf 16980091053)) (lf 14832853149) (lf 3195179)) (node (node (lf 105014032031895) (lf 9371657641756916432920) (lf 105014032031895) (lf 105014032031895)) (node (lf 117661167575234) (lf 909818393321357350) (lf 117661167575234) (lf 117661167575234)) (lf 1876133) (lf 3482023)) (node (node (lf 12617883812) (lf 8043600158137004769310) (lf 12617883812) (lf 12617883812)) (node (lf 5436465229) (lf 747687708432056346) (lf 5436465229) (lf 5436465229)) (lf 1675405039931916340) (lf 1144003925751349272))) (node (node (node (lf 25840603766799) (lf 981883685752750132) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 137449759055994) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 1126015368717877330) (lf 16711884953) (lf 16711884953)) (lf 2105599)) (node (node (lf 119307280507017) (lf 6346382602065745772560) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325179) (lf 1157540564095877158) (lf 17114325179) (lf 17114325179)) (lf 8523604047) (lf 3375425)) (node (node (lf 1319071) (lf 8855148809891132719132) (lf 1319071) (lf 1319071)) (node (lf 14027399305) (lf 1126008767621578822) (lf 14027399305) (lf 14027399305)) (lf 1117024664285675688) (lf 3342715)) (node (node (lf 3288719377) (lf 8043744273325080887326) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 9002812833374113513498) (lf 16174948553) (lf 16174948553)) (lf 16712098007) (lf 981874339434151964))) (node (node (node (lf 783713206245908618) (lf 963872585778118714) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949019) (lf 107761669251086) (lf 67623924949019) (lf 67623924949019)) (lf 138003542139083) (lf 3457297)) (node (node (lf 120407194837147) (lf 7822131135164449013776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564861) (lf 1098987168514752545) (lf 1564861) (lf 1564861)) (lf 778273) (lf 3408207)) (node (node (lf 1324087980348211239) (lf 7379535384781250838556) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1679437) (lf 945846091231412238) (lf 1679437) (lf 1679437)) (lf 16174932143) (lf 734173610343907344)) (node (node (lf 16174686377) (lf 8043699245025388494892) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230546) (lf 91270471843878) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2040025) (lf 927831144039825438))) (node (node (node (lf 936845490254913672) (lf 963882481382768716) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094124077) (lf 1157522971104264218) (lf 4094124077) (lf 4094124077)) (lf 9224362949183415074970) (lf 3391773)) (node (node (lf 12684861595) (lf 6346382606463792283672) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 1125982379342512150) (lf 1614019) (lf 1614019)) (lf 2105561) (lf 3490139)) (node (node (lf 12416524453) (lf 9372026939125384740892) (lf 12416524453) (lf 12416524453)) (node (lf 14027448523) (lf 107763146604566) (lf 14027448523) (lf 14027448523)) (lf 16174948529) (lf 878287699444989976)) (node (node (lf 1387172460931514421) (lf 9371846809433940754486) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14564384979) (lf 108862657888326) (lf 14564384979) (lf 14564384979)) (lf 9372081034555501134042) (lf 981877088682983464)))) (node (node (node (node (lf 10403045515) (lf 927837191689322542) (lf 10403045515) (lf 10403045515)) (node (lf 12819292327) (lf 9372062994310682837068) (lf 12819292327) (lf 12819292327)) (node (lf 8120901705) (lf 7748524321546269409330) (lf 8120901705) (lf 8120901705)) (lf 14093889002893577273406)) (node (node (lf 118209782161559) (lf 1144046257687216240) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341807) (lf 108862657576993) (lf 4228341807) (lf 4228341807)) (lf 16980353229) (lf 3326251)) (node (node (lf 122608365592731) (lf 9372026936926361485336) (lf 122608365592731) (lf 122608365592731)) (node (lf 180325813190729) (lf 107764086014002) (lf 180325813190729) (lf 180325813190729)) (lf 581671) (lf 3375481)) (node (node (lf 3154436111) (lf 7600896314765679738910) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 909817295017689114) (lf 5436448841) (lf 5436448841)) (lf 139104933028053) (lf 774708756574732316))) (node (node (node (lf 1215997190170869775) (lf 927841589735833654) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639145) (lf 91270270746662) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195859) (lf 9224281872839343685702) (lf 67626341195859) (lf 67626341195859)) (lf 3187075)) (node (node (lf 7969822190145161576584) (lf 7526974222785304559632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819226783) (lf 1157562555134066738) (lf 12819226783) (lf 12819226783)) (lf 14967070927) (lf 3506497)) (node (node (lf 1351843) (lf 6862963500321660567580) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 6567716508253387145230) (lf 50033081294923) (lf 50033081294923)) (lf 68727060930637) (lf 3506557)) (node (node (lf 7583703085) (lf 9371927861033094037534) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 7453376403172240179226) (lf 1728595) (lf 1728595)) (lf 16309215415) (lf 1134996726765027356))) (node (node (node (lf 927837191354310794) (lf 1116994973108994106) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001394393243) (lf 90170020077590) (lf 138001394393243) (lf 138001394393243)) (lf 122610245066907) (lf 3277079)) (node (node (lf 102815008776331) (lf 6862963493724590800912) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105535) (lf 141303619682412) (lf 2105535) (lf 2105535)) (lf 663585) (lf 3277139)) (node (node (lf 100067236438178) (lf 7896044218846057807900) (lf 100067236438178) (lf 100067236438178)) (node (lf 990906280989769924) (lf 9224263827654508593166) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654084772046) (lf 878296495001272336)) (node (node (lf 168228903354419) (lf 9372026947921477763116) (lf 168228903354419) (lf 168228903354419)) (node (lf 14295916741) (lf 891810593760657458) (lf 14295916741) (lf 14295916741)) (lf 69827377979483) (lf 981874339568369694))) (node (node (node (lf 14295670941) (lf 1135019267223158860) (lf 14295670941) (lf 14295670941)) (node (lf 4094074909) (lf 909811792090505242) (lf 4094074909) (lf 4094074909)) (lf 6241869901) (lf 3359007)) (node (node (lf 1302559) (lf 7526974227183351070744) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 91270472073254) (lf 117111747322053) (lf 117111747322053)) (lf 9445732885817342951584) (lf 3408225)) (node (node (lf 6789194545579406164104) (lf 6862963501421172195358) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609439695047) (lf 1125990076863430678) (lf 122609439695047) (lf 122609439695047)) (lf 16443662515) (lf 878296495538143256)) (node (node (lf 16443154611) (lf 9372062982216054931510) (lf 16443154611) (lf 16443154611)) (node (lf 122609976631495) (lf 1126010968523882570) (lf 122609976631495) (lf 122609976631495)) (lf 9372076526007534436538) (lf 837764099630121004))))) (node (node (node (node (node (lf 1597579) (lf 963864889196724268) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 8043735281518988918842) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 9224173768856100552742) (lf 14967038151) (lf 14967038151)) (lf 114852675792889672121417788)) (node (node (lf 14228553884) (lf 1135020366734786638) (lf 14228553884) (lf 14228553884)) (node (lf 12685107373) (lf 141297579819034) (lf 12685107373) (lf 12685107373)) (lf 6241820701) (lf 3522847)) (node (node (lf 52231030431771) (lf 6346391613663047041048) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026937276964839618) (lf 115459727884370) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1990891) (lf 3539297)) (node (node (lf 1417261) (lf 8855211861385427648542) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 1126007669049475094) (lf 13893197967) (lf 13893197967)) (lf 16846315699) (lf 878304192119652376))) (node (node (node (lf 3020136465) (lf 1116988376039227438) (lf 3020136465) (lf 3020136465)) (node (lf 3825655861) (lf 9372026971011221946454) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 108864805371974) (lf 16711885015) (lf 16711885015)) (lf 2089183)) (node (node (lf 963870386419859607) (lf 5756068777307456864272) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341879) (lf 11006738465) (lf 8523341879) (lf 8523341879)) (lf 6376087639) (lf 3309875)) (node (node (lf 8191210140627843104910) (lf 6641539521041959993372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399367) (lf 13154451564) (lf 14027399367) (lf 14027399367)) (lf 16174882985) (lf 3506553)) (node (node (lf 105015105872015) (lf 9150422816960100646942) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 6567788572444494970906) (lf 14027448525) (lf 14027448525)) (lf 139104664330421) (lf 900827138327379996))) (node (node (node (lf 96217938927759) (lf 1135007172595253302) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416524441) (lf 141303619846260) (lf 12416524441) (lf 12416524441)) (lf 67626072694811) (lf 3514795)) (node (node (lf 50031738740763) (lf 8855139796094808195088) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 141303620337780) (lf 516129) (lf 516129)) (lf 14967038111) (lf 3457353)) (node (node (lf 810742502202319010) (lf 9371720694350722990108) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113813212455051) (lf 7453178238191565750286) (lf 113813212455051) (lf 113813212455051)) (lf 1639378441600868396) (lf 3473791)) (node (node (lf 11879702697) (lf 9371765736944066543656) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 9224317877447106904090) (lf 120410953392339) (lf 120410953392339)) (lf 139654621479094) (lf 783715955963707422))) (node (node (node (lf 97316511015049) (lf 954873083104755784) (lf 97316511015049) (lf 97316511015049)) (node (lf 1126004373065261234) (lf 88520753250326) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 120410684874907) (lf 3490073)) (node (node (lf 981886983952629915) (lf 9371720687753653223440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515697) (lf 891790800672309262) (lf 1515697) (lf 1515697)) (lf 2105567) (lf 3490133)) (node (node (lf 92919941079177) (lf 9371783744745506291740) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139599) (lf 882790199426498582) (lf 44535523139599) (lf 44535523139599)) (lf 1974385) (lf 900809545336029200)) (node (node (lf 8929061901273753084066) (lf 9298077843139431333934) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443416773) (lf 108864805830726) (lf 16443416773) (lf 16443416773)) (lf 1702428837122097210) (lf 1144003926154002462)))) (node (node (node (node (lf 110512261177481) (lf 1135001675037114412) (lf 110512261177481) (lf 110512261177481)) (node (lf 101717107957927) (lf 9298140900131284402234) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 7748542329347709157414) (lf 5973401685) (lf 5973401685)) (lf 1153060609606975708)) (node (node (lf 47832447000599) (lf 1144030864524427348) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 1157562553523453978) (lf 12685058205) (lf 12685058205)) (lf 14832853205) (lf 3506473)) (node (node (lf 86441664369572614550798350) (lf 8043492068447412797464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393167559) (lf 801732002264268838) (lf 118211393167559) (lf 118211393167559)) (lf 1089999767986520226) (lf 3408241)) (node (node (lf 103365905588388) (lf 6862999530218191224862) (lf 103365905588388) (lf 103365905588388)) (node (lf 14966972559) (lf 7748542320551616135190) (lf 14966972559) (lf 14966972559)) (lf 68727597867061) (lf 954852741401444376))) (node (node (node (lf 630829) (lf 918833290969448500) (lf 630829) (lf 630829)) (node (lf 3825639465) (lf 9372063014101892137072) (lf 3825639465) (lf 3825639465)) (node (lf 14564368537) (lf 1126010970671366218) (lf 14564368537) (lf 14564368537)) (lf 1056893)) (node (node (lf 10330573028833030774806) (lf 6862873421732043227152) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325111) (lf 107763279904801) (lf 12819325111) (lf 12819325111)) (lf 6376054863) (lf 3506485)) (node (node (lf 270365) (lf 7822131141761518780444) (lf 270365) (lf 270365)) (node (lf 14027399365) (lf 945864782526431302) (lf 14027399365) (lf 14027399365)) (lf 131956697792680) (lf 3244411)) (node (node (lf 1450033) (lf 8043699237328807100446) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 882803393834663962) (lf 14027432137) (lf 14027432137)) (lf 9150688575524852891828) (lf 954852741669879836))) (node (node (node (lf 113810124955787) (lf 918836589504331834) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254906427) (lf 1157509776159227918) (lf 8254906427) (lf 8254906427)) (lf 121510733439179) (lf 3244303)) (node (node (lf 1270064576834289691) (lf 6641539514444890226704) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 466977) (lf 945864778902454305) (lf 466977) (lf 466977)) (lf 778333) (lf 3293515)) (node (node (lf 1368103) (lf 8855220867485170778140) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 107763146539022) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175161519) (lf 878285499884830736)) (node (node (lf 11879686289) (lf 7527109346167288709164) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954113218) (lf 891803996690890790) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1693423836756377656) (lf 878304192522305566))) (node (node (node (lf 936836693155233928) (lf 1135017068199903304) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126004372998078618) (lf 1125988427595989014) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8191345281055680184474) (lf 3277083)) (node (node (lf 4093878299) (lf 9371864802941729341456) (lf 4093878299) (lf 4093878299)) (node (lf 2105521) (lf 747680010642702358) (lf 2105521) (lf 2105521)) (lf 2105565) (lf 3539287)) (node (node (lf 12416524455) (lf 9150566931048665137180) (lf 12416524455) (lf 12416524455)) (node (lf 12322848423588720623630) (lf 9224065673668950442006) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 13577380161132188794928) (lf 981874338628845584)) (node (node (lf 1482805) (lf 9298140896832749518900) (lf 1482805) (lf 1482805)) (node (lf 12617996333166656897046) (lf 137452108152954) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 140204578791643) (lf 918826693899681832)))) (node (node (node (node (lf 109962438246537) (lf 837765199141748782) (lf 109962438246537) (lf 109962438246537)) (node (lf 100617327796375) (lf 9371900864724097204300) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 107764085784626) (lf 5973385289) (lf 5973385289)) (lf 2089087)) (node (node (lf 10256777044239291973655) (lf 1135026963804553306) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16980091037) (lf 13154680865) (lf 16980091037) (lf 16980091037)) (lf 14832804045) (lf 3244331)) (node (node (lf 122606218076311) (lf 7896026202248525037592) (lf 122606218076311) (lf 122606218076311)) (node (lf 117661570228418) (lf 945847190340386854) (lf 117661570228418) (lf 117661570228418)) (lf 16443547845) (lf 3506545)) (node (node (lf 103365905588388) (lf 9297978755151535980574) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465225) (lf 801730903960600602) (lf 5436465225) (lf 5436465225)) (lf 1675407238955171892) (lf 734173611149213724))) (node (node (node (lf 43432789811215) (lf 1144013272338382900) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 88520753479702) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 137452107808876) (lf 1794139) (lf 1794139)) (lf 2105597)) (node (node (lf 119309428007063) (lf 6420169578360718196752) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 141298385125414) (lf 12819292335) (lf 12819292335)) (lf 6375989279) (lf 3408193)) (node (node (lf 1319069) (lf 9150296715071022415900) (lf 1319069) (lf 1319069)) (node (lf 14564270217) (lf 1126015364691345490) (lf 14564270217) (lf 14564270217)) (lf 2056427) (lf 3391869)) (node (node (lf 7583703087) (lf 8855419026968287068190) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 909834887203733530) (lf 14027399313) (lf 14027399313)) (lf 17114800343) (lf 981891931620196380))) (node (node (node (lf 927828394321764490) (lf 981886984287633466) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8254873627) (lf 891790796242821134) (lf 8254873627) (lf 8254873627)) (lf 138003542139035) (lf 3490065)) (node (node (lf 102814874558603) (lf 8043492064049366286352) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564857) (lf 1098987169387544646) (lf 1564857) (lf 1564857)) (lf 761889) (lf 3440975)) (node (node (lf 100617059377319) (lf 7527109337371195686940) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315497035) (lf 90169483821070) (lf 7315497035) (lf 7315497035)) (lf 17114685647) (lf 878288798419763216)) (node (node (lf 16174686353) (lf 9298077842039919706156) (lf 16174686353) (lf 16174686353)) (node (lf 1531287651155116117) (lf 1098969579550310438) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 2039993) (lf 927848736225869854))) (node (node (node (lf 12147990681) (lf 981896879892283468) (lf 12147990681) (lf 12147990681)) (node (lf 4094124061) (lf 107762945310746) (lf 4094124061) (lf 4094124061)) (lf 9224371956382669815962) (lf 3440925)) (node (node (lf 14832345243) (lf 6420169582758764707864) (lf 14832345243) (lf 14832345243)) (node (lf 1630403) (lf 90170289356826) (lf 1630403) (lf 1630403)) (lf 1777825) (lf 3539291)) (node (node (lf 11342749833) (lf 6346436652957855711262) (lf 11342749833) (lf 11342749833)) (node (lf 114912858300559) (lf 891802896239738902) (lf 114912858300559) (lf 114912858300559)) (lf 2007283) (lf 734173610880778264)) (node (node (lf 12416622771) (lf 9371864823832450269238) (lf 12416622771) (lf 12416622771)) (node (lf 14564384967) (lf 1098987171736354886) (lf 14564384967) (lf 14564384967)) (lf 9372081034555501134010) (lf 1144006675268616232)))) (node (node (node (node (lf 13624270987) (lf 954858789453594670) (lf 13624270987) (lf 13624270987)) (node (lf 12819292311) (lf 9372081008709192351820) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 9002902918560800620594) (lf 5973286937) (lf 5973286937)) (lf 1720445434923302974)) (node (node (lf 118209782210711) (lf 1144046259834699888) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341791) (lf 141300533067846) (lf 4228341791) (lf 4228341791)) (lf 14832738461) (lf 3457327)) (node (node (lf 122606218043535) (lf 9372062965723380514840) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455614661) (lf 891810591881609266) (lf 114912455614661) (lf 114912455614661)) (lf 16175112361) (lf 3408249)) (node (node (lf 11142112670088899641358) (lf 7822257243650597011486) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965261) (lf 945846092036718618) (lf 7583965261) (lf 7583965261)) (lf 139104933028021) (lf 783715955829489692))) (node (node (node (lf 1216014783430770703) (lf 927848737836482614) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639129) (lf 97867340513330) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195851) (lf 9002956972751445442630) (lf 67626341195851) (lf 67626341195851)) (lf 3350935)) (node (node (lf 1269787) (lf 7600761199080276983824) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 111063828348961) (lf 17114325167) (lf 17114325167)) (lf 17114587355) (lf 3522881)) (node (node (lf 1368227) (lf 7379472334386467536924) (lf 1368227) (lf 1368227)) (node (lf 181424653697099) (lf 882787999866339342) (lf 181424653697099) (lf 181424653697099)) (lf 68727060930605) (lf 3359103)) (node (node (lf 3288670225) (lf 9298239963929923944478) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 7748524308352129875994) (lf 50033618231379) (lf 50033618231379)) (lf 17114521783) (lf 1144003926019784732))) (node (node (node (lf 1187857) (lf 1135009371618508858) (lf 1187857) (lf 1187857)) (node (lf 138001528610995) (lf 1157522970835828758) (lf 138001528610995) (lf 138001528610995)) (lf 138003676356811) (lf 3375385)) (node (node (lf 120407194820747) (lf 7527046280379342618640) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548473) (lf 137449758998636) (lf 1548473) (lf 1548473)) (lf 106390194915959185433296928) (lf 3293523)) (node (node (lf 1384489) (lf 8043618171436002656284) (lf 1384489) (lf 1384489)) (node (lf 990906280989769924) (lf 7748542316153569624078) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654084772014) (lf 783715955024183312)) (node (node (lf 168229171789875) (lf 9372080991117006307372) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443416787) (lf 909824992270172210) (lf 16443416787) (lf 16443416787)) (lf 69827377979451) (lf 981891931754414110))) (node (node (node (lf 12080873624) (lf 1144026466477916236) (lf 12080873624) (lf 12080873624)) (node (lf 8389107765) (lf 909815645750247450) (lf 8389107765) (lf 8389107765)) (lf 8389369947) (lf 3408159)) (node (node (lf 17044242358287) (lf 7600761203478323494936) (lf 17044242358287) (lf 17044242358287)) (node (lf 125908377247941) (lf 97867541839922) (lf 125908377247941) (lf 125908377247941)) (lf 1925349) (lf 3440993)) (node (node (lf 3959808045) (lf 7379472335485979164702) (lf 3959808045) (lf 3959808045)) (node (lf 13893198023) (lf 882796796496363542) (lf 13893198023) (lf 13893198023)) (lf 2056435) (lf 783715955561054232)) (node (node (lf 12416622757) (lf 9372080996614564446262) (lf 12416622757) (lf 12416622757)) (node (lf 14967038163) (lf 115459727654994) (lf 14967038163) (lf 14967038163)) (lf 2072701) (lf 900814494413422636))))) (node (node (node (node (node (lf 13020446858) (lf 981879287706239020) (lf 13020446858) (lf 13020446858)) (node (lf 31339772796967) (lf 8043744288718243676218) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 891820489499525158) (lf 14430036119) (lf 14430036119)) (lf 114852675792886373586534460)) (node (node (lf 1237015) (lf 1144027565989544014) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 1098966830100152346) (lf 12685107357) (lf 12685107357)) (lf 8389369933) (lf 3211559)) (node (node (lf 86440483642843358226989070) (lf 6420178589958019465240) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 47834058006599) (lf 11006967916) (lf 47834058006599) (lf 47834058006599)) (lf 1925283) (lf 3178861)) (node (node (lf 7315267629) (lf 6862972508620426952734) (lf 7315267629) (lf 7315267629)) (node (lf 14966972615) (lf 7453376400973216923670) (lf 14966972615) (lf 14966972615)) (lf 16309182643) (lf 900809545872900120))) (node (node (node (lf 5167620113) (lf 1144009973803499566) (lf 5167620113) (lf 5167620113)) (node (lf 3825655849) (lf 9298239996915272777818) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 1098987173883838534) (lf 14564384921) (lf 14564384921)) (lf 2089151)) (node (node (lf 117659959279767) (lf 5829855753602429288464) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228243487) (lf 17248321644) (lf 4228243487) (lf 4228243487)) (lf 6376087631) (lf 3326259)) (node (node (lf 8191210140627843072142) (lf 6862900449926877265948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14564270279) (lf 134153573040244) (lf 14564270279) (lf 14564270279)) (lf 16711753897) (lf 3539321)) (node (node (lf 11745419407) (lf 9297996769550045495326) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 7453232287984164061210) (lf 14027448521) (lf 14027448521)) (lf 9298276040563618513108) (lf 918823944650850332))) (node (node (node (lf 113810124972175) (lf 1144014371850010678) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 137449759113338) (lf 16711622809) (lf 16711622809)) (lf 67626072629275) (lf 3547567)) (node (node (lf 1270046982769180699) (lf 9371648630159615164432) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1056831) (lf 141304022990970) (lf 1056831) (lf 1056831)) (lf 17114587343) (lf 3490121)) (node (node (lf 1026915284316102818) (lf 6862972507520915324956) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 120410282221707) (lf 7748326143371455447054) (lf 120410282221707) (lf 120410282221707)) (lf 1639378441399271468) (lf 3506559)) (node (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 981902380739748034) (lf 9224470999834437779482) (lf 981902380739748034) (lf 981902380739748034)) (lf 139654218825910) (lf 810737553727979550))) (node (node (node (lf 114908697059465) (lf 963880282359513160) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227824150620029082) (lf 141297311383574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 138003407855771) (lf 3522841)) (node (node (lf 981886983818403978) (lf 9371765723749927010320) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515681) (lf 1098956383531728910) (lf 1515681) (lf 1515681)) (lf 1826977) (lf 3359063)) (node (node (lf 11342766245) (lf 8043699236229295472668) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 7305604289999667413014) (lf 43435743043599) (lf 43435743043599)) (lf 1657395039200706608) (lf 918823943845543952)) (node (node (lf 1089971177462849698) (lf 9371765743541136310324) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9003002018649834406084) (lf 111063829086282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1702429936633724986) (lf 774711505823563816)))) (node (node (node (node (lf 110512261243017) (lf 1144008874291871788) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639155) (lf 9371927876426256826426) (lf 12416639155) (lf 12416639155)) (node (lf 5973401673) (lf 9224281855247157641254) (lf 5973401673) (lf 5973401673)) (lf 9445872513900345000124)) (node (node (lf 47832447049751) (lf 1080981569252753494) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 141298385584166) (lf 16980091061) (lf 16980091061)) (lf 14832853197) (lf 3522857)) (node (node (lf 86441664369572614550765582) (lf 8855148807692109463576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 963883583378350274) (lf 107763280707622) (lf 963883583378350274) (lf 963883583378350274)) (lf 2007269) (lf 3441009)) (node (node (lf 11812577444) (lf 8043591150937750011934) (lf 11812577444) (lf 11812577444)) (node (lf 8191291231262545068174) (lf 9224281846451064619030) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528305913909) (lf 963859940656201752))) (node (node (node (lf 5167751197) (lf 927840490224205876) (lf 5167751197) (lf 5167751197)) (node (lf 3825639449) (lf 9372081028500401651824) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 115461875138642) (lf 16711885001) (lf 16711885001)) (lf 1056889)) (node (node (lf 1261056277933719577) (lf 5829873768000938803216) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325103) (lf 891803990382395425) (lf 12819325103) (lf 12819325103)) (lf 8523604055) (lf 3506491)) (node (node (lf 270361) (lf 7895918118056491204636) (lf 270361) (lf 270361)) (node (lf 14564270277) (lf 108860778840134) (lf 14564270277) (lf 14564270277)) (lf 136354744303784) (lf 3277179)) (node (node (lf 3288719405) (lf 8043708244528061857822) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 7305712378589747757082) (lf 16174948557) (lf 16174948557)) (lf 9298262528114529304756) (lf 963859940924637212))) (node (node (node (lf 113811198697611) (lf 927843788759089210) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959840795) (lf 90169483206670) (lf 3959840795) (lf 3959840795)) (lf 138003542139091) (lf 3260687)) (node (node (lf 87421711769739) (lf 6862900443329807499280) (lf 87421711769739) (lf 87421711769739)) (node (lf 401441) (lf 1157540566243360838) (lf 401441) (lf 401441)) (lf 778329) (lf 3342667)) (node (node (lf 30239724216359) (lf 6863008536317934354460) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 891802895702867982) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17114734799) (lf 734172510832263184)) (node (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 909818395200405542) (lf 1744981) (lf 1744981)) (lf 13872528070710125068344) (lf 900809546275553310))) (node (node (node (lf 936845490254913678) (lf 1144024267454660680) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1548349) (lf 90170288513050) (lf 1548349) (lf 1548349)) (lf 9224371956933029675162) (lf 3293467)) (node (node (lf 6241361947) (lf 9372026932528314974224) (lf 6241361947) (lf 6241361947)) (node (lf 2105505) (lf 891795198718820374) (lf 2105505) (lf 2105505)) (lf 1810593) (lf 3359067)) (node (node (lf 11342766217) (lf 9298140883638609985564) (lf 11342766217) (lf 11342766217)) (node (lf 12322848423588720590862) (lf 747687708163620886) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1974481) (lf 981891930814890000)) (node (node (lf 64325524299827) (lf 9372026952319524274228) (lf 64325524299827) (lf 64325524299827)) (node (lf 12617996333166656798742) (lf 909835987386449990) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 138005018534075) (lf 927833893154439208)))) (node (node (node (node (lf 109962438312073) (lf 900815593925050414) (lf 109962438312073) (lf 109962438312073)) (node (lf 12282388647) (lf 9298140910026889052236) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 1126007670928523314) (lf 8120901717) (lf 8120901717)) (lf 1720445434923532350)) (node (node (lf 100615985504407) (lf 1144034163059310682) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 13154680993) (lf 1564735) (lf 1564735)) (lf 16980353237) (lf 3260715)) (node (node (lf 105014032031887) (lf 9371765728147973521432) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 91268592795686) (lf 1646665) (lf 1646665)) (lf 16443547813) (lf 3178869)) (node (node (lf 1433647) (lf 7379535385880762466334) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 107763146637338) (lf 7583965263) (lf 7583965263)) (lf 139104664576213) (lf 878288799225069596))) (node (node (node (lf 43433863553039) (lf 837769597188259894) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 88521021915162) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 7748542346939895201862) (lf 51133398212635) (lf 51133398212635)) (lf 2105593)) (node (node (lf 12416393353) (lf 6862891436130552741904) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 1157562554328760358) (lf 12819292319) (lf 12819292319)) (lf 8523603999) (lf 3440961)) (node (node (lf 1319065) (lf 9297870667660967264284) (lf 1319065) (lf 1319065)) (node (lf 7969930299079227113608) (lf 5682272792713718054926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925323) (lf 3416479)) (node (node (lf 3288703017) (lf 9150566932148176764958) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 945863684222763034) (lf 16174948497) (lf 16174948497)) (lf 17114800311) (lf 1080971123422527516))) (node (node (node (lf 927837190414786698) (lf 981891933633462330) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 94905178124558541550665754) (lf 1157559254183215118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 122610245066955) (lf 3211543)) (node (node (lf 120407060603019) (lf 9297870661063897497616) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564849) (lf 1157562556476244038) (lf 1564849) (lf 1564849)) (lf 1056857) (lf 3457359)) (node (node (lf 95668787273890) (lf 7600896313666168111132) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912724082885) (lf 1125990076326559758) (lf 114912724082885) (lf 114912724082885)) (lf 17114685615) (lf 756694357259911184)) (node (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 1125991177314582566) (lf 14564368595) (lf 14564368595)) (lf 16712114393) (lf 954852741804097566))) (node (node (node (lf 14295474329) (lf 1080976071694614604) (lf 14295474329) (lf 14295474329)) (node (lf 8389107771) (lf 891797393312587802) (lf 8389107771) (lf 8389107771)) (lf 1810525) (lf 3490077)) (node (node (lf 14832607389) (lf 6862891440528599253016) (lf 14832607389) (lf 14832607389)) (node (lf 1663171) (lf 747682209665957914) (lf 1663171) (lf 1663171)) (lf 2105553) (lf 3318163)) (node (node (lf 11879653513) (lf 6862945487022662680606) (lf 11879653513) (lf 11879653513)) (node (lf 14027448519) (lf 909817294749253654) (lf 14027448519) (lf 14027448519)) (lf 16846332147) (lf 878288798956634136)) (node (node (lf 12148170917) (lf 9371900852629469298742) (lf 12148170917) (lf 12148170917)) (node (lf 119311441649815) (lf 1126008769500627014) (lf 119311441649815) (lf 119311441649815)) (lf 9372081034554964132026) (lf 810742501865848876)))) (node (node (node (node (lf 13624369291) (lf 963865988708352046) (lf 13624369291) (lf 13624369291)) (node (lf 12282290327) (lf 9372026966613175435342) (lf 12282290327) (lf 12282290327)) (node (lf 8120901657) (lf 9224263847445717893170) (lf 8120901657) (lf 8120901657)) (lf 2089211)) (node (node (lf 100066162573463) (lf 1135043456478969976) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341883) (lf 111061680865313) (lf 8523341883) (lf 8523341883)) (lf 16980353181) (lf 3162419)) (node (node (lf 7010483411371519295630) (lf 6198817663272125448220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 119310502125765) (lf 108864805601350) (lf 119310502125765) (lf 119310502125765)) (lf 16711983273) (lf 3424633)) (node (node (lf 97318524477583) (lf 7896044219945569435678) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 90170289127450) (lf 7583965257) (lf 7583965257)) (lf 136905641074869) (lf 837759151358033948))) (node (node (node (lf 87420906365067) (lf 963870386754863158) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622761) (lf 13154656392) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195803) (lf 9224317901636362715206) (lf 67626341195803) (lf 67626341195803)) (lf 3416479)) (node (node (lf 32437673631771) (lf 7822122127965194256400) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 141300801765450) (lf 17114325151) (lf 17114325151)) (lf 14967070879) (lf 3547567)) (node (node (lf 1466531) (lf 7527046286976412385308) (lf 1466531) (lf 1466531)) (node (lf 181425459003467) (lf 7453160223793056235534) (lf 181425459003467) (lf 181425459003467)) (lf 62129722466349) (lf 3383707)) (node (node (lf 7583703081) (lf 9372026940224896368670) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 9002902905366661087258) (lf 185823237144659) (lf 185823237144659)) (lf 139654621708502) (lf 756694358199435294))) (node (node (node (lf 3288473615) (lf 1144016570873266234) (lf 3288473615) (lf 3288473615)) (node (lf 138001528610971) (lf 107762206908438) (lf 138001528610971) (lf 138001528610971)) (lf 122610245001371) (lf 3408153)) (node (node (lf 120409073901723) (lf 7822194185559232315408) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 141304022384748) (lf 1548465) (lf 1548465)) (lf 1827037) (lf 3342675)) (node (node (lf 1333096279248805926) (lf 8855274910680699322396) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 120960239378634) (lf 9224281842053018107918) (lf 120960239378634) (lf 120960239378634)) (lf 131957100495022) (lf 810737552788455440)) (node (node (lf 168229171806259) (lf 8043618181331607306286) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368581) (lf 945853789289201714) (lf 14564368581) (lf 14564368581)) (lf 68727731871803) (lf 1080953531370700830))) (node (node (node (lf 14228357272) (lf 963883580894396494) (lf 14228357272) (lf 14228357272)) (node (lf 8389107757) (lf 1157536165243994138) (lf 8389107757) (lf 8389107757)) (lf 6241869853) (lf 3440927)) (node (node (lf 34636696870935) (lf 7895909108658213191704) (lf 34636696870935) (lf 34636696870935)) (node (lf 954875284611965122) (lf 13154680968) (lf 954875284611965122) (lf 954875284611965122)) (lf 1990885) (lf 3473761)) (node (node (lf 19998818348) (lf 7527046288075924013086) (lf 19998818348) (lf 19998818348)) (node (lf 113813078204559) (lf 7453232285785140805654) (lf 113813078204559) (lf 113813078204559)) (lf 1990867) (lf 878297595049787416)) (node (node (lf 12685058213) (lf 8043681238323460374586) (lf 12685058213) (lf 12685058213)) (node (lf 14430134471) (lf 1126015366570393682) (lf 14430134471) (lf 14430134471)) (lf 68727732084845) (lf 918828892922937388))))) (node (node (node (node (node (lf 92919001391241) (lf 1080958479508570156) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307680295) (lf 8855419042361449857082) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191327264458147414166) (lf 909834888009039910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067245789)) (node (node (lf 30238650343447) (lf 1117009266760155220) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 1157559254988521498) (lf 16980091067) (lf 16980091067)) (lf 6241755165) (lf 3424553)) (node (node (lf 86441664234464075638292494) (lf 6862900447727854010392) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5839118407) (lf 134151425556596) (lf 5839118407) (lf 5839118407)) (lf 1990851) (lf 3285391)) (node (node (lf 892973) (lf 8043564129339985739806) (lf 892973) (lf 892973)) (node (lf 122609439662223) (lf 7748524306153106620438) (lf 122609439662223) (lf 122609439662223)) (lf 2007157) (lf 918823944382414872))) (node (node (node (lf 5167751185) (lf 837768497676632116) (lf 5167751185) (lf 5167751185)) (node (lf 3825655833) (lf 9372026973210245202010) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 1126008771648110662) (lf 14564368585) (lf 14564368585)) (lf 2105473)) (node (node (lf 1253401) (lf 6346364587667236257808) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 137449960644730) (lf 8523341871) (lf 8523341871)) (lf 8523604059) (lf 3391797)) (node (node (lf 1318945) (lf 7379409283991684235292) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 137452107923578) (lf 119310502125705) (lf 119310502125705)) (lf 136355549839560) (lf 3187075)) (node (node (lf 12819226767) (lf 9371783745845017919518) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 7748380193164053757978) (lf 16174948559) (lf 16174948559)) (lf 9298276040563618513076) (lf 927831143905607708))) (node (node (node (lf 113811198713999) (lf 1144021519950659638) (lf 113811198713999) (lf 113811198713999)) (node (lf 9150418326558640242840) (lf 141304022499450) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 1270064574955225115) (lf 6346391609265000529936) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 499745) (lf 909835981346619425) (lf 499745) (lf 499745)) (lf 14966972575) (lf 3244363)) (node (node (lf 1026919682362613922) (lf 7379481341585722294300) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 120410416439435) (lf 9224065669270903930894) (lf 120410416439435) (lf 120410416439435)) (lf 17114734827) (lf 3539327)) (node (node (lf 16174686383) (lf 9372026945722454507560) (lf 16174686383) (lf 16174686383)) (node (lf 1089988771796639938) (lf 801732004143317030) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 2039929) (lf 819744752982736926))) (node (node (node (lf 114910844559503) (lf 1080973872671359048) (lf 114910844559503) (lf 114910844559503)) (node (lf 1126004373065261210) (lf 1098966829831716886) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 138003407790235) (lf 3195163)) (node (node (lf 981886983952621706) (lf 7527109330774125920272) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105529) (lf 693636815114158102) (lf 2105529) (lf 2105529)) (lf 1810649) (lf 3424599)) (node (node (lf 97318121824393) (lf 9371864809538799108124) (lf 97318121824393) (lf 97318121824393)) (node (lf 52232104534031) (lf 7453178242589612261398) (lf 52232104534031) (lf 52232104534031)) (lf 13577380161132188794928) (lf 927831143100301328)) (node (node (lf 1089973376486105250) (lf 8043618184630142189620) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1761367) (lf 115461875597394) (lf 1761367) (lf 1761367)) (lf 140204713140459) (lf 837761900606865448)))) (node (node (node (node (lf 92369178460297) (lf 810743601377476654) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639143) (lf 9372026955618059157562) (lf 12416639143) (lf 12416639143)) (node (lf 8120901719) (lf 9224317884044176670758) (lf 8120901719) (lf 8120901719)) (lf 1153060609606779068)) (node (node (lf 1252030385236410391) (lf 1135024764781297750) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12684992669) (lf 97867541135393) (lf 12684992669) (lf 12684992669)) (lf 16980353243) (lf 3162411)) (node (node (lf 87421577519247) (lf 9297870665461944008728) (lf 87421577519247) (lf 87421577519247)) (node (lf 113263121064130) (lf 891803994811842598) (lf 113263121064130) (lf 113263121064130)) (lf 1876165) (lf 3457393)) (node (node (lf 12617908397) (lf 6863008537417445982238) (lf 12617908397) (lf 12617908397)) (node (lf 1712209) (lf 9224317875248083648534) (lf 1712209) (lf 1712209)) (lf 68727329169461) (lf 981874339165716504))) (node (node (node (lf 1171471) (lf 963869287243235380) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 88520216551438) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 1098993770953605202) (lf 14564270233) (lf 14564270233)) (lf 1056881)) (node (node (lf 10268893321) (lf 6198808649475800924176) (lf 10268893321) (lf 10268893321)) (node (lf 12819325087) (lf 1157536166049300518) (lf 12819325087) (lf 12819325087)) (lf 6376054815) (lf 3350935)) (node (node (lf 270353) (lf 8043492070646436053020) (lf 270353) (lf 270353)) (node (lf 13490495625) (lf 1098987169857306694) (lf 13490495625) (lf 13490495625)) (lf 136355549610152) (lf 3309947)) (node (node (lf 3288719401) (lf 9298086841542593069086) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 7748434236359582302234) (lf 14027432081) (lf 14027432081)) (lf 9298276040562678857908) (lf 963877533110681628))) (node (node (node (lf 113811198828687) (lf 954865386523361338) (lf 113811198828687) (lf 113811198828687)) (node (lf 8254873651) (lf 1157522970298957838) (lf 8254873651) (lf 8254873651)) (lf 121510733439131) (lf 3440913)) (node (node (lf 102815008792731) (lf 7526983229984559317008) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 141300532609094) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 778321) (lf 3359055)) (node (node (lf 3691372583) (lf 8043600157037493141532) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478159274122) (lf 909817294212382734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114734767) (lf 878287698908119056)) (node (node (lf 11879653521) (lf 9297996777246626889772) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122770) (lf 945847192219435046) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 2040053) (lf 918823944785068062))) (node (node (node (lf 7674638256168252850312) (lf 927853684363739212) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 1157516374034399258) (lf 4094124085) (lf 4094124085)) (lf 9224371956933029609626) (lf 3375389)) (node (node (lf 10478164998020239958042) (lf 5829873772398985314328) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 909809597228335126) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1777873) (lf 3391835)) (node (node (lf 11879653541) (lf 9371927859933582409756) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 801730903692165142) (lf 114912858300615) (lf 114912858300615)) (lf 1974449) (lf 734172511369134104)) (node (node (lf 11363716799950966136882) (lf 8043618185729653817398) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441748167) (lf 945864784405479494) (lf 119311441748167) (lf 119311441748167)) (lf 138004481663163) (lf 963862690173468712)))) (node (node (node (node (lf 900812294652559497) (lf 918829992434565166) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12282388631) (lf 9372026965513663807564) (lf 12282388631) (lf 12282388631)) (node (lf 5973385241) (lf 7453376416366379712562) (lf 5973385241) (lf 5973385241)) (lf 14093889002893577273406)) (node (node (lf 118208171548823) (lf 1135039058432458864) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 17248583844) (lf 4228341815) (lf 4228341815)) (lf 14832803997) (lf 3309867)) (node (node (lf 122606218076303) (lf 8043618169236979400728) (lf 122606218076303) (lf 122606218076303)) (node (lf 1477229061658452038) (lf 1125991175435534374) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 15369543845) (lf 3252619)) (node (node (lf 4228243495) (lf 7527109338470707314718) (lf 4228243495) (lf 4228243495)) (node (lf 5436465169) (lf 891802896508174362) (lf 5436465169) (lf 5436465169)) (lf 139104664576181) (lf 756694358065217564))) (node (node (node (lf 43433863667727) (lf 918834390481076278) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 11007172744) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 9002920943954426413126) (lf 67626206978075) (lf 67626206978075)) (lf 2105585)) (node (node (lf 14563877001) (lf 7379400270195359711248) (lf 14563877001) (lf 14563877001)) (node (lf 17114325175) (lf 1157533967831318578) (lf 17114325175) (lf 17114325175)) (lf 14967070935) (lf 3473729)) (node (node (lf 1319057) (lf 9371657643955939688476) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 6124994650483552600078) (lf 1663051) (lf 1663051)) (lf 16846250187) (lf 3441021)) (node (node (lf 3288702993) (lf 9298140884738121613342) (lf 3288702993) (lf 3288702993)) (node (lf 8855378520966094717072) (lf 1126007669317910554) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16711868599) (lf 1116982328255512604))) (node (node (node (lf 927837191354318991) (lf 1080966176089964602) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001394393267) (lf 1125988427059118094) (lf 138001394393267) (lf 138001394393267)) (lf 138003676356819) (lf 3227927)) (node (node (lf 120409073885339) (lf 6641602564839673528336) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 1157559258746617938) (lf 1564833) (lf 1564833)) (lf 729121) (lf 3227987)) (node (node (lf 100066833784994) (lf 7822257242551085383708) (lf 100066833784994) (lf 100066833784994)) (node (lf 121509793849541) (lf 945863683417456654) (lf 121509793849541) (lf 121509793849541)) (lf 17114456239) (lf 774708755769425936)) (node (node (lf 32439284441139) (lf 9298140892434703007788) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319301) (lf 107764086243378) (lf 134704470319301) (lf 134704470319301)) (lf 2056315) (lf 963859941058854942))) (node (node (node (lf 14295670937) (lf 1117004868713644108) (lf 14295670937) (lf 14295670937)) (node (lf 4094074925) (lf 1157533966220705818) (lf 4094074925) (lf 4094074925)) (lf 6241869909) (lf 3522845)) (node (node (lf 990895282853224602) (lf 7379400274593406222360) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1728707) (lf 107762475401242) (lf 1728707) (lf 1728707)) (lf 1712289) (lf 3375457)) (node (node (lf 12416524425) (lf 8043537107742221467678) (lf 12416524425) (lf 12416524425)) (node (lf 14027448463) (lf 90170020691990) (lf 14027448463) (lf 14027448463)) (lf 16443662547) (lf 774708756306296856)) (node (node (lf 134702322573477) (lf 9372026953419035902006) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384919) (lf 945866983428735050) (lf 14564384919) (lf 14564384919)) (lf 9298289549712696230074) (lf 819749701120606252)))) (node (node (node (node (lf 111061010333835) (lf 981880387217866798) (lf 111061010333835) (lf 111061010333835)) (node (lf 7010591510958326464662) (lf 9298140914424935563348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 909835989533933638) (lf 14564384981) (lf 14564384981)) (lf 17114816735)) (node (node (lf 117658348617879) (lf 1144050655733727352) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228309039) (lf 141300801503306) (lf 4228309039) (lf 4228309039)) (lf 9298154428528259072156) (lf 3227955)) (node (node (lf 8191075032088930599054) (lf 6346391615862070296604) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512069) (lf 111063828856906) (lf 13490512069) (lf 13490512069)) (lf 16712081609) (lf 3449251)) (node (node (lf 11879702695) (lf 8043618172535514284062) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 1098968479367594010) (lf 5436416017) (lf 5436416017)) (lf 139104664461525) (lf 878304192388087836))) (node (node (node (lf 96216999387275) (lf 981884785264377910) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622745) (lf 17248092268) (lf 12416622745) (lf 12416622745)) (lf 67626072694859) (lf 3449251)) (node (node (lf 50029859676187) (lf 7895909104260166680592) (lf 50029859676187) (lf 50029859676187)) (node (lf 516153) (lf 141301338636370) (lf 516153) (lf 516153)) (lf 14967038159) (lf 3211591)) (node (node (lf 99517413531813) (lf 8043555121041219354652) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459019851) (lf 9224047654872394416142) (lf 181425459019851) (lf 181425459019851)) (lf 68726792233005) (lf 3408255)) (node (node (lf 7583703057) (lf 9298275992726942973982) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 9224263834251578359834) (lf 185823505580115) (lf 185823505580115)) (lf 139654621708470) (lf 774708756708950046))) (node (node (node (lf 5435957263) (lf 918844286085726280) (lf 5435957263) (lf 5435957263)) (node (lf 138001260109979) (lf 909809593067249686) (lf 138001260109979) (lf 138001260109979)) (lf 138003676356763) (lf 3424537)) (node (node (lf 837756402579759242) (lf 8043555114444149587984) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548449) (lf 675618018558132238) (lf 1548449) (lf 1548449)) (lf 1827033) (lf 3391829)) (node (node (lf 1333096279248805926) (lf 9150422815860589019164) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 120960239378628) (lf 9224317870850037137422) (lf 120960239378628) (lf 120960239378628)) (lf 139654084542638) (lf 819744752043212816)) (node (node (lf 102816619602099) (lf 9297996778346138517550) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443449557) (lf 97867541610546) (lf 16443449557) (lf 16443449557)) (lf 69827243499579) (lf 1116982328389730334))) (node (node (node (lf 116560313417880) (lf 981897979403911246) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107741) (lf 84669643366426) (lf 8389107741) (lf 8389107741)) (lf 6241820749) (lf 3473695)) (node (node (lf 52228882915351) (lf 8043483061248158040088) (lf 52228882915351) (lf 52228882915351)) (node (lf 1026932878649893058) (lf 108862658117702) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1876163) (lf 3490145)) (node (node (lf 19998916652) (lf 7600833264370896437278) (lf 19998916652) (lf 19998916652)) (node (lf 14966972619) (lf 107762206736406) (lf 14966972619) (lf 14966972619)) (lf 1990835) (lf 819744752580083736)) (node (node (lf 16443154597) (lf 8043699252721969889338) (lf 16443154597) (lf 16443154597)) (node (lf 118211661586583) (lf 1126034058268065908) (lf 118211661586583) (lf 118211661586583)) (lf 68727329366077) (lf 927836092177694764))))))
set_option maxRecDepth 524288 in
private def p21832 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194632f871f0df5190632086508de7191437946798e7a19e20f7ccf103dd27ee31a863105ce0b6410f8573080a16f22d7c9c90b5d279628c8ace93930bc44e445af8c6a18cc2868cfb0d862b042d789db8c6e18cc31889e513b628b248ac6350c6624524fcc43f19d516be0ff85ae93ef04e428a814693eb101c2de49f38b4e27c603c85a493b714f44ed49e58c6e18c44f249e98c6e18d429749e58a7214fc4ec49d58c6e18d427a84f1066a149a4e4c3e313e9259e17382e1191d24562bc81f90b4d23ae19782fe908f18dc31a816d0a511b0e17586c30c6218cc50d8637142e0b840c989d50a762a92005c4f505da0bac00580708d8718d43188a190c66286c31b8a170d8627a44758915027e211c4ea89670a762b6403c8589142524562888cf291d718c436181ff13d1211e31886c313d213d417682eb027e05cc4ea8071004623aa387c5110c6e18d40b285288d87144431a8631143218cc50d81eb0b161b0c67d8ad88d870b8417586310c6e285c3198a1b0a76063c4ea46a78c821c3a2d7c2eb05c2062a2d4c7210ad71c4436145658b5e13f42d445318afe16fa0a0c6370c6a18cc318862713f627dc4fc856513e20e7420c86a7122a04b411a8141139206e429d856b0e1a18fc32f80ac828318c431a89f90aca18cc4fd82eb05c2211c2c589e5031618dc31a8141027e14c2346c6450d19211e318863513f21a9c48a82350c6e27dc2b289f108320e7431385cd0e42190436183188d4f211c318863513f215944f884190c6627ec31389f300ee279413d822f0b9a1c6c31e86a693e7211c318863513f218cc4fd858b00ee2792423c6310aca211c64986330c6227ec31b89f709ea13ac51f835f13e5290e31b86350a1a149a51fc539158127d6289830293870be41af45658c6218dc4fb863313f613d427585650a7227cc4e18cfd06bd270e318863513f227d431989fb0b1218dc4fb85650a76272417582e11386290c28685af032604fc29449c38c6218cc4fd863713ee159429c89f309ea13ac472c32f06bd1c7620a85cc8acb18c431a89f9147e33fc194863713ee23942b2870d0c7e1a1c567871d083a245400689c30a32057a67fc233046a270c00689148e3b28fc318863713ee23942b2870d0c7e1c7431a89f90c4e172a2b2c6310c6e27dc313856491cb06f40df89c30016239267ec6310c6e27dc31989fb05f227cc29c832f147d33ee2b985a699f306fc1d0856a99ef1c6c67ac7350e6533ce31a86370a5133c6354871f0e6d199632286648beb14cc2fa4cef827a160c12f81e899db140427e81e883ef14542bc81f699d7093c6274ce98032039a673c26301cd31a631b863118d133961ff8c5499c700640024ce1887e0efa66fc631098a13e206ac49101aa03da66ec2af01b2048a66dc1c9027e05e2657c4e30c6232ba66cc2d909c6048a66bc0d300093356287830299a303540024ca189b632841e9461789b6334430b4cd389b63194668c7290ded33060998cc0999f0bdc2034cc189223302353c6a703e1333615981c302a606a2665c133050a0aac1774cc9826603da663c2b3195a3292620c2e305a63102662c511028d330e0e0818e998312e427c4cbf89c613941774cbd85f2124c1ad4cbb891612341814cb98af631b265bc34106b932d617883008e771cec1674cb3827204ec0bc4cb18ae616fa657c38d0a6a156a656c57f03cd32ae2bd85bc923718a4316891a9953093c0ee4ca78c8a1c0a652c153043d328e31f871c993704cc64d4ca18df2327e39a86de8dff190c37f84da993b04cc24b80f69937126c07b4c9989be0e32062c17b0189325e1678c650e771ac4394c73d0e7519563948654992b05e40acc13b02b11c5e5fe844117f119a638b86689927143c1804c91882a0f4a647c3e304012aa60e48289027e0622553caa715520bba646c13518e613c41774c8b8e3e1aa2644c57b0a15321e1448200990b08f403d411d82620472640c0cb190205fa641c2ab04c131761788c5c990319ac63fc7070d2931f62158c7298f707d403d4c798676311e623817e98ef143c2854c758b06142a05cc135085e02e2639c135017131c61df833d0d8f1b1c36b464b8e2e192a30dc629095a186a637c5110a1531b6299850a861b0bcc1864c6b8c3a31a6299855898cf18a4258861a98cb18a430d4c638e6a19c2630c62f0ad2317e167870f0e221ada62ec3d90791316e36b872b8e2e1caa62cc2f1063e0c3262bc57f0a150c4e00183128e131c24367c73d0d9d3156179831298a71a3c382c7270e0931362888c4c98a305f431cc68f0c721c142a24c4d83fe052232cc7070cb12ade0a586370c6618c427584e305d60b642998ab7027a160c2f885590ab606a4026838308d60bdc00246998332060231dc63b0d312b3619f8c4703012ade299814b0c6e18d4319863109d6138c2bd85f10be631342ac85bd0b7e10cc124846b07ce080c1bd8ab7189e14645664ab78a322ada333c0fb019600ec33386498e521922363c7170d8d1b6e37a86da8db31c1c36c4c4f8782077436d86f50d45313631a863105ce0b642de85bf0802087a625c6350c660f6c2d24c498e0e1a820fbc6350c6607dc2d34c478d2e1b2e37a86ca988b18d431883fd0b791afe39486be8d271c5c3494c43830e0d4c4e846858e521a12620c13b035130fe1ce81bd0ad1) (ReplayFast.packedGroup 6 0x194a323c5730c8b1434285464385e60c8417f463f8272001231ec7010ce9189e2b9850a8bdf144c28543d187a225bc4b180c3126d0f461e889a7017e28322f6c515032515e62bc813d03f2079a2d7c5af04a6093455c45cd832a157a2dcc6450d0516be545824f14e1017e02f86c287a3030405e89b8828318dc318855880bf18c417582e1031e017c462802d11c5017e01280271285017617084eb05da18c431b805d12e2017c2d780f71132226c27a8005003a0d7202fc2e109d60bb4318863700ba25c402f80f71132226c00286b315b1017e318863700ba25c43198a2d0c6a28ac2c4858b19e10176318863707a2288402f89190c6628b4244827f00ba18d4515841d02810f5e1a98a7c80bf017431986310c6e28b413f8489025618d4515807713da03bc339863f0d52173202ec05f00ba021431b863109d6138c17682d9017604844de80bd017e283c513846f08d617bc2f687331232336462583d915850f4602f805d010a18cc3188637145a09fc24486351456189c27584e305da0b642c4841507ae02ec09089bd017e289c237846b0bae0ee430087370c7e0f421ebc6310c6a18dc51584150c6628b42c4827f091204ac07783d70ce5050609582350281017e318863700be00744764099825602621a2c12b0bae026622486ed0c8e19bc077405f866e017404286370c62138c17682d9024226f402f8a27017e026448c86310c6a18dc5158235083a18cc516827f091204ac0a0c0ef0ce218f432e80ac813318c431b82d909c6017404282ed024226f425480bf0c6628b413f8489025613d427582e119b203bc543866f0b5e191c37684490bae1774507835f04ca144c48a405f8c6618c431b8a2d04fe122409584f509d60d1404c891919b203bc54386750b5e190c39c805f06bd02661a286310c6e0b64271805d010a0bb409089bd0c6628b431a8a2b09d602240438a23028202643708a21078611b429b85b90be51b8611a841d04fe122409586270b1203bc67e867081330174318863705b2138c04282ed024226f404380890c6a28ac20e8345086618cc516827f091204ac12480990e6628842c48a8701de15940fc867314e218fc62783d18dc20f421a2c6310c6e0b64271805d010a0bb409089bd05c202f4507834514421c742eb8266868b18c431b82d909c6017404282ed024226f405e8a0f01321ccc48c80fb19b2259c00d83450b5e29524b3c6310c6e23b644c889b00091cce318863705b2138c02e808505da04844de88990c6628b444d86351456189c27884eb083a08d40448087144605041e1846d0b72175c28587330b0e162c1f289ed0a2e077c4b3473384fe12243008cf70b911c7631986310c6e28b413f84890c6a28ac3138589082a180436fc73707af18fc37083d281330b8416c853704cd017e13f84890c4e13ac27185870a260f5c525405d80be18c431b82e105d601740c9818713b1017e552805d80be017431e86df0c6618c431b8a2d091218d451584f509d61c741af82f90132288238ec6c30c6e18c417582e1005a063c4ec43018a2e0c02359c4f509d60bac170801d031e0d744ed86c280bf017c0b989e88b9b162c11781f080bf18cc3188637145a18d451584f505da0bac03888ed0d66162c4f6802313b204fc4f486310c6e017431e85cd00be2882359c6370c62017431e85cd14421ccc3388633145a09fc24486270c02175c318863709ea0bac176807111da18cc516827f091204ac27584e301de009405d86c306be0f8c1ec846d15ae110c51345cd8c6218dc36f8633145a122431a8a2b01331624648405f8c6218dc27a82eb05da01c4476805f05f20094361405f8c6218dc27a82eb05da01c447684eb004a0d7c361405d8c6218dc09586351456197402e8919083a08d4054405d8c6218dc02e89ed0e3618d451582eb05ce0b8416c805f191a336403b8a69144210543598233138e0034521405f8c6218d431b84f505da0bac02f88ed00e2001c004852e80bf18c431a863714560264511840f0df219ec3198a2d091204ac31385cd057e08a40a08095137a12bc26d805f0219173638d86310c6e18d451580991446103c2e646b38c6218d431b8a2b0b9b189c66c85cc813318c431b805d13da1c6c31a8a2b0c4e02640a0822919b201dc38e8a2080bb1acc33d865d0c6618c431b8a2d04fe04ac31a8a2b0c4e13d417682eb0b1608bc67f89191a02133420784150832288c5108a11143a025c04c89bd02820a84167810d005e01b402e88ec943b18dc3188899113629a42d783e31439017631b863109e20b9c16081bb00ba271c086800d137a025c6394d018c6218dc31a8a2b045e18cc516858b0e36189c2e64a1d943a001267fc22f0256107405445318c6a18c410a85308d131c443444cb18c6a18c465843d78c6a18cc1eb85770b49197e38f865e8d6b1ad41674cfd8c7a1c6c2e64cfb8a1e149a679c6370c6213d4657855e8c9f197c38f864e99e3288403c89ec989713d427585af1896144c1ac46e38c861b8a66cc6330c6218dc5168635145616242c58a2100ee27b2647c1a90ab5292e23685d70c01287631b863109ea13ac17682eb05c20d6c1a2801b003a0d0c513806d01ee336450e88ed12e226f401980bf149528fe11a85c9015a286e39186638e02198a50cc01b0009285e31b8631034a156a509c09918e5)) (q (ReplayFast.packedGroup 6 0xf2406a807c991f0bcc2998c8f0276142a647c6370c6214cc2ac86370c620bac16c83890a66323a552c187154934861f383c0959318cc31885f10be610cc1248acc955f2b2428c8aae8c7718ec19d49d98c6e18c417582d903520e0c2ac473385c20b6439989d904c125c62c089709a3f04ec6444d1d85ea001268dc6370c620dec2ac4d198e5a1a5268bc6cb06791bde67a86f69a2b10fc1e04d13868211a237dc6a70e850b2609786fb0df2190432f8061059202b2688c06d00d6073c00a4d0f99920a2c0404d0d892e0a146644d0b891611ba684c04f1a09341e147818e9a0b0ae40914c45988a0162543c1c500e11b160ca8a868d5b05140a3818303d632ea223c1950406283212ac255088e1b1435645938a2e060c0a481eb06a214fc38a83cd0b25340e14082609a030bdc6714cff8512070417747098bf217cc2478cc68d430db4384856883b3051c0a281eb03060764350817c99fb1cec30c4cfb8aba074c02a4cf985e218fa67bc1ff14d133c61d789628e6b2b7434b86a30e6933762888173065214aa366c16502a918ee31d86cc99b70cbc5104cd98bf233562f882870c21331e14686108a5f15442974cc586ea32f6191830e997705fc35081da88af0c84188444d889a115c27c4cad8b020f2a653c16b02a93296299864499270cfc36383be8bdf14cc2f74c9182d20552322c5750c891c1e22087068c7718ec0be4c8d86360c3a63fc31f061d31de34082ce98eb04f463a4c4f8daa1bea625c31f0621311602981a100e1310e1788c76987f02bc00a4add8db61b2c220833d077e2b661a883cd0e292b5e0b1814284bb1a9c2b4425984b2097255cc5750a6617e42fb86210c120bba545c5170291097612e82ee8e371c6c67a86008b2307642c886fd0d392a1e101815894fb1104187831106c20f9c383c33f0d8e1c1a51fc1a502a926f62208707049a1b5c6278693040606040ca81588bdf0bc42ba85ee8e6b09340ed817f03d6060c0a447278506063a38fc6ff0e891c5628b83028e23061c1a9854483bb1104126833f03ba1a94366470788820f02302c1290c091bb617886ec8ca304b432847038c5a28fa380c239198d1bd609e80048de300744de40a9825a02a2301c62b0c051af611c8ca48b9718b42e540ef825603ba30cc6290c31185631486148b9318b42e440ad825a02b2055c12d0155180631586008acf18bc2b346778d7a19da362c7010de11abe38086c48d031c0434046a58d5e1a92336c6f50cd91b5638886d48d371c4434d46e78e3e1b9a360c71f0d811bbe39a86ee8cd71c1c33546fd8e4e1c5226dc70309b51bee37e84da8df31bec26d46f78df2136a35cc6f709b50b3e35c82ce8d6f1adc16741078252041a084c1290211042e094810a820b04a40824061825e0182086c1290219276629b89d88b4718cc2d149198c6624624b1c13712c523b609b88ec94d304e46624a55827a32b2240c27b09011a0e23e8682949718bc67c4a4385e23352516c2f11975035609980d4945704c466e4a27847a336a511c3ab197928861788c9280e304dc038406b826e01aa037c13700dd0bfe17882fe80db04dc036434b85ea0d2a092c13102490486098812085fb0bc417e430385e20c0a1e3c2f7078d0f1617b83c4943b18bc61f431185e60c42187c2f3061d0f2617b83c887970bdc1e5434985ea0d221a7c2f5069d055609d8154869b0bd41a646118c6618420f4c13d03d1055e09d8156828b04e40a241478272051a0a1c1390285052609c814883cb04f40f241e3827a078a0f0c13d03c1079e09e81e6823f04c408f41238262048a307c6330c1d1836319860c8c1718cc3054943826e250a44dc2f111351a1e38f868694230774350817e8d770b3c26d8ca70d751ac635882ce941f0b3c35e86ba941b07740c086a198fe1a824fac10f00a527b61c48c5493d3043c67448e78032239a4eac84713a9278e2df821d13e9276e28c8ad48e6718cc318873293b318cc31884670af617c2374c6d50e221ba24dec463069d25c6319863108c217c2396c7070e59259e17082d9156e099a02ec6370c66017451285db140d17962f28c5b0781254e2ed85d91599239e08780588e3b272c49c802511b10bb60c38ab281ef0cdc27582e105da03dc38e84f506ba138c16c826708de276c4de897107ae239c011895287af0cdc1eb844512cd26f64ed84f5066e13ac1ae863302f627644f185db1379276e19b84eb09c611bc31989db07ae259c222896e93b70cdc27584e308de13d41ae89c71379276619b83d704a6259a4e3c9cb0bbe27424dec33709d6138c23784f506ba2a2c56e8c43030e272c061897c92e3256c01188e887af0f5c541496f939a176c4eb496786a62b722cfc033006a261a2cac5950b3e142a4b1c1cb00d9250e1da81d300dd2466149860e922b0eac24684f88ad318bc2b448ed876601b22d1c5a3092a1832475c1cb031d180e13f860291c719e432d489b8a1e23aa39ec4dd09c20d72379c421097e0e9427c4683825609cc06080ee8c0b042422386f30d0502a620880890151120631584810b1e18121edc57705ee0f6c1e44651846a107426d865101511cce2bd85f28e3b13d4275835d00bd1bb61ae82fc8dcb18dc31a831f19f51b8639e86e507d91ace11981608d5315f46224675835233ca338c38d0352157a329c7130e02) (q (ReplayFast.packedGroup 6 0x32224e6c53507060d2a037c3b300dd271e0ab82b3046e002a4d5c517028d263e15e84c90245079e56b823703cd25c62fa85f90aea18424b7c5170e2a0d3417f84270972122c1d2814092cf0c3c62a871d896e1c724b2c43f19251bde37b860092a706940ac491f89260502144c1450512051a48ac43f0e1d211e25c84bf07951cce0b681548e3b1084184470f867e1b1c1e0431d86ae0c740a046f584721b0a379c2b50136130c09246e5898e13242b046c383920a0c06a46bf826604d463d46a984c6037a33ac4c3023d19c620f8667897e0502322c61d0b7918f6230834c8c771564023855a837314ec0dc4637880215f41e341b98372159a31ac05700aa130c04d82b500320482319c2910c1d18c6210842f0141185e30785330c8a1842302c40518a9165e2cb828d0a1614cc30745318a0214a2281c2bb0ab1083e2468493079105ae0b5820f02ad002e0058cfe89f3002c55c444d8016113212cc00b04b10c26005891485df002c379426b80163302134c00b1995050600584f881ab002c177404d84d20b44135400b8016013429b87330016013429b82f501aa31d2026c5310afe002c29885030c6e18c42ad89d90e1e0504026824f1521050606a86370c6a149c18a800b0a62140c318855b13b214a40a9870f032a05041b08d1b1536060434885c30d7e0f9c18445cd868e26da2d7c0bf12c114c600582f501aa18dc31885350ab6142c09d89d883ef277c4f085d913b901360268ad5001614d468d404d8a3201320f3c16302ad002e0fb81e700162b12283c18702f913d625a82a90c2d13c6154861889d725944d580bd13fd138e23280e0890b247c4c080c112f10f5e1e1846a86b300cc018863a81bb141428485f101ba17ca005c6e500150cd60c3817e85d718f407741f78a62002a0f3c00b03ce1b9454b41e783ee1c3c0f384f509d6002c372835901aa18dc31a8527065214a42eb84850c6613c42718ac30d5217f423483e5157e10fc50a8a251452287c29e858d13ae289c4f542e1846a10742e582d98ad21a9c39041f780161c3c0fb89fb1961079e00586e5158103de2c281e680bf0cfc1b08d2118a90176395869302fe14fc2f1400b85b20b8407b800b090a13ac271805f12ce11bc17581950a320172176c253030101763198acf15aa29dc12984451416060402e86970a72345a175c6370c620bac1b0855e85d7002c17682eb13c90bb600580f713b50bae242800b01ee0b64170805f09d6138c23789670c66146453b8253088a282c02e853b0a7231e216cc00b029618dc31884f509c60bac16c867085c30bb400540f780160b8407b82ed8a322a6a170c4f509c60e3463440f780162adc02fc01901aa18dc31a84f509e214a4293817319f20cd2005c4850c6e18c427a84e30b5e0d841c6800b0a66285c2ad8195151a2b2409c85070b99002e005804d81aa2ad44238a4680170bb406a86370c6a149c29484f509c616bc1c682eb05c2175c026813b0e1e2754005818b05e2338c27a84eb06ba175c242863309c60b8416c826708de332402f89c707ae25ba026c0d50c6e18d4293852909ea138c2d7838d090a13c417582e1151a04e40b9800b066a0bc4002818f0096013400c80f68b9b035465c42ed85da1c3c55245af8b5e0bb42d7848515660d4c2d78637151a04e431886050b9a12140be86970d960cf40a08533156a10fc2228ab11a0229ba302c2d905d619d22d7c0d50c6e18d429486310abe05040a985030b7d14c606a857b191d1216242870f153d121655786e51579118e00c89f4868f282c05e896c85cf093c50640d581aa0b9c2878abc85cf13ec31b86310ab606542ac836109fa2b24173850f068d0b9e17082eb0a220b9c16c8aa701aa13d4275835d0d8613ec31b86310ab606542ac836112a6035427a84eb06ba0b8417581930c662a944e943ff830e18ea1a3c35315810bee65186f88427311c19e40d589f6346c27d86370c62156c27e80d509f6276431a863109e2138c4f140d584260ffc21984fb05f6118c1b080d512e20b8416c8347005e099c1bd8cf3032a121417582e1031e13d4017806d09d633242d786670a622a0a2d7c2eb05c2063c5328531830e1c721a3c4fb0c6e18c4691863109f618dc2ad85310c6a18c427e85bf040613ec4b882fb08c61214109819507060d1a1ffc4fb05f6118c109836101aa25c427e86350c620d3400d837b19e606544ec85bf090a14c410185af07fd118e00e846306990bee27a84eb09fa084c1a083c905f60d7a2d7c5af141a296a2d7c1810d22192401d80fb141a29c2242c6370c6216bc2988d2287ff18d431884fd0b7e080c27d8213070633cc0ca89d90a620d1e5068a4e868726744c7808b120d084e27d814081ab13ec0a0808509f625c41dc850109fe18dc31984f509d6138c17582e105b2084c1ff80d504c6001400e801b06860d1c2d78caf024601b46618cc900be12142888aa4890b272c4e78939139a25e424284a70bb202fc15486048427140427f84fd07960d1c00240d58a0213fc27e8d1d0426035403b86f50009084e1ff82129a4727642ad4d1d89f625c428084fd05c20b640f3826719db007468e46f5868e0f22109c4fb12e213d427582e105b21bd41098ced04ce118c00e835f06991bd627f84fb0c6e13d44ec8caf00361bd206ac50109fe13f417083d9000a) (ReplayFast.packedGroup 6 0x7dc09382c907a212d430c87450e8e1bfc5078397036228042a889dc859304dc4748131133e049c2a7854d13ba28040d884b3072e1aea081c4b509e103fe38d85c881db0b7c276861681d704d415f891704f2282420e8235086e04cc4ad813711d204c44cf812705be13b408183470c1e184407f80eb01d903fe42988550262267c09982a906860f42076c0ff074206fc07686ba81ff06fc07f4103837e107411a827f059203fe08180ff059e198c05542c984fe12241d081bf083a08d435d80fd0ca109e621b82bf026a245c099895b026e23a4098899f03ee049c16f84ed04f20b241188227045a27144f789e70a4216d450383d1074212d421e86110a4a0d1c4fe8489083613d221ec135122e04cc4ad8131133e049c2c3859d0b36280c1a38483082e1bda21bc2bf10a62154098899f03ee04cc16f84ed0c5218ac51883d10d4e0d1a164c2bf087a09e416481270d6a1a1c21b8161138910de15f843d04f20b2421b443d8262267c09982a905420f442da89ee84f304cc15f895b0262267c16f84ed04f209fc4f3854b068d10de09a8917024e0b3c21b852513f910de331841b01590b2609b88e9037606fc4e28521140d0afe0fb81370262049c0998583059202f413988d3057e133426a8411083610744d889a9136a10dc2d983d1087a13ac50781bb037e25dc29189b289d704c4118852512ed10f63a38618886f04c40998297053a26442da83d0857f04c416480bd026e234c1398583024e04cc15f8977037608c421e83d109d626cc3178437052e26442da89b5046206ec05686610d121aca21bc231086d13ae09b813111a6049c2a6854f135a015c4c383970b3e0a6451785cc887b160c1188137026202f44698273024e18a414e8436857f04c416480bd026e234c2c181f7024e04cc16f84ed087a13ac15f8227046a08b44c889b5131a14844d983a10b6a0f442db89b1095a18643a286ff0b5e152e2cd861089d70b2405e81310b0604cc2758299053a261c1e8854f0a9626ca353c3430c21152e09b813111a602b433086a713c113ae16480bd087a04dc09888d303ee049c09982df09da13ac0d881bf130e26cc2a585230aa2153c4d489ad07a225c41cf84b10c1e18642d7871e89d7049c16480bd087a09cc35a865f015a160a21ec1310c5e18b44d98521136910de0dd89ff01590b2609982c912da04cc27682df0c1e18443d987b119490d0e2f38646859304c4099892f0536160c13a82c912d608d420e862b026604dc46081f70262049c2e587190e4a1ca450781b1037e25244b4854f0c2a0f42164c5fb059217d40fb8adb026604c41a189690a7214ec275893f148a13dc27688e5026e0b7c1748135002e05cc0c94343826e04d417dc5210a3e005c52242c9826204cc497858303ee04d42da85b3129e028e05180870c3a29aa0fbc1f7059216d42d982fb04a604c409a80a309da0b7c2eb860f133e282c50289ef011a298c2fe85cf14cd0bee2eb84ed05be183c0988127026a10dc221843d05f6242c12d862b12b202fc53d8343133a104437cc6f90dce0faa4acc131026624944a68959010e089c20883eb0dd6199405542fb826204cc4d142c983ee13b416f85d70c1e04c409982c905f6268e06180c10bba24d217dc1370266257c17d8a7b017e22d41d0839712ba15344aa42fb85f6242a4afc1310266268c05f895e84b704c4099825a94f704dc09888cd07420e5c4d0854d1331242e0988133026a23d405f890685f710f421b812705f50b262eb81f709da0b7c3078253059116be05e8489136d160e0988133026a242c05e88fe85f718b411a841d05f6172a164c1370262049c0998135133e23a4505895b122e28243158489046a10742e587210e461a9c4f08a070a9a280425983970dfd07de27682df0bae183c09b8131026604d41e886290b5e160c4cf88e91416256c48b84b5091229ec0df81bb0362281c4e281f70a42148c2a88a0913fa280420e839f00660b2253dc13312b613b416f85d70c1e282c244827f0262267c25a82a90c52049c64b8131133e12d409a8917026e23a43148127046208d44e28a090a42281c1d085250ad227f4389841b0dfd173603086410d6d16be09881330bbe176c2e64583826204cc2ec825b8b5e26920f1ca7b06a62a020b4c2150afe07942bf82150c3a16fc1208157042a15fc30e85bf0a66160c12d81e312a604ec28e852102d2142c2ac80d5197e0bd417984f70719160e10a82578afe07a20f1c2570b060a340f14a7d865229f2541c12b025e04a44568009124d29de25b840694e312446644a6f8136130c0904a65881a12ac26d4a5b843a254a527c311074a3152523c0fb011d28a60e08188944f0d341d1834e8427061c1a982128deb06343fe46718556052437a89f6841f0e8c2c0820f0b0232b433883c8944b14d41a7430185e20c0250fc3bf18b6178a1bec13702620df40294a178b9e169a337c0ef021219e43374a1582b614b24ffc65f0d6927ee25a82a9021527d613f86008b07160c12b85f293d707d453443d7891612dc1eb43c188860f020c8c329061d06360c682dd0321279617182db046e063c0a149e3802a003c21083b3028127860df83a10ad1193e11a841d0156193c03049df846a17224edc4c90249276622183be93af109c20f83108b470a342d149d598aa16ec2af49cf8a6e)))) (q (q (ReplayFast.packedGroup 6 0x28c540818709ee13b4080835d05be0ba40c78133032603f40108938832704cc010893e81fb015c254829b066e04c409980e301462a040c98a49021619ec37781f718a2006c09b813101f907de23d85dd0891064e05181310266038c02b8a81006205f434787050a8a17740c98537151106c60b98144832704c409980e3151217ec2bd85f68203028c098813301c6015c16f82e9031e24f44e889cb08fa12a414d827302020d1416f84ed0c1e2a242ee89d282030d6408581930cf503b628685cf0a4d03ae28685cf0a51015e075861d00ad03ae13c8057826204cc07180a315122a0407585fd150a03b429d82df05d2015c0d8899f0f961f244bc89850bb204044d341b182620b7c17485dd0bb61f6c3ec8981130e26e4080c5550201015e098813301c6028c5448a8101d617f454280ed0a7604dc16f82e903ee17742ed87db11a61f644c089b900ae06c44d641f7826204cc07180a315122a0407585fd150a03b429d813705be0ba44cf87cb119a1f244bc85d900ae269c4cc81b18aa604062b985ed0a1503ae098813301c6028c54484ed05be183c07680eb136e26942ef8273138206c41258131026e040446a41b1826a04c44878227046a264c2da89be80af065409b813106c2015a076c0a3026204cc071813705be13b40d8860f151207dc11689b7134a23542ef89c10a9e15340768057131108b609884ed05be06c430780a30266038c54481f7150217f45428231133e1f2c3e485d9045a269a118c1310bba176c3ed87d9137208b62a3864683ef26844d985dd137506c630e827881db04c42a687d30fa203b44d7413f85d60b3a02bc057027d064e63180ee81fb065402840eb826604c407580fd126904fe01a8a4881fb13b416f860f0a66184409981310f2a04d43c981930b2a01fa075c131026624bc49280e3014617ec2ee81b11511028e09b8131026607dc07580a30186030445680fd126206fc1d0813f045a0f4414e825c845b04fc09980eb0146030c09b8131018222b407e8931074218bc3ca8793024e0b7c276822d13c21c4c37f847b08ee24d4495860f0c22179c2ca422d826604c409a88ef0822107449685b3126504fe09980eb0146030406181310f2a1e4c16f84ed027e09d41378935124618440c9c5a10b2d04fe05180eb018603040988133094e0f4425289290aae248414c813511de128c49685b3126608d409b88ad01fa24c4080c3a1037e049c63040fd81d6028c06080c3026204cc07e84a7094a0f442a6892881fb03ac05180c30182040407e813102661e543c980ed126a11ec3158137026a07dc09384db0cca04fc0c989330a42005c52281b18c3a17d20c9c131026a04cc0c988ee827f04040988133026a23bc28f8193126504060988135026623bc20d841d124e147c49940fd814604c407580c3018204cc3ca879301da24d413a862b026e22b409a88ef03ee049c2678397073e24a4493854d0aa2147c1e8892112660a740d8823519f9028e07581f7026e04c4093813305be13b448580a30f96249446687c9045a03f44af82350202133c1d08397134226642a685510c2e0f444c2825b054e06c413f8cfc820303ac48580fd12be107411a822d026204cc051892508fa049c08083d1094e04fc26d4101845a03ac48580fd12be107409881330146249423e81270202136c3328193846a02b209fc66501590406051813101d612944cc854d014604c44d080eb121603f44af841d046a04cc492847d0f9204dc46687cb03ee03b44f0825b0e1609fc67a80ff0c0616242c585390a76266c4c58997027e121207ec22d0262028c07581330202064c07e84a3094e26742d983d0845b04c405187c90f9607dc09982df09da18a43158a3107a21a9c4d241938262028c075890b082e106c4cd8995026204dc4668133124a13dc27680251386265a080c131026e23341d0839f1342147c4ca40fd81d604c409980a3124a11f448581270dfe136c39c868b0cca03f44d0852112ea08c405640fd81d604c409980a3124a11f409b88cd121607dc16f84ed0ac606fc08085870c22096c30185390a76265c242822d133603f409fc2df09ee13b4174819306be144409f82f90a5508b609882df05d2163c4c58193027e25d41188160820304c4099892505be13b44fa89a50c22166c07ec98b045a02b2051c137026603ac05f88b5020225741d081bf0262028c1e880fd095207dc12ec61904ba1d0a13cc2df09da14cc4b84101826204cc05183d10c5203f409b80eb017e1e7c3ce84a9121607dc09a80ed0c32096c2fa87410e8a1d1c23d8adb1946040417d895e820304dc09988b5024e08d420e85c90dfe17fc1cb8a0f12aa06c42a88944814704dc09980eb017e22d40fb8131014625742a7854d128a015c018861d14ad028e09980eb017e242c0fb8131026a04044af85b50b66028c4a64101826e04cc05f88b5074206fc31784a91216049c20e810102660b7c276847b12c2183c2f381330f3e1e7416f84ed08f611dc4b089570b2a1842080c6ff0e2615a207ec137026603ac05f88b5121604c416082a9020203f415282a107a225144a6854f0b6a25744af83a10c9d03ae0988133057e267c0758a0704f20aa415283d10a9e277213cc133057e256c098899f10aa214c0758a0701da0d1c13f8489026a245c13c8a09083a08d421b813711d2) (q (ReplayFast.packedGroup 6 0x1cc03a80c5199a23240bd88cd050a09a466486010936233a062c129025e231c096812b028629b45268a59148e195c3258669018a00e2300c351001a059c17e8a5103322aaa0dcc15d051e06e40f7420b825e04a43a98751000907be26982cb058e04bc0948a71199201cc03a88d3093a232c46888d50b1e079c46682ab04ce09842eb81d503de18020f3c58f09ae134c16385dd0dbe18020aec12d025e04a4452815d03730a3c4b184e9199105760978129025a229426c82cd05960b0c2688127120626d4483817b120a333415981c5035224040a581e701aa0a4c145890f02ba1a1c56b8a6d0e821c3412986190372243448841e78416079c536824d151d26d6155828504c2077c4d849b382f624124d8cd0d010126be03681c50abd0d761d7849b06b924362a7890c935b055410f4993876a264a2d8c28f01aa07242d849a78392341a4a4c0cf050a320a2d8c1cb001d168611d89a6841b08dc2d041f3841a07cc0f2454985e6144409c85530a9225242d8850a935301ec64e8080934f109450949a38a1e0cac29549a1891612ec0a04591841216424cfcb4516b611145af499d933a267c22084431855267e6188445185126765db8bb5087e2eca38bc71717422e6c21f8b988e2f1c5c222844317ed246648c8c0f174e111460549199232110c21f8ba4923324645d445858b0a0f224c4c3d113110d06246834108dd266e5ce85fd173d1aee02886bb00a926561378994933316140f24997893a33224cac22b0d61264e0e9806c932315dc1e4498d8566071c06a498b8a1e32e24c4c41f0b3d165e2998596930f122c20f84b702811c7638e8cb4930b0dc42344981875a149a4bcc501074a25de1d3852692eb21e4239853b10e902ce05880b312e314b44b7c52703a232ca4b6c04d04c60abc070496b898217e238ec3030e3a0f224b4c23902f1257e280823d048214b248fccb505fe107c48f495b81be12f40724959827600124abc17313d50266317809889ab18a426a46278276189a4aac2f5139d083e29b820e9257143449549278a1a249a344c01d0d1113e621784f8929f0664506494d85060982385c01b034a0e0c3858058868b0d1400d84da929305cc194852c814f029c03e46cd8a221b324a2c2f3000924fe2e88396927b07fc49cc17314d124d609d892f85ea2862495c573142d1a2629b86888433107c2e041a38432068c0ac408f825204b404749278ae624962e785a48f67312439681db0f66178a491c443187124860ca82ec88d711ac01040cb81f6032a28ac43f049e2b32132c2d709da0b7c13285149233110460645fb8bf6178a3e9c389147e1f4c291830e80ff332403f49178ae62f4a472c57311c9242e63288e9821a16e62dc874691cb173c2d548db8b9e16f215fc5cf029216ac15f85a68a9306442a48cdc91630e240c84855849e2ea2366c6cd02ca051c4e381448fb712641af47d3871206944ea895289b714d426d47b38bf607ac2d6479f880a27b22d4c5cb0b520c5a39cc37b18a91cc6201838518a91c9614885f286170c2c2a9471f8352157238dc2b303510c9e1f983268e171b94090470383a6074400946f7855e0482338c5110ce11bd612781808de3328c0fb46bd82da28fa35dc4c702411ade18a80148d6b073c16446b3801e23b400a46a78a322f1a345c519179d1a26233834e8ccf2edc1268c14888f05b4333415782da055c22381548cf70fa467546718a1e2fa2333c21d02ad199635287308cc3071406a465d85720482328c4dd09ce101a327c4b91a150c2e0c8816d02aa055c2db830a8c8b0d3c1a584b7091a11b231ec2010c670a2c03e4617847e10946394603850208022ffc44118e117b611f807c8bcf17f42f145cd8a322d322d7c3310025168615580d4864f0c9c188459f869e289c33345978c3a17c22cac2b90ac1162e25e811e8b072ce41268b348a5f04d4099807a86170c2c29745698b721c9228ec21d02ae14742e045678c3a16fa2aac4fd043a18740ab851d0b7d118610a81e487a3122c249834c841f11841e8820f069d154e19483108a97080c2e245478ba216f228ac46d004102e663980b909f3109418644f78ade06a227ac07b18fa020a275c37b0321136e1bd834b12ce0d3a0f1c41703c50266097809889ab04a427a422d852e08b2266c39314c90c7628a867086370c6c18e44a592de0d2a242c02109f1120e096870288f708e44f2447382721bd20fbc41d03ed11c624489f4887b144c1f18cb4886f16141e543d18a6e18f21cbc57b0c890df617b86f086b30acc35e4347856a29ba1a2c01b06f90d0e15e89da85f7126431942eb8a2e0bfa167c49d12310b261d4806c857f0a4424a860e85330b54171821e84ff11cc26e8470833f067c0ac4279843a056212dc4190b95092e247860c846307040d4422d84de088c35b41f7846a172a0f1c0ad07a6327c32e4193883a277a080c405062103f630e85f881c715f41fe83ca813306fc1d08c5f0131028e1c18a24813306fc2b3405782723132010c021014604c409980e3150204dc16f84f709da0ba40c7818700ae0d740f188da80af04c409980e30146008417482df031e2a040c3813711b2237c07e85d7116209cc23e805709520cdc04c40fd826e0b7c276860f151217744704021814604c409980e300420d4451a889b14e50086098813301c6) (ReplayFast.packedGroup 6 0x1862047c039012a0ad409284c709c20d0c04783150072025415a81250de6131c62a800f025604bc45f88bb060a004c529800f025604bc666816d019a22ca0b1c8b5047626b424081d500ee09541dd88bc8287002403689630f46071449d8005128e05ec06c895081b7230c3da806d12c600140e2894101b2252c0bd895c819b0664556408f932626ba01cc00f007204ac096812911de1bcc47e82b50ede04bc4518771000a023c47881cb00da0b2447684e1075e23ec18688f7024623e4182801d01b62b1c19c88fe811f04b4095800f0ede1dc409488ef0072001409788a3019a0ecc4c9806d038a23cc0bd88f51456132404740cd825a04ac007876f0ee204a44778039000a04bc4518015039e3334479817b11ea28ac270806c807304ac096800f025e228c09488ef007a1dbc3b88004801f00e415a81430516049c11b80d5001e018c0e080cd05fa072c0b3816303cd070609184dd1991003e0b18039051604b40978167056a049c11b80d5001e16c40e0416783be25220a1c163007204b40978167041604ec0a18285049607c43a583d283e3092c0a1828503e1092e0a1828505ba059c0b18039056a04b4097824b199a0c62125c1630d65082e0b18039056a092c1ad847b04d626a4087820a88f70d6c0b38163007204b4097828503e21d2c3a483d38382012400241f182ce058c0f8803886b7059c0b18039056a04b4097814305ba0a1438d8319838201b42708123019a06e20a1c0390496059c0b182b5025a049c13589a901aa03340638143038a003e0e1800e8497059c0b1803905c608e4359824b04d7033c4d8424b801e07c6021803d03cf04b40dcc0c70287050c0dc8004838322a4453817b1155059e0b18039056a049c14785b105c611ec0c4416380720ad4093823b012a058c06780730416079c14780d502ce070424041e780720ad411d809502c6033c039820b019a049c0f8812f03ce1d644ac41e7807201cc15a823b012a058c067820b15ae092a0b1c127007207c415a823b012a07bc0978347023a048426e84bd099233240398075051e0a1414983c50bea082c0b1893515ae012400287170ed9058e01c82b50476025409084dd00e63324142820b05260a3c03a84bd024e07c42408163049604bc46b88df11ba23640f388e08497061c551420b94aa087a0f8c09504760ad400381f1023a018c02180d504d20a2c24041f1800e025411d82b5019e03c417e8073090107be09e813b043d06e63bb817b0ef5050e3bc817b0ef9031e3c087830009023e263855e807304bc094812d007222943ba808f018e050c48181cb03721adc48488ed003218fa0dcc173018d050e094812d00721dd43b9808f0286335c48381b91365050e0c180c708f604bc094812d007222943ba8773011e049c0a1828b05fa24140bd8cd7120d031e04780f1018d06e60dc8ccc818f023c01c8129025a1dd43b98cd7011e00e4094812d018e034c481812f114a1dd43b98127120e05ec48282fd04721adc48488ed0373334467440d3851e0622063c12f025204b401c88a503960714481890502f6241c0478129025a00e43ba877319ad00e60478127047603cc07880af00e601d401c800705fa07c406280c703de0b5424089ad01a604f40dc865683df023c01c80f103e20314063812704760bf4004807500e602dc079826903de195c07383af04d6016403641f1800e01cc4758142807300e403a807309ae134c16582c7025e04a446588d111aa163c0f886ab0dc60f4a049c1c9031100e60978129049600e44638073011e03c4079818d134e27dc3084039825e04a412587530ea2023c66b8183025e01d409488d100e61d4c3a880af011e04b410188cd02f62324380814314b2082c668801911a6293401c864d0cb2024c1f383bb078a2a82125c07500e6023c07880f3000e00244758143018e07bc093823b05fa002400380b7015e195c1d781410496039c15589ad027a06e600282f505e206e2125c45f0496117421e81b883df00740f78a9285fb0acc33041ef85fa0ebc37640c78012001c26c84d70252031c00c899312e625ec4c183190d5e1c4c50e41b9875e0d6a062c1cb0311023e04780c5018f04a4325820b051e23aa062c08f025a04a4062807303dd031604780c50cd208ec0dc8cc9015e01d410580650012195c06382f5126a001409e82d1043d06e63348497093603d40dc86578306001c00486568cd3023c094812d03df1dd43b98004811f03140968127025e04a404781ef114a018c01f890502f6241c142820d136107be04780c503de006c0328009018e001c0c1807300ea195e0a187be890329544d641ef811e04bc09481b905260a2c46a8187025204bc46582cb058e01d40ae88d083730b2c163812f0252332403980750936127446588d1119e235429f815d8b1e120439b8c8b03e1023e096812f0252023c45288c7051e07ba047c0c500c6341c062804100ca006c09681291206001c004808f018f126c1ad80750dd9023e094812d1206031400d820312fa06e404780af02b9023e094897f0256023c32b8669018e0ce454e8abb0a2e05120dcca7906a629fa0aeca5f06a62982062c15d03720314003800900e601d40a186df0f7f0bf454946df875e326c16e806c8c971efc3e080048c031f243e58004818b04bc09481b9118e057411d8203015e))) (q (ReplayFast.packedGroup 6 0x4f409c82010502142424e84330bee125c1e482d109ba000427f851d017e180409180a30e2d147609c899b09c913fe2848433079204ec06085dd17522edc0b2835709e7146401e44ed800210cc07285050a1217dc1e4807d02721ee43d5879d0bba139406187930242025c3d683bb17f9135e000813d0272125c03e823f04020a0421980e5093a135c27687b70f7216243d544ed892e127414084db0a0a142421985f70792030434186731946138c44e8889082a13942ef88a107a60eec44785bb108608a42e543d3827a0f4a272c1391741138e09c85dd1741136e42d88590b12213a26bc001027a04e424b807d047e0804140843301ca1414284849d0bee0b7425284d709b6138c3fc80010a0a10cc1a784e9070601b4011876089c704f40608bc5049e2ec226dc5050a1210cc2fb81390f721e742ee8bfe89af000421980e50a0a14242fb83c909c5127624b813d02720a3424e84d70bda080226bc48f0a0a000424c834d0a12125c1e4849d094a181c26b84db09c6038415780e489c704e438b44db8a12125c24783c90932181c252828d093a04f409c84d70a0a00041a6826301ca1c5a26cc02d1095135e4028873005a1ec2006c00d1965134e01180250ff91346282855c894b04e40c644978272063424b84a50f32124c014c0290ff9129627484dd0396061c240c13917d111ee3dc853f0f4911ae1578d02846708cc2e54061837e0182001c3d9000511862dd8560889b043c04f444981c20a1413140fd8af614cc07e443787460cac17f43ff897e0bfc1d1831c87bb0f1c32783ca87a72f0c1278bae879f20e441d800486db0d9448a400380060f1a1adc3a5076231aa1a9c85f10c2142a001c0030e390bf600182fc863b000c48f41cb8006072a031c00300c50c6e001898c8633000c4c443178006167a186c00313410c260018986841b000c106419f8006067a177c0030d99083e001820e85d3000c26d42e58006259a16fc00313c50b5e001831c859b000c36142cb80060c6a164c0030949002e001800a858f000c226425980060962161c0030611099e00182ee84cb000c66f41418006050206ac00301a9095e200851c842f085c12b40a38036028a12ac019022e311209ac2f10a26189a099c1eb151504c61bd8c7e80af10fc19e400380ae000c09a8a3680071afc02b81330272143c09880570a2e04e46768002838314d40e041e78036273202bc0570d7e2a5202bc05705be0b940f3852f0402023c51e405783ce015c54a420b8d8a32a209bc13d19c504164718104826b0cbc09b4133826604d41ec807c826304c44aa820a83bf03841304165863e2882098c4e504c9040618f810080071afc001813904aa32e417882f703bd000e35f800280430d4c0cc83fe800704e40018cb905be0b0c0f38145029204c416b813504ce098c01081650592027c16342c9826604d41e1807c858f0b9416b821f03d60f1c2e083cd0b8e173c0478a39147628cc2c88a40858715fc2be857b04cd09ae219870e84bb04e4637425584aa0974133425589ca0b7c27682d704a9099e27282df09da0b5c13184690041082e27282df09da0b5c105425d826204cc16f82d709c61aa212ac26708de0082125c1790a55082e130846a83e315ec2cb41e785be0ba40c74137826e04d400841df89e604cc27681350a5e01f40ff83e480bf1b6c365805e83970f741f08140838304f462b41b18afe07920cfc51114d21b0c0a44163842a067a0b0c429078d057e212842b078d052e2bf84608287073c038412784a6093c5c9408f8a2206c2031c41f092a0502025c2b50142047a024c28d0c1901060508120807b00f45dc8923186900f601e8c3d088a2eea01ec441087e2efa01cc6ef0891003e097812b001e00e411d808f00820ad404a81ef0286087c01e874f00c6003400288b70092012c00c801b0c6a22ec62a8121117e0c1425e8ac714ea10dc46084411595018e02082b5007208ec04a81ef011e04bc007812b007a1d3c01784d909ae134c16184d1000a004c024804b0032006c31a88bb024222fc25e84c911822314632873f0e86327c36a836b067222e451188bd07760f3a01ec12b024e001c0048063008a00f406a800509fe0bcc17b87a30f520a2454c83050f5e130c2128406828704bc095800f0072023c020814302960ad411d809503de001415a802f059a0b0c268812b025e012400c803d1166048426488c503361a6c3a18c6482871d3c003804302a9036e182831681b30c141b64041825204ac007808f025e22b43c9879501b2010449440d981b21d04007812b025200e454184d909ae0b2c16184d101b61c842e5893318ca16d449b40db8ad60c5c1828c65125a16ec49b40d9825204ac007808f09ae0b2c65181431252036c49b85b501b1050e09581290f261e5409788ad0083010400240db9946003c09581290072023c541802f09b2135c16582c309a231943a186d506da0c1449685b701b3172c499408f8072003c095812f0252023c4568a83000e264c48e893101b21a1c3868a1c81b30b341658160811f00e411d800f09a60b3416582c705861344095812f056a02543798125068604740f784e1097a02ec0478143116e1d3c45f88c51182003400288af01b222d42ef816302ce036c0e3871b029618640af868d0e8d059e26c82cd0586134412e40cd8df6) (q (ReplayFast.packedGroup 6 0x1dfc3d4820d0f5e15b41638269086200a41f280828f5f00a409d86bf18d606a425c87ab86ee05023d4c5010ade14ac0e186be8eff142446d4471827a21ec43c82a902061cfc3a28cf50d0211c408487a501761dc6142826088f71f3c43d87eb10561ff409484e3055208ac0da8770818311ec06080bd0fb1002e156800a81f303e41f3808b011a1dfa3d3c4b511d218523d1c6290f2b12d420946f3891a12dc0a0461b8de6186a3c1c1f7083a286c0554017865e336c49c8173002d1b6636c83c68f03061c5a946ed8c6a0c421bcc57d0795005e03b801685970de41b781cb0dda0b2c181477d815e004232ec0530cba01522aac55519711de63a086e707d9139e26f84e71a251dde279891884830a34120477588fe078a209c39908fe104a3b8c62919f9186e151861a8de71bcc1f546838c521a0a2cdc4990c1d0906120859b04011cf6161845b0e791dbe27084ef080d1db61a4830918a91d661b78c8c8ea7143c00141e58a2e07d410c81e48e1714d4385470f874a0ecc029464d8a1e1c3a22cc4590c9912761c2849c8e9f115c1ff830e8e97007417447378a6631ac2b081c70e351c860fa8a548e3b101439c466b87de0502065c24d0cd6032a10ac5cf07c907ce25b846e83d3093c65d416d8b020bdc636416389de326201fc16d007d056625e8d04829715fc0f9814b042a058c0f4858f02b11abe1fe83cb078e315452784b90916275c0a040ef817e03ba037c00900dd0836140820c8c8712e41d18140886f143c2a98cdb0c86064420f8493097e10dc0a04219855605240a38239059905562148218807f0554178832f1136004c1d78959007e1aba389c2d105ba06a2387cc4b18fe0c7c1ff470d838605e416981a88e0326ac00a807706011bee00e834c8de71b9c3a046ef8ba608442e046ed85fe32d41d181ca8ce7126c03e463d8c7a0202072c0e10ce60392371c2dd05c6080212bc4fd04ad1b7e687807c8db3185c03e46cd80ca014a274c4b9071a13a4234406f838a01ba334c2bd0cd11b1604a81248d87074411c80d48d7f1874299855a81b30e4c06c46b7848605e2350c3950d411ace15084b302191abe0e2806c8d5714645d446a988420502346c2ab0599194e4f0865300c1104e2098ca0865b0cb451046878ba20502341c4ad19a519de18283ec882b021c11380aa845f105411744a38776128c37c4245848a10c46394673855e0492336c0950cd31324090466189260eac0a040d989560362030c3a100c119660c38bf08caf10940a0464f874632da326c57d07f60f2a2c7c281055a03521dfcc490db21cb40ed83bf0b1e178a31fc5090b8918d621683a50281189e2cf81408c0f14143118558837300040dc427b88063152137c26f04f6216a2f6c7450d0227ea2efc5010ada14aa2eec5050ada15722dcc5050ada15622d8c4c10ab1167e1d3852a8b2f0ed42ac4591907e20c40eb88528b132bc4577829115cd15ae26085f0882f105c20d88628abf04ec1278b168a5f125c0a0408b811620f404387d68117022404587c68a3b1e843d683050f4d13fe25f84c10ac113b601484250ada0502272c1090b721862271c4af096a2242117c58d045e1722224c001027a0134156844889bb14142b044d989ee1562192c3250281127e284849e89af14241ea83c6899b070c0d4449f884e10841e3449d86ea0502191c3230281125e28483f918aa12e41e5447b8002214c05f860088eb14041d58980889f1404217824312dd048e0e48cb28097012c09143d3850e098a014c497005103ce15e8401024100a601480f301050a5e09e8139052d03ce28485010002141409e813909361244181834d07922f9c5eb8be501e62e54126844104262fa214bc127027a04e45f0824d174107360e6855c85231114129885281931a5c33680c884eb1404293418b852204e40e6818a844b0e4419c836a81ff000409e828112d900a624e84970a121404492849d094a125c23a813d027200a4145849b092203cc039820105a608841208261044a202c402877710021fe440485dd082e09d42c480fe844b141428485f70792140418182250a0a00041a681390e2e224a112c4810a0a00041a681390a7e1c5c43940298a0a127409e8139092e01f411f820105021424014813f8c3a17ca014c47b07a604f409c849700fa08fc100828104da0b74168849d094a14040008029145a04fa014c47b07a604f409c849700fa08fc100828104da0b74168849d094a0004014848d027f224c072880510a618ac09f80230ed504fe09584e909ba11d409d813d00e202bc003821f02421fc441f87d9036a0a5c11280bd027d00a62278187094a00a423d444f894a04f409c849700fa08fc1008281089e1fe4619824f1825113e24e8497093e11ec09e813900fa08fc100828104da0b7416884d909d21374011802d0eca21e40368071001218ac22780af017602f409087ce889f1424282850106a604ac23a800101de135c33b80df089e0114087830f10de1944266887088f70f4c24e84a50a021e643d8848d145a11ec24044d782722e721e9c001027a04e424b807d047e0804140843301ca1414284849d0bee127c16884dd09ae13b41e98889109e030427143d3847e141409e813904020a04284849d086617dc24b83c909fe216c06083d309ca0eec2ef888f0b66228227fc23f0a0a) (ReplayFast.packedGroup 6 0x1424280850507ae17c42fb82bd0dc10f5e20f83d680471d4400684c3005214242808505004601ec23587830dbe107c0a0859d0bee0f5e1e183d707ca0d5417f459d804604f409c807b0ea200442ce85010f251e0e011807b0ea200442ce8501027a04e43c18793848214b23c1c00d0986008c03d846b0ea200442ce85090a02000428285f30bee263c29d87830b4a0c241eb83a7075a0d2a3c1c029084605042a7844e88d704f4235424b8a0204ec09c85d304951dfe0a08779884614b23b8c0110eab14044b8459d805204ec09e8139047a14f40bc86e30b3a1b7a011c0230eae01ea011c75100221dc40118c850a79008e09c87550f2e008c0c687e48ee31d442808a148eaf04f409c8241001a16cc06e4751801a130c014874c8e7b003426180290e7a1d36210874986b6050239ec00d013604f409d82b5043e08e4377c5b70c3d1b9e28286690b2a0482370c13d04c20a14140807a8a7b14044b74041857a10c42da8040801b003429e8029127e0502366c5010d851ae609786b88d87153429346b9825a1d2233bc4a301a919be214807c82f7208c42c817b1011128e0008505034233ea23bc4770945003633b800d0a1204ec282813d097a132433785f1055e0a1c1308113043e171233bc5d3072d19be2848505097a13242fc46598ba6187e280852c8c07109c296453d8a7a0e9c30e85b88a7b18742ea800c805b14f401687fc8bd3142428280d1019e17e22eac501027614142ad855906ee0ae41d281a9038614aa29fc2350f0500b629e802d0f3114f629f80230a7914fe3a680270f4913c6284850501a213c229ec02d0ec914ee280852a89cb14f4272402d89a600b43ab4007827604e40e7800702f1036e20680da8a3b142437744f1819e17da272c8070a72202a271c243025512c61da84b0899f04e43b487570ece1d8c1828658899715b428085290a4e070c1d285dc896314141d4848900861572244c13b0a0a0ea40e2855c88bf089423c8c4e889f0ddc000850500aa0ed42ae406786ee00040d0806700a90e4e2b68501027604e42948527066205e218ac13b000204e40e181790d9a06a2163c2c70f8600d43a842c7806e00cc3ad429d96fa0d9459b429b876a0ec4009427d800201441d48058838b07140d442738c3e05020e9c5d3035704f409c818b8852175431e40f981f2022c3b941678f8602243bd415d889e14b2095c5010a5a0ec4298400d8c3a0032074c5090a0204f409c828b13e2080205ec23d08f5003605e8cab001a174c28485c50052141407482d105ba0a1c0f785f9013e12e42188315028103a60068cab0052173c30840bd995600342e985090b8a141405e85f9050e158418d8c6a817b14242e28505017a0acc2b040bd801a17a465585d30a12171409d85d703de021405e80e909c60e4c42e87bb052631ac0c5831b101a05ec41240e9827a04e4655800d0482174c28485c50002175c30087d70fc61e4c3e2829d095a0a4c30c80d50e5203a43de86c318d503a60d58629053a265409781670ea2074c3ee40bd8a12171465585d303de027c042800d0bd204f409c82410002175c074812b02ba02f431482c7095a09f4300829d0c321ca4139808284fb04ec2eb839284e701dc292851f0f8a1ef43ee81bd132902f600685e90a12171465585d303de02142eb815d013e10c43f185e910ba02f414d82730a12171465585d303de021444884af0e7a21ec243866e82bb057444887e310ba221443684af053602f4182840d02120fb4373867c82bb117c163815d109209f43e642c78fae214413ec0bd09c90576000840d02ba18043e8829d060a1de430c415d881a139427880bd0e8221343738676801b32ac2e985090b8a00a428285d70be617c415581ef010a027c218827d0c860034238815d08be1224163886b111e1f84441840d060a1de427844898f261eb422f851d0f4213c4206877888e304f406b877088bf132c22f42c7801a00a428285090be232ac2e285d30be60aac0f7809f086209f432185d709120574163845f899e12b4258847110c90b1e65585050a1217cc2f885c50556174c0f7809f086209f4014864302ba1224095800d0c52021409d85d7058e0e4e15484f10e8a1a04086802f0e6d0b1e3eb87d107261f320aec0290c86147c635400d8052141428485f1195617142e985f3055607bc04f843104fa190c042813d11221f8c4508885095e04a4315845f04c2253416e826d05020a1440688330f7612241c9886d0756003416387f3045614ec0ae888b05f2236c1f2453b8a76147c44c4393881a0c141c9853e88bf18ac0148643110a117c06b82c302821eec436838f09121034182853f8dc21ae2272c4e30552139229ec53d0a7e225a26ac3a9002511c643e87d1110a103426a427d8a0a32ac2e985090be617c42e282ab03de027c218813d04fa1194163826106a70b7418ac56d0f5d09f62eb8cab0a0a14242f985c50556174c0f78085094a0c5413e809f11b6141428485f30be21294218847106a60b743d7851f0ff60a1401687a088f704f409c860288e300a428083e505fe0cac0e5851f0972181a1a9c5d3027a04e4100877e84fb174c28485010a0a04f409c83530f9e1ff443c84e304fa11c42c385250c0611ea3bfc26101ae020a18ac501062a0bfc65585d30a0a14242f985f10b8a0aac0f7809f0862))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac0d8826102910f5e20584768727123c308439185e2262a1aec2a90f4d0d06256861a84ab138412a431d89960e4a077c47d01dd03ce26480f2862f0aa42cc41e389ce078a171c2b50d890b5e15a866c858b07fc16b41c185ea0702143c4b9068109c628688e484c308e434642258afa1aba0f1c48d0c8507462138660835b173c2b9850d0b4a0a34472413f85e20012081c92f1a220042056c5c50b7e19443b784c30073108c0a0402385720acc04e400d804604fc00680390846108403fc5010aa2149a011c00d0072140426f842109de0c74014802300fe0d7c40b407f801a00e420f8023103611fc212877b0846208c11a807f0b0e078a011c13f00fe142400680390846140420f85a50c12008c21280bd0b56129426f842109de0c7420485870052175c0e8823d0a7a00440e7852701aa153414a835f03be02b415582250ffa1f3c43b887b109606b4081862d04e10896112889f04c2222a112c629044a1f343fd88691092040c0d68271846a09c439d4225844a1f7c3ea8261846a1dd2112c629096a040c2098741110e328c4ef41df817a1dcc3c2878b12361e443ca8786815b077c056865b0cc61ca439186150b92227a0efc227046a21020e8c00d00721084235413f801a00e403f84df08461404284841f0b561694304813f084213bc01485050a4e14b44af81d101aa18842b081a70389032612680c9030104fe2108425084600441eb4039827e15b409f8039005e003401485050282159c27f8177827605da09fcc6b027e00340148267097e05040a1c5010b3d00e609f800d0052140401c8267097e189a01cc023001a00a409d80010a0a00e40a183ad02821bcc260856703be13fc18b82ad06ba071c1f981a8828700e409f800d00521404282847102820eac2954039827e008c00680290a020004282814307e600e4238856b0a5500e60008023028601640d3802907e6128c006813d0bae0ed42a78141094212dc2b3828704c2035405d85d30071050e0068029027614140a181410ace11c427f8177855a13da0a1c56d18d504fe0068029027e12fc0a083a704ce03b403f413f8c3a008c01480010a0a15840e185b90282159c1438353055a03541f98177028502f6094812d0ee501fe162861d017a04fc011802900fe08942f48390817b0b44171407f805218440068425083e1874162813f0052142428285f10be6035c05e807e855f0abc0a0439180520004282814106b619dc1a9c13b06a50d6e1bb859707e50d4e15684cc83bf003428284bf050e16c40ef42c5827e0b1405e807b0c3a00a4006824706a614041c884b707860c2427683e506b631ac32782fe872300a4284850519a90d4e03e8083047e11ea162c00d0c3a0894123c425083e01f2120c1c50021089628285090bf2159c01481410cba0b441a9413f827204f411282410a121414100828d08f604fa120c225048204f409c86e300460034014813b00021414169895f04ce10842b5814100a60ec438f42418052331c120403980721f3c43d85ed02050896014824704820a1c308403980720b14085867f0d021b543a28619110a089444a40398fa21f6423c8225067200e436842c582520b1415482a1110a227c44a88450722117c11d841d0f2112262848501027213940018be8848f00a4006874d0052091c16e85df0c2209040a0846b0019091e0068247084a17dc14386568537004c14d806580ca12222fbc00d048e109401485050cb2035431086e1028212fc2fb46e18c42141432e82ad0cef156c1d385608cbb00a428485050c2217ca0efc023001a000409e84b703bd17de2b385b1855a1582123c5f70b62091c06a800d050e11ac32bc0290bbe0502143c241050e159a171c29305c5091e2e982468bef17dc00a824b0a6117de31082d10b62003401485090b7e108c2b681410bd3184412045b18dde00322cec3a704e9077e0ef85668b3312d408642df80260b7c1d486568ad710841d981408acf00342848505096e25aa278c209129d11c625f85b088d714043bc43f380a60e2c3d542e38a1214142f884710be50b1e1f98140848300342848505096e15aa018c2c70fa21d9c018881880cf1f243b080311025008e120802300ce264c635424180520034261802300ce0ea40e2c141084a01b403581cf05bd037609d81c480cf0034033841f0a12108c28080dd0b4a109409e813904820b6c31e4241801a019c20f80dd084a01f401484f1199103761208023008a037415e82e3051a19da171c00d00ce1094157c41f01010906011800d00ce130c2778029084a107c171807105be08f404040dd8046011402184dc80cf008c021800d098600a4227814080471cf42848567001a130c0148023084a050404b800100ce19d41bb865c80cf04f409c800d0046025c3a884250b66019c12082450026174c01485090a0214142f480830b3205d412c85f908ca29dc3a783e480cf037400684c30a12141433486f70be5008e00684c300521424282813d0272008c157828b0b3a174c21187570482050423585f3057a263c03380d48b3b1d4400882af07af14044af8970855f008c157861d0bd10abe01182af0526265a157c0230ea2004400684c300521424280813b0a0a04e42788081083e05041eb85a70ba60abc2f9898f00ce05e42ef42af855e1b821ebc00d098600a420f814109e2) (ReplayFast.packedGroup 6 0x214620800d027a013418b80330ec201bc4a18007187d047601b850907960fd4052811d053a137208ec509079600dc1fa80a50a0204ec2da811d0e363334209411d8046003409e804d109a214428483cb10a6315401e8305109210bc01485050aba188c1634037804614241fc803707fa11dc08e82b501590ff6011898f0a12025c04a85c4806f14241fe80970795008e28280370682008c2b043f9801a00a425e846e804704ec282802309b10d064c78339813e16ec04e42c38ac20a7609d85050e26310418d8558806f0b0c006813d009a00a4000850507f20ee41fe829d018e180401b885308de07cc25d885110ba02242088561080a038e1a08834806f003409e804d109a00041fe86010672204c01b850908660f2c201844b106a021c071845185222cf2225c509079614142304403909a204c01b800d0a0a2cfc043846110690ce62198001001a04f402683fd0c0204e42028835010e038c19c8b7881c72d9c59a836501c62d9219cc00d027a013409c829116e90a761fc83fd05860a741e78403080a142421983cb0792107c1d8800d005204ec09e824d049e2f045a38ba9041220e43e3833906ca00cc41b81d10ebe0ebc2974405827604f4202440388660ec4006813b027a09341278bc1168e2ea40cc881901c60d940e843cf876209341d8800d049e2daa14ec3f907fa0b0c09e84030b060a740f9887f0fb200cc3b583cf006e207a1e7c505079e140c06e43cf988204ec38983b1001a04f40268139063616441ed820083e7003401481f2853b04f41fc83b9058600340148509027614141e58c5508de074425d84dd0e2631042ac831b079e146414e43cf800221f41e788850f1210441a0440387f20b0c0068029027a100c2378497096e112c0e8416782ce2072225c3f907fa0b0c1d8800d027604f4126824f17822d1c5d4819906ca0f1440c840585321c6a201c3f907fa142409d8505027a0f2c3c787d9010e20fc14c85bb07a10ff6284858b0cea0f2a1fcc2c30a0a0fd44c7859502390fd61ea800d04fe0ec409e804d00020a5c429860107de03ec222844317160b945ad40fb87ea11045af80fb171d0fd65ae80fb17190fbe006813d009a09fc42983d507620fbc5b584f1168d0fbe1f78b4505ca2da21f7c43f16ce13c45a143d5801a09fc1d8813d009a04ec48c8853049a2152161c00d005214240008505069e0b0c23686450976171400680010a0a0b0c322834f005211b425e809f097604ec09e829907a31c6c2b043c58116082407c891285871414000834f069611541e282c3005205041d7801102720eb409d853b0e1a17721e2c02907aa1b7a1e0c4d702810ec6006813d009a04e414b83b082c305840a043b1831a1fe40c38bde86fb06343fc437b8a1216f21b9c3ad0ab10d7e0008505074a0f4218cc5090002141418c40b9805202e21a4c38503a10d160068029097211ba1a1c00d0052182a14bc00d052d0c9628c81d086330f2418c8378863f10fc18f82ff02ca0c8e1a883cd067a1b1c6704313989631fc17dc3e706c2245217cc40501490b1e1d8814084a309440ed420b86e6082a02ac3b500a905b6006816c851b1b04369423f85f6183c1468a8a83a307441268253183907465d6824f177d073602280108393061c5fd418f83921c9a098c403058d03d61fa8140815b0d0c05640038afa000a05cca4f064a0c42048c71d012214d41bd80f50172289400e873907ce04c40e6818f03222bda0e6c191164d02e61bd819101ea1d2c04883b90e7212dc236848b09220dec04180b900f9063e22182530782179436b86130d2624842b040bf828a0a240c74091812207440e6813106f602fc187837b0a6a0eac1a583fd062502fe11f837b19ca14d41be8b6301ea2e0c1a283c5069216144c883f907de19d402680a7170205045bf85fd093612644d28961017e282a139c45508bd08fe1bd8455089605041f78c5483a30dec0988191164107361bd8535061e1ce41fc83c303a20d22048c09107fa1ce2053c66704a6093c5d5409181ea0dec1a281cd047e09cc512801d061e1ce41d583e702622ed45ab8c3106be03ec129849b0926061c0bf86910caa029c04842e5849e13c2139c37b05ca08fe0e680f506f614d41a2834b069200742198131176a2d5c61880fb04a6061c64041cd826230b207ac37b0a6a03d41a4845b08a20c3c39c8421064502e611f80b881eb1c7427580f506f61a2439c82f90c2e19cc36f40f586f607342cb8081010613e4142829301ea159c18782e5075609cc2fa456786f613e429a834908b61d2418742f9861e0be42b341cd8b2e07322b3c30f0756159a2cbc37b0a6a04c4662876d0acf124c1af41cd86f61a2429a8083199229c424d8348831f330c0e6818e89ff108c293448d8aea18242d341e9828a051c0c181eb03d1079e00d81e701460e0c24688e700b2046c23643d187a2109c0a044fd8e26157227dc1cf0021083e00e820e89ef003465c44ed8e26330a090c4c3012e0482273c4250de51336206868289970bcc667448f847a163a23ec01900b1054e11c8152870313f427d8cd884170e040a0405f887e017c34b86a304161bd223bc675023e131c62a447186a217fa235c6d90105117e2258140883b131c02544138ade14a2186c427061903360668a4a82a7070c0a9817884c314440d8c1f50e42)) (q (ReplayFast.packedGroup 6 0x4f4026883510260a94011802f07620004086867d0cfe197c34d819b040a05343f380070156031a024c13b027a142433482b50b7a174c10f40358052000402c827d097e0502011c00d027a0134037804b004600a413384bf00ce0dc40a08423006a01fc4094035801a04f4026806f009600a401184bf00ce0dc40a0842304ce000401a80c70092212442c85090b7e153442b81b301c5012601a800d027a0134000806f018e008c014804b04ce212420d80c10cea180425f80670b7610142db885d1026216415384b5046a0dc463281410e82107c651884f0b9208bc2c384db0092209a037c06707620034000813d049a033428c82e903a1012e033802306fe0304033803500460ec4006813d009a1424280813b0002012c05e80c307720c641e38433050e0d7c17f806f018e2144300884b0112212420884af07322d8c5bd8b3b14ba066406484870df101be01a804b01820f3c045840502ce0ec4006824d00dd02260008089018d030e0608023006a00a403380c3028203742848501027604f40e985bd0a9a189410f80f5847214a2071c39d05c1037628485d10b81022e04580f90f19030601a802301c6019c06084010185030601184bf005202e61fb814080ef0fdc04f4067806a008c033807709c2341405c80c1013d02e60118345006a01dc1d283a9002202e4006813d009a04ec58b8af505222c42060c09d0b6e25e205cc02300ce01dc1ba83a507520d1401a83b1001a04f4026840501820824192883480ef019c01185510052140403b8267097e025e27f814080ef008c0338557006a142403b84c7013e10142e240778046019c2ab80b880cf00d4011802900ce025c1ea807701ba038e20e809e81bb12fc07a838c812f008c00680290a1200dc1ee866b071901de006813d009a008c01a806700ee025c14b8001018e02e425f84c7011321440448600817300a4284838d02621bb42de409780460d14006813d009a0f3c409885303322cf459a8445167d01de0338023068a00d4006813d009a00a4284800104ca263c1a0816313ae0f241ea8077079e1804409885307de03ec0cc845080ef142401183450052019c132816313ae0f241ea83b1001a04f4026820900ee16ec14b883480ef008c26280b880cf008c1a280350762003428483a9074a019c03b8341012e16d406085b307ba0f141ea40c18022003409e804d0b11025e4bc802280ef008c1d385050ab501be03780cc80cf008c1d38505131e156a01ac035131e142401184c7023e025c17185c4806b019c01a8023005214041b8855106fe050421784310a4d019e01a80770046038c14b800d027a0134014813b1026019c0cc83a901ba0dfc18c885302822e9c212842b0181038e03b80230762003409e804d00522d1c127837f06e203740a0831910a610942158b45018321441dd884e806b01dc011800d027a01341a280c110a600d45a18b47087e267c01b811d07520e9c3b0865310ad00d601a800d027a013406088130046019c0cc83a907aa00dc08e40c1804601dc060811d074a0e8c09e800d0a020bfc05340c18046003409e80e3069101be1278199168d00d603b8023001a04f403780c10069038e28c80cd8762003409d885481830e141ba811c80df04ec0118551001a155c3898345027a013401480010c02214c42e8857025212a4154815f08f20e6c071806f0ec203342ec80c082bf003409e804d00460d14429884b0746047401b838502b313cc1ea406f8aae21741d4806f023a212425f84cd10a1038e00680290a720306307885a80ef008c1d8800d027a01342848501049a056403b8345023a214c1d283a305fe038c060879d00ea0f244ce40e38046056403b811d074e14144c78d050ab501de0ac80230052142403b815f06e2050203bc15907620934006813d009a00a4284850108da030c429814108121094215842f086221444278cb510b20eec07180c10f3a01cc03b85ab0b1a30ba071c15907620934006813d009a263c08f82e310ba0214071415980460dfc006813d009a0ec412680230972214c01b84c5097e14241ea81590522110c5ad854b129d0566011803707aa0004006813d009a0ec412684c70c0212e442984bf01f60294101894f16ba11044cf411d805205041c68425085e0c4206ec4b901b9030e006802900021414270846d144d01de41387c5018620c201bc509108d00d60e883b10276093c3554023852e008a019c00110061fdc046864a8047008c006813d009a00042828139109a00dc1a5834f0066204c03b811d01ba00d41be411d806e0004282834f006603be25d856081bb0034014850908da057c0a04035830631540008505069604e41d783ab006a133a03bc13909ce0ebc0c687610ff200d601a8780806714140008037069e0d2c006813d009a2134011813b02721c4c51487f90066156403b83ad09cd00ce000800d027a01340ac860102720aec06e876100661e0203bc50901dd00de00680290a1200dc23781f3097601dc077c29d0b8901de01b8029001a11bc25d84dc806f00dc0118029023a109403b84c1028203bc01484250bba0502077cc41057616cc18a812a80ef008c006813d009a214c4268001006e180425980290a1204ec282885d09ba0aa4389855918ca1cfc3a28c630d020b1c1fa83c907b601dc03a860d104e1e7413780ee858f) (q (ReplayFast.packedGroup 6 0xbc01180bb027604f401281cd002a1dec3e1841b00b6204402c82ab0472087a02dc2a1010e041420a4025808e00bc25f8029084a02240a0881300b20e9c1d183a91022208440b875b0c5e06fc030812f0c8208b4012880f00e61e6a027c51900b5011e02d8519009e10cc1b0800d027604f40238b0b0abe2b341c18b1080df04ec09c81c300fe174c0bc404f809e008c0378ce8808312fc014804080e3003409e8070811312fc0118029084a050401a83a30752045406780130eb61e6c12182cd09a5011e0148001009e011c008842507e5016e1bb805a80e30b4c16d826280df0034027844880b700a425f81410846140402d850900cf1b0c2df405b801a04f42db897900b60aac13182db03dd016e02c813b027a0a642db8051097e00a40a0840900e201fc40a88230ef61d6c11a839f0b51016609e85b700a216ec01780230176073400a801119d20d641d4830910461dec41287c3082e08d44fd85690b95014625f80290a021094021c9770281010621287aa80470144020802300b2010c0288041001a04f4398832480870144020800d005204f40218141198a0c92021c05b0086019c0068041027a0144187832480cf142409c842d066610840a985c080b701040068029027a016c0a0856d1346029a02dc0430a02016c2e8852c80b7142421684210a62153c2de4055885e14b2021c5050086016c2ae404380a2010409e800d00b6010c62a83248087008c0208055079e00a402480430171016e020802300a20166006813d07120c9202ac02300860104006813d00b201541c481d080b3021401180010dce016202ac51900a301041d8824d0199010e0118041001a00a4000813d09be012c02c820b070e00dc021404b8a0a1b92024c001074e0152021c32507a90106011800d027a013401485090002012402886230086113c0a0804b10ae153402c866907ee01042e0404b801a04f40268509009200a402886230046010c227814102aa213c204883510260a7c01783b1000214142b181b30aba0e0c1a2885307920f54104814d0fce016c3b080450c0212a4086804b0cfa174c11e8ca310b208bc413405b801a04f40268049106a0ec401180430a0a158c2ae83830a1200a40288623089e05040aa834507920f5410488530c5e213c312800100b604bc1d086bb07ae0fdc4284043801a04f4026802300a2153c42b806700861d84017865280cf003409e804d00a2155c426806710a212ac31185090092170441a8023005e00a4000860105420234086867f0daa0364424842d0e1e0502033c00d027a01340288557109a153c42b83950c5e188c0248835004600bc01480010b66216411480670c02014c09484b3054215ac424825b08321c6439186cf0cf21bfc1b5810b066e10d4237885280cf003409e804d00a2155c311802300520004282866901e61e7c236864502b2214a028c00d027a0134024883500461424000850510ba17142df862900ce0a8c2e988130342069c06a826d00a2010c090804f0ec2031c426855918ce14843f386b9044e1d1c0dd8a0e80a3003409e804d10ba019c40980490a1216fc2e28423106a0a8c011802f076200a400085050c020fcc1ad84b5008e0504632884d07f61d14322868107aa08243594049804600bc006813d009a04ec0008051058201bc42c80490b760d1c42e860100ce12d44098c65034e1d043a28681062e021410f823b0de2031a037c00d027a01342da806f10b90126028800d027a013428485c70b7a01242ab854d102606cc42b40498a12171c2de862500a2008c006813d009a04ec00080890092087c02c82390a9e1f9c0de88568113003409e804d109a14242e385bd0c4621442078051004600bc0148001010a02a442480a30112027c387842f0281028e28288130aba06bc29187e68113008c006813d009a153c0218857037e1d82028c00d027a013400080a310ba16ec2da885110b2014416b8669018e08440558235025a19a4042862d081e18943118023005e003409e804d0052204c22781410112213425184ab01aa09b40548849093e109c23681e7109e214c1ea83bb07d6065c50786ea815312ac18280d90dd20fb2044c12d0cd202143168023001a04f402683830a9a01141a288570ec2214c1d080e307ae2124213884e80a3003409e804d014621742da88590b76214420780230c4a000404481ef013e02a402c80510a9a001c29840a98046003409e804d0002155c2a7884d00a6215c00383950fce0b6411940898002003409e804d0c02028c42e85b510b216ec4288023005e088411d80c7011202a415288130157155c2a7884d10ae0e5417040a9895e043433e865f0151028e011802f0762003409e804d0a1204ec00086130c52019c40981a700de21642de83470c0204a425a82a918ca1d043a2872919461a0418b8085043e088411d82370d62031c41381ed032501be011800d027a01340338813034e00bc00085d30b6e07bc4288085095a01bc08d86010552242a037c6130046003401485090002141403783cb078e11bc214820b06960dcc139406f804627b4006813d009a00a409d846d10a6028c3bb40678c26008c006813d009a00a42828195054e113c2b0838307160d140a08853094e31943a08ca30ba2003409e804d004600a41c581410a12000442c85bd084a07dc063404b801a) (ReplayFast.packedGroup 6 0x142409d813d084a170411d8095043d022600682ce80ef132425d807680c7018c012808c80c7022403980250a12025c04985bd0986018a04bc50903de026c2de4093801a00a4284850105b608dc2d5860c811301cc03f80250046003401485090a02000406f82930c1a02240a0837b00c616ac046823707ee07ba046c5090b7d02260398077004a021e25b837a80ff003409e83d280ef008c0068001027a0384073829304c501ce006802905a2183a030c023000212ec15880e680b70ac426e4045834e11f2021c023000201cc06f80e1041a12dc0524037801e181a012c5cf0685004e00780230002045c029400f894a00940078061002600a43434025801e0e8c1d4802c801f00a402180130846140401283ff001e003401b8079059e24ac20083e4806f009401b8029008612fc009842302820e9c2e9813d027203b431e4043804a00dc009800f004600a40008505013e044c0688043144e1a1a021c013004a00dc0078023013e02842da8113089a0c441c683a70ba90096009802904ce009431a40378026003c01b8029086212fc0a083a70a021414057824b0b66010c2954025804a01141428060806f003c0578036809f04f43fb87f903ae304a013c75d0fea009c4154037802610c4014813900b600dc0398061009e0502030c00f00460004030405b802610c400780230052000403a805b0282018608984b901c1016e09c804f87460ea40c6802c808b003c011800d027a044c01280a50556098a01bc0290046020c078800d0a02142401b860f0b5900de0098023010603c428483c70862003c0068029000204f401b80a50436098c01280e7130a050201bc0130052008c04180f1001a1834218800f0272044c0a083a7074606340238501196a2c8a009c05b001e0114009801500c2008c01b810f0d6900de0078077006d0116030804f0026003c4a18045013a187c033c2390a79018601b801300c2109420f801100ce14f4037c95f0101019e009861e80c3013c284854d0b79016e01b8013001e1404059404f802609d2021c1c30ab500de0098029006e01c4012859d028100de00980290a0200dc25f804280830b5416e8262806f00a428485bd063a0992009c0290a12099c1d2801304ca16f2009c00f085e18c4213800d0a12140409e8139002608dc319820100fa0b3c4f94033801a04f414082628027109c2178080801f00a40098509001e099c02c80250c6a16f415b81ef0a02153407a40138052003c13385090b8a17042628634801f00cc284800f0b8a004c019800f0a12141409e83590b7a14842ad40138c3e00dc02780290a020914009852b07521c0c0a0838b00d900ce01b80330082013e218861e8083003c01b84c50066010416980290282135463940418a1201042e08049847607ba020c0290862091414d8140806700dc014803304ca10c43664033809e00dc1218007001a003c011800102720e9c1d18041052a0b5415b82bd01be01cc06982cf008e01245bb802b0065010628083a305fe00dc0278557098a008c000844f024a010403a80de809f00dc1218007001a131400780290a1204f402c82b1059a17041318431050a05041d1802c806f003c033806f075200dc02782b100b5013e01b8059001e18fa01bc13b00ce013c09c806f039e05e401b80610d69016e284813b027a087c02d85c080df019c01b804f001e0c44011800d0276000409e801100de32cc29e82d505ba0a64131802500b6113c1b8812509d2039a033c04f001e14242e982390b8101860128023001a00a400081cd00cd00de280806112ee003c01b802907810186027800f06220034014813b0ba6148403083a307520044659812305ba183c0238b150a322cb2033c0e7070611a2030c0290a1200dc0b0405b805214242e285d104c9013e00a800f0622140409d853b074e013c296805b01162bb428c8aea80b7174c014813d0272131c028c18b0281013e29d83a7001e00a42848059004a05042a68546806b01642e240258046000425c84c701cd003e0148501097e003c3bf8143001f003c28083ff097e00a40128425028200d4020c3a3074e008c09c804101e2024c0068139059e011c5f44049906e20ac23988750eca088c13b8098808f13944ba40418746090c0038083155200b201ac029097e10940a08023001a000403a80e50786101c1b78468804b0094007850107fe12fc011800d005204ec000813d027200d40a083a70752004438685270ba6325416a82dd024a098c073804107860852020c5010a4e174c09e81390b9e18f201ac00f097e00a42778423083e02040e2823d002214f2012c00f0a0212fc014813b027a04e414c85b7047205e429383a702821094120400f8046003409d813d027200940ca8041053216ec2db805900a2011c11c8179001e073401a8ce90812107c1f881e30c7a161c0ef8483113e1f7c43488870f4621da023c6ef008312fc014804105be14240238521010d011e25f80290a020ddc04b4041897e00a402084230f5501063aa85d30a0214b402085d3004a065425f80290a0208f42938049055d00962848501008e013c012805b00fe01842e98066810f15342df407f897e00a4280861f0846189a030c00d027604f409c8c9505aa0b7413188130abe2c2a02dc13b027a04e414c85b712d2187a02cc071055607ba012c047102a)))) (q (q (ReplayFast.packedGroup 6 0x1c0078cbc8027000400384ef18e609142714001800e15b40008007001e008c09d85050ab2157415d8013021e06a40e18015014216cc0954015800e16d409540138672000600080098ada001a000c0150026001c270800f0046003401480010a0a1574200802508c60ebc1a584690011009600785050ab2157400385b318820c7200ac013014a00540078007000215c41da805302761c6c003800f0bb9005600980a50476001c00785050ab216d418e4013800e008c0878111015e004c16e8571000e003c00680290276141409c84b10aba1c34118853b0756183c023802d0a0201d418184808027003c0118111021e001c09d81a90bb90046003806902ea16ba003c015000e004400780290276141405a80b7028200cc389801309920ae42ac81c701a9004e09d800700661c4c0148015002202dc0a080250026142401885c4806700a400a8011016e0504007802300021414019803501de038201ac029002a004405b804b028100ce0148015002202dc0a080b5004603c4035800f0a0a1584018c023001a000409e80610976339a012c007001e141416180110476005401180290276000409e82b7043e02c404a81410976039c070803104d1005600980110a12005412285bd0b820adc0244015801e004c003802300520004282851d002a00940a0806b014a039c25d82c2804b00442808431085e057200ac0110052140409d813900621adc00a81410862015200ac031002a004c28e801100d60294021826901050056009851d001e001c0088023005204ec00085050856050403a806b00e60384052803109760f42009c011001e008c0068029000214142128141098612dc26080e708921582003c011001e008c00680290002001c2128141098612dc23e80098892039a003c011001e008c0148007085e0504009800904a9001e0088025004600a400080370066174c2188141094201cc08b801301ce001c25d800f004611f4031802f0a1204ec09e85c505660bf410f826d0516021401a862b0072010400a87cd10da21242ed835c806700dc008800f004600a4284813b027a17042de823b056e087c4f4810f08c612ec0a080b1006500de01b8509008a01642e04045806e01c400780110046142428088e708c616f4003854f0a5500de0188071005e0044012800f004602ec0068029027a10c40a084a100da045c290847d055a153c2c7826304da0a0c31f8059010a00d431580390082005441487cd10da1fa401b87fa8083003c01180bb110a1f4441687ed006e1ffa01cc02301761f5c448882f10061fbc01bc129020e0aa411581b518ed00d6007888310d6223c00ac40d01510046014813d027200442e98045002a148401a806d00a100d60088015008a003c290850506a61572018c00d027a010200ac01100521a1c02280110ba6003c011800d00521424035801508fa01b4224854f0072027c01a40158022174c0358067002a011402d800f006e05dc4a180310b9e2b92033c045002200a421681410a3e019c036c00f004600340008505022e014c23e8449097618ea033c011008a147c007800d0276141409e806709fa098a033c045001e0ac415684dc808b008c000804501ce00442e9802900ce01ac0a0406783a60042022c023008a03440088029097a19bc0a040458052004401c85d3013e01140f78067097618fa033c0290022174c0d58140808b008c007804505aa00a40088039013e003c282806709760adc15d8141011610b42ae852100da00540188ade80cf00a4008803900ce0acc31f4039896e00e2033c00f09b9016e00885d30052019c21481410b0e01ac011807700f603c4007800d000204f403780e70892016c131406f8052004403384290282174c035800f0a1204ec09e83090976027c2e2821f05661372035c06f001e09ec011850900d501de03c847b00e501be22c802280d7044c08c811703de02b2033c5870022174c09e81390c79018e09c828f0189004601280290a12140409e813900c6004403385a5010218f411b85c1096e1aa2033c01100c60c24186837a80231404008852c8067003c011806b150e11f2008c0230066018c0688025001e1424280813d027200440e7806d08fa019c18485a5010208f431e40678a1204f404f83590b81004603185090022019c29e823d01020c242e0406380c6008c01980f1004a00a42848501000204f409c80e700ee132415e814100de04941fb89f30142147406a863d084e01f427d806680fb008c031800101ce01dc15e84c900de0494014814107ee00cc280851d01e2104c06a406f80ee008c031800101ce132415e80290282003c01980f10a12128c06a807d0b820554210806e80fb008c01980f1001e01dc031800101ce132415e84a301aa00a40a08501047208dc301808080ef008c031800101ce00a428480770b7a16fc2618097028208e4210861e80ef008c019802500520b4c16a8119022a03a40a0806d0102109c3b84063804600cc078800f001a141409e80cf01ae098c22482b10ac100ce006802900f6018c0a08073006603fc158808680e7008c000895a80c701f403d824707be04f409c86e30046142409d80010b7a055415b820d046e037c10f8201190e02140878713037214fc0bd4025804600340148001004a01cc03f806300ee050404480df011a01ec2d1807c811b) (q (ReplayFast.packedGroup 6 0xc9c24e40318c9a2bf200ac02100622f8c00a802100622fd457f8049887e0152014c029067900d60298698806300543268beb00922bf2016cc530e21009e0988c58802b008400a8021004e00b40488437160100b65f68bd90a1e0702013c021004e005600a8be4804f00840138bed17f20b940808b74804f02440108bf505ca2dcc0008afe8043011c003868b000e1464010802d004e2f22016c5190042001c5ea802d06ca10fc19f86c90e5a00c45e3857903f209242fd892a806300b41b2843f067e1b2400385190042161c48b8965079a00c4289824f0f6500b60038519005a0082018c007179100b60188bcc804314640038bc9008600b401080070a322f541278af917aa2f4c44d8bd106a217f419a81870c7100860038021000e017c02c853500690166353851900b62f545e68bd1087e0d942fe833f0d921cb42f18249042e01645b6405f808e001c34540358a322f1c2bf803480b714645e9404d86aa0d5c0e5832d0281011e009822517c600b600380218a322f22003c14b000e01345eb4007800e2d2c01f8ae1000f001c02d8beb049e017a003c085004214cc003802d02da016c5f2836504ae2dc4023843308ca0cfc00480cb0d91011e30e8581008e0f22042c00700b6083c0428b94800f016c5f3802100b6001c5f2836515fa055c223824916e203f41f4826a800f02140038b94810b093402fc15715f9016e01f801300422c0c021805b16020d94584836d07d22ba413c81950a29016e29a8b09160a093c0c383350d1e1a54382872d026a2c1c2fe805b077e1514579843306a21bea02dc24d0886179a02cc3e91229011e0f884950701001e233801d0a6e001c0f8403185ea14d4018402180b6008402c8bd9008e2fd202ccaff0043021402c8225010e0244010805f1601021e584805b80b62f64042c09101022bea02dc05b00df010c5f1406985e601a202dc64d012201bc57e405981220202008c01900220bdc0424011834a1ccc57e8935003201c4008402d85ee15dc286802c803300640b48019034a254c51f8533194e296c35f861d0ac21ccc02c852107160e5c2d084cb083e016c31e4085834a28fc02cc53300b2347a026c03f15f5006600c804d126a00244a9820302962ff41298bdd03922842026c14b0fa6006402680850346254c52d870b040609fc38b8009024e022c0448213010e0d840ee870707d22dba043ca01060e021a045cbed17b619ec5ba408980ba2f62043c9bd17bd02165fa8ba112a624d410e8084804300845ee4047849e055a00cc6bd0032011c57e405b8346016c0b581ad01a901761278ca90d461a7c365833d00ba2fc2042cbe117f22de41f489bc804300845fb401b8cca32a2002c01b00090086112833700422c0a040c4370a922f5c2a4806f886e01ba03fc24f066901be5f28021886e1524040807f00422fac1798033010a01bc5b8408585ca2d2a010c065010219c42a4819106c200844588b4a80ff01fc2a4800881030c2c040408388a603f2040c549179101fe21b807f0a922f9203fc4370a9229f41128be680fb051c4d3814880f707ec53440798d461a5c127817f03b6060c099400d8a220032039c57300e501de24c823e80eb070c24740738a220afa038c019008d01be0c883290efa1ad461f406d8a6615ec30e872500d5019e44d806719b501ae30e857b0a6603f41c985f280d3143c27b4067879a11c2032c2f309ed018e28c8bee80c3146460c4001865e02bc44d83550001013e0488bac808b146400a850f006d00560488be2801f187439b400980122e54027800f16c2052c5c98015174201145cd8063172e0184579406387d227e41b6820312a62d02022c57d0ea62e5200ac043172900265ca804f001e0054022806304f206545d08b9b172e0194004851480cb052c5c9404585e20112031c279043a181417c84c71a110186190845705f60c3a02dc19d1921016628d86be802b100400a40539a32179a027c04f172100462be83d918ba18dc1e3846b07f60042027cb95009e1464021805280ab336c191889a80a7143c0078ba1063e2e5a028c9c907c606b42cd8926809f2e540098b9a80970cbc61f404983220bec2a940018002040a023c001027d01160008554808700041c840418002251201cc001125d00de0008954806b000462140338002338a018c0010c8d00160008004805b0004285402986a2290a013c0010bdd003e5cc82ef001d00960ff83e304e1008e2bf81e50e41003e5d2800f0c9a2eca00ac0010afa0bdc31b821d04ae0de42e2850b097617ac685400d83ea0032009c50f00050046248846e801f14645dc400d9332086407b400986ca296c5a04007869a289c3ed40018a0a003c003838f00020eac00640018022003c00485050aba156415d800100ca001a008c00f001200040038331076d00361d683af08ea003401785590b66004c32987630ece00443b440138002001c198838f001e219c440888d0023036414680da801b001c1d680010022003c09d8505001a003c00383ad09a1003628181a88003001c2b68001001e141409e855d00460d640e1801319660b6c2e98071047a005400080070a1217043b785010a4e0cac1d98475071e003401481390312183c02380270912013c3c388750eca21dc0db82e08047001c29d83ab001a00a409c80eb031a182c0238b04802b) (ReplayFast.packedGroup 5 0x1600f851103aa15ec30e80170492001400586bf0ade096464185bf0a421ab200bc61d0af614cc384806d0291002e00f8511055a008403a800b028900060218000800b0b440fe80208007145c001400180260014000864d0a32009c5964015809a0bac38a832b03950016000864d0a322fc2000c001002e00ec00d8005002a00ec00d85170a320094571402782e60cbc380401b804e193400d802f0052146461a8c3b18322e1c2fe824f00f208243658ca914221a7434f81850e0a1bf439585930bc60cec2a0843b0d41006e3268027005e00d428c804100e200f40e88045182e30dc00d8b84808b01240228b6500362ef2024cc1b175a179c56e872e808f1b2c36d833d15b23382020c01515c500d63268027005e14645ac8c39183a01140388bbe805f007c28b81f512ae01f427a40298a3230f2013c64d05e20104011851915c600cc01e81d104262ca200dc2090036179a00bc017001e00161788004802f01443268027002e018c014843f0a322f645f9824f077e017434a814f0de9009e3268027005314645f640278c9a005c01380090e2e14645f78bf304a617f42f38a1f0e5e0f343658028804f003c1788136802f14645fa4001805e000400740159136023c67880168003005401a803b0c9a009c000804680770f8c21e8cf7139207fc29280770ac900d60cc851703ea27ac0a4815b030605f4348868502a2080c0c781e0800314641728035170e30d40008b2a806b066412781810d2a3124172851703b60b9c0f58207029224e40c18b2f0332060434a872d0d1e1c1434886490bfa00d42f085450a8610e42218c6507361d0c3a286d50d020da4084803a808f018428c81990a2e305c60d85fd0a6a061c28386970d1e1b6c382854506a20c0c16483cd003a276402740278a320054326802f18722cc444d808f002e0d544b1402582ca0f843ac82cb004d005601185190332009400a80470c9a306461d86f50bfa00b2023c0150a3230f42a48b32802b008c01285190332011c189843f00922c6c1278079006a1b2c36d8ad315a20052023c1990a2e193460e8047171208240ec81731661011e0208b30808b145c39a404182e6012a010c01f033d004600c8bce800f0044003401f82e201ea00cc019000d003e00780071692007c5a882250b99007e003800f169217340108069003e00860078b4a803f003c5aa809106262d3a007c047001e2f9c0238021001e19345f7400f801e001c5e4800f0042001c3268bca802b10fc28a833d19c234541b3836308fe102c650400f8042003c0378014801f0054022800f010200c2007c015008a001c0188041003e097c6778083001e))) (q (ReplayFast.packedGroup 4 0x1b7434986a5002e094457a400d8072001e003800115f2008c5854007800a000400e80430056003457c40058006000458940038016004c00180071791000e0028003000e09846004005800a001e1778006800b089401080051796089458780271809001601080050051008628c802100262f22010c0030a2205b40158021161900be01c800e805308941dc802900022f8a016c033001d00ae6048b17004e2f5200cc2ef003100a600882251795007600e8bcc804b14440b986ac803b301c0138b1080370dfc00e845d1449005e60182ed1745003603c843f008d002e0058005006222c4007400b8002001428c8be2800b002c006800b044a001400085191822309c00d8535002e308c60f8c250bfa00b403f401b85ee15f412e400b84c2002c28c801b012200140008c11184e0086288817303d1006e048851900022c7200bc1ff00e5002e00581ff000a01ca005c5110362000428c800b1822020458c400b8a3200040058c2501022c92005c5190002002c61080811641002e000800b049e005c21f83bf0d921a5402b802b02fd005e60f8081163d002e0008005184e020459340058a2205b40058005000214641308c10800b0014005c51100c900160028cf702de07fc2ba801f0a2209c42e783df072e123430e80d50b7e086c1628a770909) (q (ReplayFast.packedGroup 2 0x14440b98025127a0a24124824f00d600aa002c00b000209845e44001800a009c0028001001e00e4001803f003a0bc4008802d00ce0022002c003003200040028007005e008c00a801f0a1e00dc015800d0a6a006c311837f017e15642b085230a420654389831b09da0c042e18a8b079a0f9c0f583bd0dae) (ReplayFast.packedGroup 0 0x600640058001179200040028c01161a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21832 : (runProg 6 (evenMask 217) (s21832,get4 s21832 0) p21832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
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
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h2 h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h118 h119 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s21832 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4342,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1355,Z5727,Z1355,Z1355⟩,⟨(R u123 Z2231 123),(R Z7578 u34 34),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3181⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4634,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),(R Z6330 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2360 48),Z3465⟩,⟨⟨Z738,Z4921,Z738,Z738⟩,⟨(R Z1762 u66 66),(R (R Z6798 u4 4) u18 18),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u113 Z2510 113),Z3763⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5217,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,(R Z7359 u34 34),Z2018,Z2018⟩,(R u113 Z2936 113),Z4078⟩⟩,⟨⟨⟨(R u6 (R u2 Z258 2) 6),Z4406,(R u6 (R u2 Z258 2) 6),(R u6 (R u2 Z258 2) 6)⟩,⟨Z1413,Z5849,Z1413,Z1413⟩,⟨(R u112 Z2273 112),(R Z7734 u34 34),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4730,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),(R Z6373 u18 18),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2401,Z3559⟩,⟨⟨Z773,Z5059,Z773,Z773⟩,⟨Z1848,(R (R Z6841 u4 4) u34 34),Z1848,Z1848⟩,(R u116 Z2672 116),Z3862⟩,⟨⟨(R u119 Z1184 119),Z5264,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2050 48),(R Z7410 u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2990,Z4150⟩⟩,⟨⟨⟨Z330,Z4502,Z330,Z330⟩,⟨(R u96 Z1452 96),(R Z6018 u4 4),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2313,Z3335⟩,⟨⟨Z628,Z4763,Z628,Z628⟩,⟨(R u32 Z1629 32),(R (R Z6552 u34 34) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2433 112),Z3654⟩,⟨⟨Z927,Z5098,Z927,Z927⟩,⟨Z1899,(R Z7068 u18 18),Z1899,Z1899⟩,(R (R Z2755 u50 50) u53 53),Z3883⟩,⟨⟨(R u96 Z1229 96),Z5312,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7467,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u123 (R Z3049 u115 115) 123),Z4196⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4556,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1513 u85 85),(R Z6273 u118 118),(R Z1513 u85 85),(R Z1513 u85 85)⟩,Z2338,Z3436⟩,⟨⟨(R Z666 u73 73),Z4811,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1651 96),(R (R Z6734 u4 4) u18 18),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2474 112),Z3710⟩,⟨⟨(R (R (R Z1015 u4 4) u18 18) u52 52),Z5146,(R (R (R Z1015 u4 4) u18 18) u52 52),(R (R (R Z1015 u4 4) u18 18) u52 52)⟩,⟨Z1977,(R Z7293 u18 18),Z1977,Z1977⟩,(R u119 (R Z2839 u115 115) 119),Z4006⟩,⟨⟨(R Z1301 u73 73),Z5541,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u74 Z2180 74),(R Z7521 u18 18),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R Z3127 u53 53) u57 57),Z4246⟩⟩⟩,⟨⟨⟨⟨Z185,Z4358,Z185,Z185⟩,⟨Z1374,Z5744,Z1374,Z1374⟩,⟨Z2242,(R Z7596 u34 34),Z2242,Z2242⟩,Z3191⟩,⟨⟨Z519,Z4666,Z519,Z519⟩,⟨(R u96 Z1556 96),Z6346,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2364 48),Z3512⟩,⟨⟨Z747,Z4927,Z747,Z747⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6805 u4 4) u18 18),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2519 113),Z3826⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5233,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u119 Z2022 119),Z7369,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2958,Z4090⟩⟩,⟨⟨⟨(R u6 (R u2 Z265 2) 6),Z4430,(R u6 (R u2 Z265 2) 6),(R u6 (R u2 Z265 2) 6)⟩,⟨(R u32 Z1420 32),Z5866,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),(R Z7741 u34 34),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z588 u10 10),Z4737,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1582 32),(R Z6400 u18 18),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2405 48),Z3566⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5065,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1854 116),(R Z6848 u4 4),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 (R Z2676 u115 115) 116),Z3868⟩,⟨⟨(R Z1195 u85 85),Z5272,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),Z7422,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2995,Z4160⟩⟩,⟨⟨⟨Z340,Z4514,Z340,Z340⟩,⟨Z1466,Z6110,Z1466,Z1466⟩,Z2319,Z3384⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4770,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z6572,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2437 112),Z3666⟩,⟨⟨(R Z934 u66 66),Z5110,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1918,(R Z7082 u18 18),Z1918,Z1918⟩,(R u119 Z2816 119),Z3974⟩,⟨⟨(R u96 Z1238 96),Z5453,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2134 u73 73),(R (R Z7491 u18 18) u34 34),(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3075 u59 59),Z4210⟩⟩,⟨⟨⟨Z398,Z4578,Z398,Z398⟩,⟨(R Z1517 u85 85),Z6284,(R Z1517 u85 85),(R Z1517 u85 85)⟩,Z2342,Z3445⟩,⟨⟨Z671,Z4854,Z671,Z671⟩,⟨(R u96 Z1655 96),(R (R Z6765 u4 4) u18 18),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2478 112),Z3721⟩,⟨⟨(R u116 Z1022 116),Z5183,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1998 u55 55),Z7300,(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R (R Z2865 u52 52) u55 55),Z4026⟩,⟨⟨(R Z1306 u73 73),Z5624,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2204,(R (R (R Z7526 u18 18) u34 34) u118 118),Z2204,Z2204⟩,Z3141,Z4274⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4374,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u123 Z1396 123),Z5785,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2249 48),(R Z7688 u34 34),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4690,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6360 u18 18),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2378 112),Z3519⟩,⟨⟨Z762,Z4936,Z762,Z762⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6810 u4 4),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u116 (R u113 Z2552 113) 116),Z3830⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5253,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u48 Z2032 48),(R Z7398 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z2970 u50 50) u57 57),Z4118⟩⟩,⟨⟨⟨Z308,Z4450,Z308,Z308⟩,⟨(R u32 Z1430 32),Z5951,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R Z7753 u34 34),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z600,Z4753,Z600,Z600⟩,⟨(R u96 Z1602 96),Z6424,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2409 48),Z3614⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5069,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1863 116),(R Z6855 u4 4),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2680 116),Z3872⟩,⟨⟨(R u32 Z1209 32),Z5298,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z7441,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u123 Z3028 123),Z4170⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4530,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1485,(R Z6129 u34 34),Z1485,Z1485⟩,Z2329,Z3395⟩,⟨⟨Z648,Z4777,Z648,Z648⟩,⟨(R u96 Z1643 96),Z6589,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2460 48),Z3682⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5138,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1924,(R Z7088 u18 18),Z1924,Z1924⟩,(R u119 Z2823 119),Z3982⟩,⟨⟨(R u96 Z1245 96),Z5476,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2159 u10 10),(R (R Z7496 u18 18) u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u123 (R u116 Z3086 116) 123),Z4222⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4598,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1521 32),Z6308,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2346,Z3452⟩,⟨⟨(R u74 Z703 74),Z4906,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6778 u4 4),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2482 112),Z3739⟩,⟨⟨(R u116 Z1030 116),Z5189,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u119 Z2006 119),(R (R Z7310 u18 18) u34 34),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u119 Z2876 119),Z4052⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z5671,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u123 Z2218 123),(R (R Z7534 u18 18) u118 118),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3152,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),Z4390,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u123 Z1404 123),Z5815,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2259 48),Z7698,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3235 u55 55)⟩,⟨⟨Z548,Z4718,Z548,Z548⟩,⟨(R u32 Z1574 32),(R Z6365 u18 18),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2388 112),Z3525⟩,⟨⟨Z766,Z5053,Z766,Z766⟩,⟨(R (R (R Z1844 u4 4) u34 34) u52 52),(R (R Z6829 u4 4) u34 34),(R (R (R Z1844 u4 4) u34 34) u52 52),(R (R (R Z1844 u4 4) u34 34) u52 52)⟩,(R u51 (R u49 Z2591 49) 51),Z3858⟩,⟨⟨(R u21 Z1160 21),Z5260,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2041 48),(R Z7403 u18 18),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2984,Z4130⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4482,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),(R Z5978 u4 4),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2307,Z7775,Z2307,Z2307⟩,Z3318⟩,⟨⟨Z616,Z4759,Z616,Z616⟩,⟨(R u96 Z1606 96),Z6532,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2429 112),Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5091,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,Z7057,Z1873,Z1873⟩,Z2748,Z3878⟩,⟨⟨(R u32 Z1216 32),Z5306,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,Z7453,Z2083,Z2083⟩,(R u123 Z3041 123),Z4182⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4542,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1502,(R Z6237 u18 18),Z1502,Z1502⟩,Z2334,Z3427⟩,⟨⟨Z658,Z4802,Z658,Z658⟩,⟨(R u96 Z1647 96),(R Z6680 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2469 48),Z3703⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5142,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1971 u118 118),Z7144,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u119 (R Z2834 u115 115) 119),Z3992⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5505,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2171 74),(R Z7513 u18 18),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3108,Z4234⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4614,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1531 32),Z6317,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2350 48),Z3460⟩,⟨⟨Z724,Z4912,Z724,Z724⟩,⟨Z1749,(R (R Z6793 u4 4) u18 18),Z1749,Z1749⟩,(R u112 Z2487 112),Z3759⟩,⟨⟨Z1036,Z5211,Z1036,Z1036⟩,⟨Z2014,(R Z7319 u18 18),Z2014,Z2014⟩,(R u113 Z2928 113),Z4064⟩,⟨⟨(R u74 Z1343 74),Z5706,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2226,(R Z7545 u18 18),Z2226,Z2226⟩,Z3157,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4346,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1360,Z5733,Z1360,Z1360⟩,⟨(R u123 Z2232 123),Z7587,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3182⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4642,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6332 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2361 48),Z3467⟩,⟨⟨Z740,Z4922,Z740,Z740⟩,⟨(R Z1763 u66 66),(R (R Z6799 u4 4) u18 18),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u113 Z2515 113),Z3764⟩,⟨⟨Z1095,Z5218,Z1095,Z1095⟩,⟨(R u119 Z2019 119),(R Z7361 u34 34),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u113 Z2937 113),Z4080⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4410,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u32 Z1414 32),Z5859,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),(R (R Z7736 u34 34) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u123 (R u119 Z3254 119) 123)⟩,⟨⟨(R Z563 u67 67),Z4733,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z6381 u18 18) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2402 48),Z3560⟩,⟨⟨Z774,Z5060,Z774,Z774⟩,⟨(R u116 Z1850 116),(R (R (R Z6843 u4 4) u34 34) u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2673 116),Z3863⟩,⟨⟨Z1191,Z5265,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z7412,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2991,Z4152⟩⟩,⟨⟨⟨Z334,Z4506,Z334,Z334⟩,⟨(R u96 Z1456 96),(R Z6020 u4 4),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2314,Z3337⟩,⟨⟨Z634,Z4764,Z634,Z634⟩,⟨(R u32 Z1630 32),(R Z6560 u34 34),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2434 112),Z3656⟩,⟨⟨(R Z930 u66 66),Z5101,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1901,Z7074,Z1901,Z1901⟩,(R (R Z2756 u50 50) u53 53),Z3884⟩,⟨⟨(R u96 Z1232 96),Z5362,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z7473,Z2110,Z2110⟩,(R u123 (R Z3050 u115 115) 123),Z4198⟩⟩,⟨⟨⟨Z385,Z4562,Z385,Z385⟩,⟨(R Z1514 u85 85),(R Z6274 u118 118),(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2339,Z3437⟩,⟨⟨(R Z667 u73 73),Z4812,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1652 96),(R Z6739 u4 4),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2475 112),Z3713⟩,⟨⟨Z1018,Z5147,Z1018,Z1018⟩,⟨Z1981,(R Z7297 u34 34),Z1981,Z1981⟩,Z2840,Z4010⟩,⟨⟨Z1302,Z5557,Z1302,Z1302⟩,⟨(R u74 Z2182 74),(R (R Z7522 u18 18) u34 34),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R (R Z3130 u53 53) u57 57),Z4250⟩⟩⟩,⟨⟨⟨⟨Z186,Z4362,Z186,Z186⟩,⟨Z1388,Z5745,Z1388,Z1388⟩,⟨(R u48 Z2243 48),Z7605,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3205 u118 118)⟩,⟨⟨Z522,Z4670,Z522,Z522⟩,⟨(R u96 Z1557 96),Z6348,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2375 112),Z3514⟩,⟨⟨Z748,Z4932,Z748,Z748⟩,⟨Z1796,(R Z6807 u4 4),Z1796,Z1796⟩,(R (R u113 Z2521 113) u115 115),Z3827⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5236,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u119 Z2023 119),Z7370,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2959,Z4094⟩⟩,⟨⟨⟨(R u6 (R u2 Z266 2) 6),Z4434,(R u6 (R u2 Z266 2) 6),(R u6 (R u2 Z266 2) 6)⟩,⟨(R u32 Z1424 32),Z5870,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2281 112),(R Z7747 u34 34),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z590 u4 4),Z4740,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1599 96),(R Z6409 u34 34),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2406 48),Z3569⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5066,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1856 116),(R Z6849 u4 4),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 (R Z2677 u115 115) 116),Z3869⟩,⟨⟨Z1201,Z5280,Z1201,Z1201⟩,⟨(R u112 Z2067 112),(R Z7434 u34 34),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2996,Z4162⟩⟩,⟨⟨⟨Z341,Z4518,Z341,Z341⟩,⟨(R u21 Z1481 21),Z6112,(R u21 Z1481 21),(R u21 Z1481 21)⟩,Z2326,Z3385⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4771,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1637 32),Z6573,(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u48 Z2456 48),Z3668⟩,⟨⟨Z936,Z5111,Z936,Z936⟩,⟨Z1920,(R (R Z7085 u18 18) u34 34),Z1920,Z1920⟩,(R u119 Z2817 119),Z3976⟩,⟨⟨(R u96 Z1241 96),Z5455,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2135 u73 73),(R Z7492 u18 18),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R (R Z3077 u52 52) u59 59),Z4212⟩⟩,⟨⟨⟨(R Z401 u70 70),Z4582,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1518 u85 85),Z6290,(R Z1518 u85 85),(R Z1518 u85 85)⟩,Z2343,Z3446⟩,⟨⟨(R u6 Z679 6),Z4875,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1656 96),(R Z6766 u4 4),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2479 112),Z3724⟩,⟨⟨(R u116 Z1024 116),Z5184,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z2001 u55 55),Z7306,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R Z2866 u52 52),Z4030⟩,⟨⟨Z1307,Z5645,Z1307,Z1307⟩,⟨(R Z2212 u59 59),(R (R Z7530 u18 18) u34 34),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3145,Z4278⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4378,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1400,Z5801,Z1400,Z1400⟩,⟨(R u48 Z2253 48),(R (R Z7692 u34 34) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3211⟩,⟨⟨(R Z537 u3 3),Z4702,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1561 96),(R (R Z6361 u18 18) u34 34),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2385 112),Z3521⟩,⟨⟨Z763,Z4996,Z763,Z763⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6811 u4 4),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2556 113),Z3831⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5256,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u48 Z2035 48),(R Z7400 u18 18),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2971 u50 50) u57 57),Z4122⟩⟩,⟨⟨⟨Z309,Z4466,Z309,Z309⟩,⟨(R u32 Z1431 32),(R Z5966 u4 4),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R (R Z7762 u34 34) u118 118),Z2295,Z2295⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z601,Z4754,Z601,Z601⟩,⟨(R u96 Z1603 96),(R Z6432 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2410 48),Z3615⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1864 116),(R Z6868 u4 4),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u119 (R u113 Z2718 113) 119),Z3874⟩,⟨⟨(R u32 Z1210 32),Z5303,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R Z7445 u34 34),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u123 Z3031 123),Z4172⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4534,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1486 21),Z6133,(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2331,Z3397⟩,⟨⟨Z652,Z4779,Z652,Z652⟩,⟨(R u96 Z1644 96),Z6591,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2464 48),Z3683⟩,⟨⟨Z967,Z5139,Z967,Z967⟩,⟨(R u6 Z1934 6),(R (R Z7090 u18 18) u118 118),(R u6 Z1934 6),(R u6 Z1934 6)⟩,(R u119 Z2827 119),Z3984⟩,⟨⟨(R u96 Z1247 96),Z5479,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z7498 u18 18),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R u123 (R u116 Z3087 116) 123),Z4224⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4602,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),(R Z6310 u34 34),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2347,Z3454⟩,⟨⟨(R u74 Z704 74),Z4907,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6779 u4 4) u18 18),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2483 112),Z3741⟩,⟨⟨(R u116 Z1031 116),Z5193,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2007,(R Z7311 u18 18),Z2007,Z2007⟩,(R u123 (R u113 Z2921 113) 123),Z4054⟩,⟨⟨(R u74 Z1336 74),Z5679,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u123 Z2223 123),(R Z7536 u18 18),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3153,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z4394,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u123 Z1405 123),Z5816,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2260 48),Z7702,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z557,Z4720,Z557,Z557⟩,⟨(R u32 Z1575 32),(R Z6368 u18 18),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2389 112),Z3540⟩,⟨⟨Z768,Z5055,Z768,Z768⟩,⟨Z1845,(R Z6830 u4 4),Z1845,Z1845⟩,(R u116 Z2667 116),Z3859⟩,⟨⟨(R Z1173 u55 55),Z5261,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2044 48),(R Z7404 u18 18),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2985,Z4134⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4484,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),(R Z5986 u4 4),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2309,Z7779,Z2309,Z2309⟩,Z3328⟩,⟨⟨Z618,Z4760,Z618,Z618⟩,⟨(R u96 Z1607 96),(R Z6537 u34 34),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2430 112),Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5092,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7058 u34 34),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2749,Z3880⟩,⟨⟨(R u32 Z1218 32),Z5308,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z7454,Z2084,Z2084⟩,(R u123 Z3044 123),Z4186⟩⟩,⟨⟨⟨Z353,Z4546,Z353,Z353⟩,⟨Z1505,Z6252,Z1505,Z1505⟩,Z2335,Z3432⟩,⟨⟨Z659,Z4804,Z659,Z659⟩,⟨(R u96 Z1648 96),(R Z6686 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2471 48),Z3704⟩,⟨⟨Z989,Z5143,Z989,Z989⟩,⟨(R Z1972 u70 70),Z7145,(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R u119 (R Z2835 u115 115) 119),Z3994⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5508,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2172 74),(R Z7514 u18 18),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3109,Z4236⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4618,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z6318,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2351 48),Z3462⟩,⟨⟨Z735,Z4913,Z735,Z735⟩,⟨Z1755,(R (R Z6795 u4 4) u18 18),Z1755,Z1755⟩,(R u113 Z2507 113),Z3760⟩,⟨⟨(R u21 Z1044 21),Z5212,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u119 Z2015 119),(R Z7322 u34 34),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u123 (R u113 Z2930 113) 123),Z4066⟩,⟨⟨(R u74 Z1347 74),Z5707,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u123 Z2227 123),(R (R Z7547 u18 18) u118 118),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3158,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4350,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1362,Z5738,Z1362,Z1362⟩,⟨(R u123 Z2235 123),(R Z7588 u34 34),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3184⟩,⟨⟨Z512,Z4646,Z512,Z512⟩,⟨(R u96 Z1548 96),Z6338,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2362 48),Z3500⟩,⟨⟨Z745,Z4923,Z745,Z745⟩,⟨Z1770,(R (R (R Z6801 u4 4) u18 18) u118 118),Z1770,Z1770⟩,(R u113 Z2517 113),Z3810⟩,⟨⟨(R u21 Z1099 21),Z5224,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u119 Z2020 119),Z7362,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u113 Z2939 113),Z4082⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4418,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u32 Z1418 32),Z5864,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),(R Z7738 u34 34),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u123 (R u119 Z3255 119) 123)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4734,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),(R (R Z6384 u18 18) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2403 48),Z3561⟩,⟨⟨Z775,Z5062,Z775,Z775⟩,⟨(R u116 Z1852 116),(R (R Z6845 u4 4) u34 34),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2674 116),Z3864⟩,⟨⟨(R u119 Z1193 119),Z5266,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2061 112),Z7415,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2993,Z4154⟩⟩,⟨⟨⟨Z335,Z4510,Z335,Z335⟩,⟨(R u96 Z1458 96),(R Z6026 u4 4),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2315,Z3339⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4767,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1631 32),(R Z6568 u34 34),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2435 112),Z3658⟩,⟨⟨(R Z932 u66 66),Z5104,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1906,Z7075,Z1906,Z1906⟩,(R (R Z2759 u50 50) u53 53),Z3885⟩,⟨⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2131 u73 73),Z7487,(R Z2131 u73 73),(R Z2131 u73 73)⟩,(R u123 (R Z3051 u115 115) 123),Z4202⟩⟩,⟨⟨⟨Z386,Z4566,Z386,Z386⟩,⟨Z1515,(R Z6276 u118 118),Z1515,Z1515⟩,Z2340,Z3439⟩,⟨⟨(R Z669 u73 73),Z4848,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1653 96),(R Z6745 u4 4),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2476 112),Z3716⟩,⟨⟨(R u116 Z1019 116),Z5160,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1990,Z7298,Z1990,Z1990⟩,(R (R Z2862 u52 52) u55 55),Z4014⟩,⟨⟨(R Z1304 u73 73),Z5597,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨Z2183,(R (R Z7523 u18 18) u34 34),Z2183,Z2183⟩,(R (R Z3131 u53 53) u57 57),Z4254⟩⟩⟩,⟨⟨⟨⟨Z187,Z4366,Z187,Z187⟩,⟨(R u123 Z1390 123),Z5746,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u48 Z2247 48),Z7611,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3207⟩,⟨⟨Z531,Z4678,Z531,Z531⟩,⟨(R u96 Z1558 96),(R Z6352 u18 18),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2376 112),Z3515⟩,⟨⟨Z749,Z4933,Z749,Z749⟩,⟨(R Z1812 u115 115),(R (R Z6808 u4 4) u34 34),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u116 (R u113 Z2550 113) 116),Z3828⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5242,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z2025,Z7376,Z2025,Z2025⟩,Z2962,Z4098⟩⟩,⟨⟨⟨(R u6 Z267 6),Z4438,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u32 Z1425 32),Z5871,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),(R (R Z7749 u34 34) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4751,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1600 96),Z6413,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2407 48),Z3595⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5067,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1858 116),(R (R Z6851 u4 4) u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 (R Z2678 u115 115) 116),Z3870⟩,⟨⟨(R u32 Z1203 32),Z5287,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),Z7435,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2997,Z4166⟩⟩,⟨⟨⟨Z342,Z4522,Z342,Z342⟩,⟨(R u21 Z1483 21),(R Z6113 u18 18),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2327,Z3386⟩,⟨⟨Z646,Z4773,Z646,Z646⟩,⟨(R u32 Z1639 32),Z6576,(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u48 Z2457 48),Z3670⟩,⟨⟨Z941,Z5127,Z941,Z941⟩,⟨Z1922,(R Z7086 u18 18),Z1922,Z1922⟩,(R u119 Z2821 119),Z3978⟩,⟨⟨(R u96 Z1242 96),Z5459,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z7493 u18 18),Z2136,Z2136⟩,(R Z3078 u52 52),Z4214⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4586,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1519,(R Z6293 u18 18),Z1519,Z1519⟩,Z2344,Z3447⟩,⟨⟨(R u6 Z680 6),Z4900,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1657 96),(R Z6770 u4 4),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2480 112),Z3733⟩,⟨⟨(R u116 Z1025 116),Z5185,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2002 u55 55),(R Z7307 u18 18),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u119 (R u116 Z2872 116) 119),Z4032⟩,⟨⟨Z1314,Z5649,Z1314,Z1314⟩,⟨(R Z2214 u59 59),(R Z7531 u18 18),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3150,Z4282⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4382,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u123 Z1401 123),Z5809,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u48 Z2254 48),(R Z7696 u34 34),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z544,Z4706,Z544,Z544⟩,⟨Z1572,(R (R Z6362 u18 18) u34 34),Z1572,Z1572⟩,(R u112 Z2386 112),Z3522⟩,⟨⟨Z764,Z5001,Z764,Z764⟩,⟨Z1818,(R (R Z6813 u4 4) u118 118),Z1818,Z1818⟩,(R u113 Z2557 113),Z3842⟩,⟨⟨Z1148,Z5258,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R (R Z7401 u18 18) u34 34),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2978,Z4124⟩⟩,⟨⟨⟨Z310,Z4470,Z310,Z310⟩,⟨(R u32 Z1432 32),(R Z5970 u4 4),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2304,Z7769,Z2304,Z2304⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z605 74),Z4757,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1604 96),Z6448,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2411 48),Z3616⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5071,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1866,Z7053,Z1866,Z1866⟩,(R u119 (R u113 Z2719 113) 119),Z3875⟩,⟨⟨(R u32 Z1212 32),Z5304,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),(R Z7446 u34 34),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u123 Z3032 123),Z4176⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4536,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1489,Z6160,Z1489,Z1489⟩,Z2332,Z3424⟩,⟨⟨Z653,Z4782,Z653,Z653⟩,⟨(R u96 Z1645 96),Z6600,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2466 48),Z3684⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5140,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1951,(R Z7094 u18 18),Z1951,Z1951⟩,(R u119 Z2828 119),Z3986⟩,⟨⟨Z1254,Z5480,Z1254,Z1254⟩,⟨(R u74 Z2166 74),(R Z7500 u18 18),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u116 Z3092 116),Z4226⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4606,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1523 32),Z6313,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2348,Z3456⟩,⟨⟨(R u74 Z716 74),Z4910,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6780 u4 4),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2484 112),Z3756⟩,⟨⟨(R u116 Z1034 116),Z5197,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u119 Z2009 119),(R Z7312 u18 18),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u113 Z2924 113),Z4056⟩,⟨⟨(R u74 Z1341 74),Z5692,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2224,(R Z7538 u18 18),Z2224,Z2224⟩,Z3155,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z238 65),Z4398,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u123 Z1406 123),Z5834,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2261 48),Z7704,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u123 (R u119 Z3248 119) 123)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4722,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),(R Z6369 u18 18),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2390 112),Z3553⟩,⟨⟨Z771,Z5057,Z771,Z771⟩,⟨Z1846,(R (R Z6839 u4 4) u34 34),Z1846,Z1846⟩,(R u116 Z2669 116),Z3860⟩,⟨⟨Z1180,Z5262,Z1180,Z1180⟩,⟨(R u48 Z2047 48),(R (R Z7406 u18 18) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2988,Z4146⟩⟩,⟨⟨⟨Z328,Z4490,Z328,Z328⟩,⟨(R u96 Z1450 96),(R (R Z5990 u4 4) u34 34),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2311,Z7781,Z2311,Z2311⟩,Z3331⟩,⟨⟨Z621,Z4761,Z621,Z621⟩,⟨(R u96 Z1608 96),(R Z6540 u34 34),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2431 112),Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5093,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7060,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2750,Z3881⟩,⟨⟨(R u32 Z1219 32),Z5309,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7458,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u123 (R Z3046 u115 115) 123),Z4190⟩⟩,⟨⟨⟨(R u6 Z356 6),Z4550,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨Z1508,(R Z6255 u34 34),Z1508,Z1508⟩,Z2336,Z3433⟩,⟨⟨Z660,Z4806,Z660,Z660⟩,⟨(R u96 Z1649 96),(R Z6688 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2472 112),Z3706⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5144,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R (R Z1974 u70 70) u118 118),Z7151,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,(R u119 (R Z2836 u115 115) 119),Z3998⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5537,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2177 74),(R Z7515 u18 18),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3115,Z4238⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4626,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),Z6320,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2352 48),Z3463⟩,⟨⟨Z736,Z4915,Z736,Z736⟩,⟨(R Z1760 u66 66),(R (R (R Z6796 u4 4) u18 18) u34 34),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u113 Z2508 113),Z3761⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5213,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2016,Z7324,Z2016,Z2016⟩,(R u123 (R u113 Z2933 113) 123),Z4068⟩,⟨⟨(R u74 Z1350 74),Z5712,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u123 Z2229 123),(R Z7551 u18 18),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3163,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,Z4354,Z184,Z184⟩,⟨Z1371,Z5743,Z1371,Z1371⟩,⟨Z2237,(R Z7589 u34 34),Z2237,Z2237⟩,Z3190⟩,⟨⟨Z518,Z4662,Z518,Z518⟩,⟨(R u96 Z1549 96),Z6340,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2363 48),Z3510⟩,⟨⟨Z746,Z4926,Z746,Z746⟩,⟨(R u51 Z1782 51),(R (R Z6803 u4 4) u18 18),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z5230,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z2021,Z7363,Z2021,Z2021⟩,Z2946,Z4086⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4426,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u32 Z1419 32),Z5865,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),(R Z7740 u34 34),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3264⟩,⟨⟨Z565,Z4736,Z565,Z565⟩,⟨(R u32 Z1581 32),(R Z6398 u18 18),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2404 48),Z3564⟩,⟨⟨Z777,Z5063,Z777,Z777⟩,⟨Z1853,(R (R Z6847 u4 4) u34 34),Z1853,Z1853⟩,(R u116 (R Z2675 u115 115) 116),Z3866⟩,⟨⟨(R u119 Z1194 119),Z5267,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2064 112),Z7416,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2994,Z4158⟩⟩,⟨⟨⟨Z336,Z4512,Z336,Z336⟩,⟨Z1463,(R Z6028 u4 4),Z1463,Z1463⟩,Z2318,Z3341⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4769,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1634 32),Z6569,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2436 112),Z3665⟩,⟨⟨(R Z933 u66 66),Z5105,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1912,Z7081,Z1912,Z1912⟩,(R u119 Z2815 119),Z3886⟩,⟨⟨(R u96 Z1236 96),Z5414,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2133 u73 73),(R Z7490 u18 18),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3052,Z4206⟩⟩,⟨⟨⟨Z389,Z4574,Z389,Z389⟩,⟨(R Z1516 u85 85),Z6282,(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2341,Z3443⟩,⟨⟨(R Z670 u73 73),Z4850,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1654 96),(R Z6764 u4 4),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2477 112),Z3719⟩,⟨⟨Z1021,Z5164,Z1021,Z1021⟩,⟨Z1992,Z7299,Z1992,Z1992⟩,(R Z2864 u55 55),Z4018⟩,⟨⟨(R Z1305 u73 73),Z5603,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨Z2189,(R (R Z7524 u18 18) u34 34),Z2189,Z2189⟩,Z3133,Z4270⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4370,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u123 Z1395 123),Z5749,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2248 48),Z7617,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3208 u118 118)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4686,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6357 u18 18),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2377 112),Z3517⟩,⟨⟨Z761,Z4935,Z761,Z761⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6809 u4 4),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u116 (R u113 Z2551 113) 116),Z3829⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5247,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z2030,Z7382,Z2030,Z2030⟩,Z2965,Z4102⟩⟩,⟨⟨⟨Z300,Z4446,Z300,Z300⟩,⟨(R u32 Z1426 32),Z5883,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R Z7751 u34 34),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z593 74),Z4752,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1601 96),Z6420,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2408 48),Z3613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5068,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1860 116),(R Z6853 u4 4),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 (R Z2679 u115 115) 116),Z3871⟩,⟨⟨(R u32 Z1206 32),Z5290,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),Z7437,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2998,Z4168⟩⟩,⟨⟨⟨Z346,Z4526,Z346,Z346⟩,⟨(R u21 Z1484 21),Z6128,(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2328,Z3394⟩,⟨⟨Z647,Z4775,Z647,Z647⟩,⟨(R u32 Z1642 32),(R Z6584 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2458 48),Z3680⟩,⟨⟨(R u51 Z954 51),Z5133,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1923,(R Z7087 u18 18),Z1923,Z1923⟩,(R u119 Z2822 119),Z3980⟩,⟨⟨(R u96 Z1244 96),Z5462,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z7494 u18 18),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R u123 (R u116 Z3080 116) 123),Z4218⟩⟩,⟨⟨⟨Z404,Z4590,Z404,Z404⟩,⟨(R u32 Z1520 32),Z6300,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2345,Z3451⟩,⟨⟨(R Z694 u10 10),Z4904,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),(R Z6771 u4 4),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2481 112),Z3735⟩,⟨⟨(R u116 Z1028 116),Z5186,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2004,(R Z7309 u18 18),Z2004,Z2004⟩,(R u119 (R u116 Z2873 116) 119),Z4050⟩,⟨⟨(R Z1330 u10 10),Z5658,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2217,(R Z7532 u18 18),Z2217,Z2217⟩,Z3151,Z4290⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z4386,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u123 Z1402 123),Z5813,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u48 Z2255 48),Z7697,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3234 u59 59)⟩,⟨⟨Z545,Z4714,Z545,Z545⟩,⟨(R u32 Z1573 32),(R (R Z6364 u18 18) u34 34),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2387 112),Z3524⟩,⟨⟨Z765,Z5007,Z765,Z765⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z6817 u4 4),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,(R u113 Z2558 113),Z3854⟩,⟨⟨(R u21 Z1159 21),Z5259,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2039 48),(R Z7402 u18 18),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2979,Z4126⟩⟩,⟨⟨⟨Z320,Z4478,Z320,Z320⟩,⟨(R u96 Z1440 96),(R (R Z5974 u4 4) u18 18),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,Z7773,Z2305,Z2305⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 Z606 74),Z4758,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1605 96),Z6500,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2428 112),Z3617⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5072,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,Z7055,Z1871,Z1871⟩,(R u113 Z2724 113),Z3876⟩,⟨⟨(R u32 Z1215 32),Z5305,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2079,(R Z7452 u34 34),Z2079,Z2079⟩,(R u123 Z3035 123),Z4178⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4538,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1499,Z6166,Z1499,Z1499⟩,Z2333,Z3425⟩,⟨⟨Z654,Z4800,Z654,Z654⟩,⟨(R u96 Z1646 96),Z6644,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2467 48),Z3701⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5141,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1955,(R Z7130 u34 34),Z1955,Z1955⟩,(R u119 Z2833 119),Z3990⟩,⟨⟨Z1255,Z5501,Z1255,Z1255⟩,⟨Z2170,(R (R Z7512 u18 18) u34 34),Z2170,Z2170⟩,Z3105,Z4230⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4610,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1530 32),Z6316,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2349 48),Z3458⟩,⟨⟨(R Z721 u70 70),Z4911,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6783 u4 4) u34 34),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2485 112),Z3758⟩,⟨⟨(R u116 Z1035 116),Z5203,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u119 Z2013 119),(R (R Z7315 u18 18) u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u113 Z2927 113),Z4062⟩,⟨⟨Z1342,Z5704,Z1342,Z1342⟩,⟨(R u123 Z2225 123),(R Z7539 u18 18),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3156,Z4322⟩⟩⟩,⟨⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4402,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1407,Z5845,Z1407,Z1407⟩,⟨(R u112 Z2269 112),(R Z7733 u34 34),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4726,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),(R Z6372 u18 18),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2399,Z3557⟩,⟨⟨Z772,Z5058,Z772,Z772⟩,⟨(R u116 Z1847 116),(R (R Z6840 u4 4) u34 34),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2671 116),Z3861⟩,⟨⟨(R u119 Z1181 119),Z5263,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2048 48),(R Z7408 u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2989,Z4148⟩⟩,⟨⟨⟨Z329,Z4494,Z329,Z329⟩,⟨(R u96 Z1451 96),(R (R Z6012 u4 4) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2312,Z3333⟩,⟨⟨Z622,Z4762,Z622,Z622⟩,⟨(R u32 Z1628 32),(R Z6544 u34 34),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2432 112),Z3644⟩,⟨⟨Z920,Z5097,Z920,Z920⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7067,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2754,Z3882⟩,⟨⟨(R u32 Z1221 32),Z5310,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7460,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u123 (R Z3047 u115 115) 123),Z4194⟩⟩,⟨⟨⟨(R u6 Z357 6),Z4554,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1511,Z6261,Z1511,Z1511⟩,Z2337,Z3434⟩,⟨⟨(R Z665 u73 73),Z4808,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1650 96),(R Z6732 u4 4),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2473 112),Z3708⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5145,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R (R Z1976 u70 70) u118 118),Z7157,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,(R u119 (R Z2838 u115 115) 119),Z4002⟩,⟨⟨Z1281,Z5540,Z1281,Z1281⟩,⟨(R u74 Z2178 74),(R (R Z7517 u18 18) u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3121,Z4242⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z4630,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1535 32),(R Z6329 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2359 48),Z3464⟩,⟨⟨Z737,Z4916,Z737,Z737⟩,⟨(R Z1761 u66 66),(R (R Z6797 u4 4) u18 18),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u113 Z2509 113),Z3762⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5214,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u119 Z2017 119),(R (R Z7357 u34 34) u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u123 (R u113 Z2934 113) 123),Z4074⟩,⟨⟨(R u74 Z1353 74),Z5720,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2230,(R Z7565 u18 18),Z2230,Z2230⟩,Z3176,Z4338⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21832 ok21832)
