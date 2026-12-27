import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37093 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3522857) (lf 9224254820455253835790) (lf 548875)) (node (lf 3959808045) (lf 7600761199080276983824) (lf 9224317901636362715206) (lf 3959808045)) (node (lf 15772278989) (lf 7822320306140008218676) (lf 15772278989) (lf 15772278989)) (node (lf 16443580645) (lf 1107994370789785670) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582794) (lf 3473751) (lf 945864778902454292) (lf 7527046286980976582794)) (node (lf 16443187381) (lf 7822320290746845429784) (lf 16443187381) (lf 16443187381)) (node (lf 16174948497) (lf 9372026966613175435342) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 9002650693891923230728) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118208171548823) (lf 3506559) (lf 945847186716147738) (lf 118208171548823)) (node (lf 8389107771) (lf 9150566931048665137180) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748119) (lf 141296640294924) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302006923448) (lf 639588114242846732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614550798358) (lf 927836086473351212) (lf 115459861659686) (lf 86441664369572614550798358)) (node (lf 1459212463588810818) (lf 8043618178033072422952) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6241755165) (lf 108862456250394) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 9224317869750525509644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 3309875) (lf 9224416950041839468558) (lf 40134926082057)) (node (lf 103365905588364) (lf 7895990169053459496976) (lf 9003056058540317540434) (lf 103365905588364)) (node (lf 51132458639373) (lf 9371900852629469298742) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129453998121) (lf 141302814310504) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198713999) (lf 3309923) (lf 135247849947156) (lf 113811198713999)) (node (lf 101717107859607) (lf 7822131141761518780444) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089988771796639890) (lf 9372063014101892137072) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040563618513108) (lf 9224047651573859532808) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84628054252200188107210760) (lf 1116971880478695440) (lf 945863679390810138) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 7895990176750040891422) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061472918) (lf 945844441963970574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501002938) (lf 945832893064839180) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270353) (lf 1135002771931029550) (lf 1126007667169984562) (lf 270353)) (node (lf 12027664488512367419458) (lf 7527055302971760164908) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6376087583) (lf 141298384650278) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 9529622542) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812294652502148) (lf 3227973) (lf 10066509844) (lf 900812294652502148)) (node (lf 1450033) (lf 6715317487938654404632) (lf 135256305746036) (lf 1450033)) (node (lf 1504253957957607494) (lf 9298077849736501100602) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 9150666052579047833768) (lf 17248993398) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 1125982378402201622) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 6862972507520915324956) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 882794046778015752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672183) (lf 1044909887320375304) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738740763) (lf 819740898585133084) (lf 14093533210) (lf 50031738740763)) (node (lf 12819226783) (lf 8043618172535514284062) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 17247387668) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606975708) (lf 1044912086343434252) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368103) (lf 1116994970222878778) (lf 134148204101682) (lf 1368103)) (node (lf 48933166964805) (lf 7600878309163263246382) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 10805411890) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 945833992576516110) (lf 3178773) (lf 3178773)))) (node (node (node (lf 42334217805837) (lf 3457357) (lf 11140382740) (lf 42334217805837)) (node (lf 11879653521) (lf 6862963498122637312024) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 9298276008120105762874) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695761) (lf 7305541231908302716936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243022086335823893) (lf 3187075) (lf 108861718052886) (lf 1243022086335823893)) (node (lf 34638576115739) (lf 7822257242551085383708) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106488855) (lf 1157503178955145228) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393833) (lf 9224263824355973709832) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120957017759884) (lf 963857187447791646) (lf 1126034055449444378) (lf 120957017759884)) (node (lf 1548449) (lf 9371927861033094037534) (lf 1548449) (lf 1548449)) (node (lf 138003542139091) (lf 141303753916436) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118423230) (lf 7748515293456293724172) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 57727649128457) (lf 1117012562409111619) (lf 9076743947946906239044) (lf 57727649128457)) (node (lf 114912455614601) (lf 9298086850338686091310) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 107762944933956) (lf 1810593) (lf 1810593)) (node (lf 3293467) (lf 882783596854001678) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 108861181181966) (lf 1204363)) (node (lf 7181131787) (lf 6862900443329807499280) (lf 13288439878) (lf 7181131787)) (node (lf 15772262539) (lf 9372080995515052818484) (lf 15772262539) (lf 15772262539)) (node (lf 2007269) (lf 1044950573076250706) (lf 2007269) (lf 2007269))) (node (node (lf 17043571204107) (lf 3318163) (lf 1098987168514752532) (lf 17043571204107)) (node (lf 31339772796951) (lf 9371864807339775852568) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522266157712302146) (lf 9298276022413756923988) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1675407239156768852) (lf 747672307484491784) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118209782145171) (lf 711647910458277904) (lf 1107976775717404698) (lf 118209782145171)) (node (lf 8389107757) (lf 9372080982320913285148) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 1157559254048997388) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 7305550241306580729868) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218043535) (lf 1144008871808360492) (lf 11140956198) (lf 122606218043535)) (node (lf 112713432342661) (lf 9371783751342576058408) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353243) (lf 141302814277658) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 1125976880844734476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989886728962057) (lf 3359031) (lf 1125977980356362254) (lf 1188989886728962057)) (node (lf 4228243495) (lf 7822257235954015617040) (lf 135254024044626) (lf 4228243495)) (node (lf 12249124504285802504204) (lf 9150666024534118629430) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132506789404841) (lf 1108013062487457896) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927828394321764490) (lf 3309929) (lf 16778215444) (lf 927828394321764490)) (node (lf 135802505322647) (lf 9150296715071022415900) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327403610195) (lf 141302814277665) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298262528114529304756) (lf 891787497707880456) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 828750302635278472) (lf 783709902542848024) (lf 1098986069003108378) (lf 828750302635278472)) (node (lf 4228309023) (lf 7822230222052832739358) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 10805690382) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 1107962482066096140) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 837769590745808950) (lf 13288128562) (lf 1319057)) (node (lf 1468220762757849154) (lf 9297996777246626889772) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 6375989279) (lf 141298385125414) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 675618011176157198) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1812045835) (lf 3162439) (lf 108856348983316) (lf 1812045835)) (node (lf 3288702993) (lf 7895909108658213191704) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 9298086856935755857978) (lf 14027448519) (lf 14027448519)) (node (lf 893035) (lf 1157560360539963508) (lf 893035) (lf 893035))) (node (node (lf 114908697043081) (lf 3211639) (lf 1044917583901769750) (lf 114908697043081)) (node (lf 12416639145) (lf 6715425576528734748700) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 945844441561317384) (lf 134705007206611) (lf 134705007206611)) (node (lf 135805995245751) (lf 1125974681821003784) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10404369013426366930954) (lf 963856087936163868) (lf 15570108442) (lf 10404369013426366930954)) (node (lf 516153) (lf 9371783745845017919518) (lf 516153) (lf 516153)) (node (lf 14564270233) (lf 141300532297748) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609204125884) (lf 1125976880844062732) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 161631833489447) (lf 1080973869248479299) (lf 16778215474) (lf 161631833489447)) (node (lf 57729259986953) (lf 7822257252446690033710) (lf 57729259986953) (lf 57729259986953)) (node (lf 729169) (lf 134151224066098) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 1098956382188814350) (lf 3326229) (lf 3326229)))) (node (node (node (lf 95117487743115) (lf 3490127) (lf 115454224252948) (lf 95117487743115)) (node (lf 1378133375436881971) (lf 7379508360984463310872) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965257) (lf 9298113886230101524552) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 76974940848136) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237015) (lf 3309947) (lf 115458787917846) (lf 1237015)) (node (lf 67623924949019) (lf 9150422815860589019164) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003847) (lf 1157507577001721868) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943320) (lf 9224317867551502254088) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1302559) (lf 1134993975838007326) (lf 945847186716246054) (lf 1302559)) (node (lf 2105529) (lf 7895990182247599030312) (lf 2105529) (lf 2105529)) (node (lf 16846151899) (lf 1157516373765963798) (lf 16846151899) (lf 16846151899)) (node (lf 1056893) (lf 9224254819355742208012) (lf 1056893) (lf 1056893))) (node (node (lf 12416524455) (lf 1144046255204073539) (lf 9224416979728653418564) (lf 12416524455)) (node (lf 128107132035269) (lf 9150548926545760272430) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105553) (lf 1098986072023400516) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 78072573739022) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221568645) (lf 3506477) (lf 945833994321805326) (lf 13221568645)) (node (lf 1342130966965354506) (lf 8043492064049366286352) (lf 134153707094086) (lf 1342130966965354506)) (node (lf 128657491869900) (lf 8855274924974350483510) (lf 128657491869900) (lf 128657491869900)) (node (lf 15638257831) (lf 141301337915474) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 3473761) (lf 115455969345556) (lf 43433863553039)) (node (lf 34638307680279) (lf 9372080980121890029592) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410819158163) (lf 9298276023513268551766) (lf 120410819158163) (lf 120410819158163)) (node (lf 134706483601589) (lf 945830694041583624) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963870386017198226) (lf 837748700024881168) (lf 115454224252954) (lf 963870386017198226)) (node (lf 16980091067) (lf 6862963501421172195358) (lf 16980091067) (lf 16980091067)) (node (lf 118211661586583) (lf 141296773791758) (lf 118211661586583) (lf 118211661586583)) (node (lf 13946306041455445884986) (lf 9076437672385918910476) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 999887088878010510) (lf 900815587818102830) (lf 135251071254566) (lf 999887088878010510)) (node (lf 125907840311429) (lf 7896161319033439420456) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832803997) (lf 134151224066074) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 78067070566414) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261111941) (lf 3408193) (lf 9224470993237368012814) (lf 110512261111941)) (node (lf 97318524477583) (lf 7822320286348798918672) (lf 1099005860212736104) (lf 97318524477583)) (node (lf 14832738501) (lf 9372080996614564446262) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803273) (lf 2105452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3342701) (lf 82466727739414) (lf 1187857)) (node (lf 1107989974287310998) (lf 6862945485923151052828) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158293) (lf 725156514947497992) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 1098953083653931016) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972878685320454280) (lf 981868287690825752) (lf 1044943972181000218) (lf 972878685320454280)) (node (lf 8523341855) (lf 8043600158137004769310) (lf 8523341855) (lf 8523341855)) (node (lf 5973385241) (lf 1107974028549603342) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 7231799293808627335180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12148088965) (lf 1144014369366499382) (lf 115455969345586) (lf 12148088965)) (node (lf 127008023109831) (lf 9371864818334892130348) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114587355) (lf 1157560355305472038) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 8559964868217642598414) (lf 3244303) (lf 3244303)))) (node (node (node (lf 221195) (lf 3342663) (lf 213012) (lf 221195)) (node (lf 7583703057) (lf 7379409281792660979736) (lf 7583703057) (lf 7583703057)) (node (lf 13893165199) (lf 9371909862027747311674) (lf 13893165199) (lf 13893165199)) (node (lf 68726792478797) (lf 1126035155430883446) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7674638256168252850312) (lf 3342711) (lf 7305793441184017317910) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 8043591149838238384156) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 141296371859464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805189939383) (lf 107761266884616) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 33537051025429) (lf 1134992876326379548) (lf 884762) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 8043699237328807100446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 51133398278171) (lf 141302814277652) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093889002893577470014) (lf 882782497342373900) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 127005875314855) (lf 1117004865827602499) (lf 108864805060676) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 9297996778346138517550) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827037) (lf 141304022384690) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 7231871352502177021966) (lf 3326231) (lf 3326231)))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 134148203626516) (lf 95118293082253)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 9372062992111659581512) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011328954544) (lf 639585915219591176) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447049751) (lf 3441021) (lf 127553416003606) (lf 47832447049751)) (node (lf 137451705696443) (lf 8043681221830785957916) (lf 137451705696443) (lf 137451705696443)) (node (lf 65427317907479) (lf 88520081686540) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955257345633878072) (lf 9224416946743304585224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696870927) (lf 837761894164414504) (lf 7748515307749944885286) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 6863008542915004121128) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 10805755926) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 108861046964236) (lf 2105597) (lf 2105597))) (node (node (lf 128105521160359) (lf 7379382255796850196496) (lf 134153572876356) (lf 128105521160359)) (node (lf 128106595131529) (lf 9372062977818008420398) (lf 128106595131529) (lf 128106595131529)) (node (lf 23757406274) (lf 945864784204152902) (lf 23757406274) (lf 23757406274)) (node (lf 3211559) (lf 1125977980355887118) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1122313) (lf 3162419) (lf 1044913186124136462) (lf 1122313)) (node (lf 7315234829) (lf 9371720687753653223440) (lf 9224471024023693590598) (lf 7315234829)) (node (lf 128657491869834) (lf 9150485880549023481910) (lf 128657491869834) (lf 128657491869834)) (node (lf 1108013067185733798) (lf 17248698450) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 9961593097067841052682) (lf 3162467) (lf 15570108436) (lf 9961593097067841052682)) (node (lf 65424633258007) (lf 6862900449926877265948) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605092909203) (lf 9298276025712291807322) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641074869) (lf 1125974681820758024) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 13745439023113) (lf 954842291477438480) (lf 134148203626522) (lf 13745439023113)) (node (lf 12684992669) (lf 9371720695450234617886) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 141296773840910) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067163867) (lf 747674506507747340) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1318945) (lf 963865983540813870) (lf 1044942872669356082) (lf 1318945)) (node (lf 1026937276696404100) (lf 9298239969427482083368) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1826911) (lf 141303753916442) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 891790796242714638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261243017) (lf 3522881) (lf 82466727706644) (lf 110512261243017)) (node (lf 96768768655502) (lf 9372026932528314974224) (lf 16375513196) (lf 96768768655502)) (node (lf 121509793800333) (lf 9298059835337991585850) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063176) (lf 137449758998636) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175854089) (lf 3441009) (lf 82470620053526) (lf 26939175854089)) (node (lf 3825655833) (lf 6862963500321660567580) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045589) (lf 141296371138568) (lf 64327672045589) (lf 64327672045589)) (node (lf 1684412239320891446) (lf 747672312182259720) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50029725442059) (lf 1143997876692082712) (lf 1107994367903711258) (lf 50029725442059)) (node (lf 17114325179) (lf 7379535385880762466334) (lf 17114325179) (lf 17114325179)) (node (lf 14564384981) (lf 17247191060) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 76969169600524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125356406571176) (lf 954865381221621818) (lf 127550597431346) (lf 125356406571176)) (node (lf 126458200129735) (lf 9371927868729675431980) (lf 126458200129735) (lf 126458200129735)) (node (lf 14967038111) (lf 108862456250418) (lf 14967038111) (lf 14967038111)) (node (lf 3440913) (lf 747675606019424270) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1155085) (lf 3457353) (lf 891803990382395412) (lf 1155085)) (node (lf 16174686383) (lf 8855148807692109463576) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9371927876426256826426) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 630578716367486984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 3449251) (lf 9076680872263355498518) (lf 29139004497941)) (node (lf 16711622809) (lf 7379517370382741323804) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 1157559253780561928) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150697582724241866934) (lf 891787500258377736) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537050976269) (lf 837756396606275614) (lf 16375513114) (lf 33537050976269)) (node (lf 1564833) (lf 8855401012569777553438) (lf 1564833) (lf 1564833)) (node (lf 67626072694811) (lf 2105364) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 9395650572) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 126456052383911) (lf 1080977167783411779) (lf 8560235113882099269700) (lf 126456052383911)) (node (lf 119310502125765) (lf 8855337970971087274030) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 1157533969039278148) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 91268994875406) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552966797) (lf 3424597) (lf 945863679390810132) (lf 112711552966797)) (node (lf 64325524299827) (lf 9371765728147973521432) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 9372062994310682837068) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 7748272096877392019464) (lf 16846348531) (lf 16846348531))) (node (node (lf 87421443301523) (lf 3359103) (lf 137449020801046) (lf 87421443301523)) (node (lf 1548349) (lf 8043735265026314502172) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 1157540562351046668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 135249057988616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882882575) (lf 1116985074618228776) (lf 108862791794726) (lf 52228882882575)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 91270269943834) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 945832894810177548) (lf 3187075) (lf 3187075))) (node (node (lf 12416524425) (lf 6420169578360718196752) (lf 8560235114981610897478) (lf 12416524425)) (node (lf 8560262138234951729288) (lf 9371765743541136310324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925351) (lf 141300532609094) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 882783599538503694) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 17314627594) (lf 3162411) (lf 7748524301755060109326) (lf 17314627594)) (node (lf 3959808011) (lf 8043483056850111528976) (lf 1044943972449714246) (lf 3959808011)) (node (lf 13893214347) (lf 7822338320538517733428) (lf 13893214347) (lf 13893214347)) (node (lf 15638241477) (lf 1126008769299300422) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 1044943972181000212) (lf 7527046286980775231620)) (node (lf 16443220149) (lf 7896107267041817853976) (lf 16443220149) (lf 16443220149)) (node (lf 1728595) (lf 9372081009808703979598) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 9076437670186895654920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782161559) (lf 3539327) (lf 91266713174042) (lf 118209782161559)) (node (lf 4094074909) (lf 9298140883638609985564) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415303) (lf 10805673996) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 639588114645499916) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550798350) (lf 981879282807103532) (lf 9002956955159259398182) (lf 86441664369572614550798350)) (node (lf 1459212463857246274) (lf 8855274917277769089064) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8389369885) (lf 115459526115354) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 127552744914956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188972293469110281) (lf 3326259) (lf 9530343438) (lf 1188972293469110281)) (node (lf 1433647) (lf 7822230214356251344912) (lf 14093746258) (lf 1433647)) (node (lf 59928551661581) (lf 8855401025763917086774) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 15570575464) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911371) (lf 3342691) (lf 137447141638164) (lf 96217938911371)) (node (lf 135802102669479) (lf 7895918118056491204636) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089990970819895442) (lf 9372081028500401651824) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040563618513076) (lf 747672307484540936) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84628054252200188107194376) (lf 1134986279256612880) (lf 1044942872669356058) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 6715425577628246376478) (lf 4228341791) (lf 4228341791)) (node (lf 1777753) (lf 1044923633766301710) (lf 1777753) (lf 1777753)) (node (lf 9372081034554964132026) (lf 1044912086343385100) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319071) (lf 1144009971319988270) (lf 945864778902454322) (lf 1319071)) (node (lf 12027664488512367419458) (lf 9371765739143089799212) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6376054863) (lf 882796797234806822) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 1098956382188765198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652559497) (lf 3260741) (lf 91262015455252) (lf 900812294652559497)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 137455463252086) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 9371864826031473524794) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9150666052578913616040) (lf 16778535034) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 82209907429036952849055752) (lf 3178869) (lf 747680004871340054) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 7379481341585722294300) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 1157532865501102088) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775440087) (lf 74774038855688) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 50031738707979) (lf 837755297094647836) (lf 1098993765584617498) (lf 50031738707979)) (node (lf 17114325167) (lf 8855274911780210950174) (lf 17114325167) (lf 17114325167)) (node (lf 16711885013) (lf 107762944606228) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606975676) (lf 9395453964) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 30239724216359) (lf 1135009369000796218) (lf 135247849947186) (lf 30239724216359)) (node (lf 57729259987013) (lf 7896026214343152943150) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 17247862834) (lf 778321) (lf 778321)) (node (lf 3195157) (lf 1044913185855062030) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9887652997286160605194) (lf 3490125) (lf 1098969576328445972) (lf 9887652997286160605194)) (node (lf 16174686377) (lf 7379481339386699038744) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 9372062984415078187066) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695729) (lf 7748263089678137262088) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678521868309) (lf 3219847) (lf 9002902903167637831702) (lf 1243039678521868309)) (node (lf 4228341787) (lf 7896044218846057807900) (lf 4228341787) (lf 4228341787)) (node (lf 52232641470535) (lf 88520081440780) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440295513) (lf 8560235080896750436360) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120958896832669) (lf 981871586225709086) (lf 1126035154961088538) (lf 120958896832669)) (node (lf 2105533) (lf 9372026940224896368670) (lf 2105533) (lf 2105533)) (node (lf 16846135515) (lf 137449758998548) (lf 16846135515) (lf 16846135515)) (node (lf 1153061708849987774) (lf 882782500026875916) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10920724719606218145800) (lf 1135026961187029059) (lf 9224317900536851087428) (lf 10920724719606218145800)) (node (lf 128107668906183) (lf 9371873826633658515502) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 141300398391364) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 891790796242960398) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9799024772) (lf 3309867) (lf 9002902898769591320590) (lf 9799024772)) (node (lf 1342104577880981514) (lf 7379409277394614468624) (lf 1098987168515063878) (lf 1342104577880981514)) (node (lf 15772377295) (lf 7379535399074901999670) (lf 15772377295) (lf 15772377295)) (node (lf 1876165) (lf 1044950570928767058) (lf 1876165) (lf 1876165))) (node (node (lf 25839664226315) (lf 3375457) (lf 1107994367903711252) (lf 25839664226315)) (node (lf 65424767508531) (lf 7896161310237346398232) (lf 65424767508531) (lf 65424767508531)) (node (lf 1522266157846519874) (lf 9372081013107238862932) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1675405039931916340) (lf 74770146295816) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782210711) (lf 756683906732064784) (lf 1125991174495322138) (lf 118209782210711)) (node (lf 8389107741) (lf 6862945487022662680606) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 1107974028415385612) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 7748272099076415275020) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122608365592727) (lf 810743594935025710) (lf 1107976775717978150) (lf 122608365592727)) (node (lf 117111478853765) (lf 7822320299542938452008) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853149) (lf 10805411866) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 134149814779916) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110510650499205) (lf 3522871) (lf 135249460641806) (lf 110510650499205)) (node (lf 3154436111) (lf 8043618164838932889616) (lf 137453047332946) (lf 3154436111)) (node (lf 100344827939109294114897932) (lf 9372026953419035902006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 1157560359734657128) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837190414786698) (lf 3342697) (lf 1108019656671526932) (lf 927837190414786698)) (node (lf 135801968320663) (lf 9297870667660967264284) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327672045651) (lf 17247862817) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040562678857908) (lf 945830694041632776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972865490711134344) (lf 819738699561877528) (lf 1107993268392067098) (lf 972865490711134344)) (node (lf 8523341879) (lf 7896017198347805163550) (lf 8523341879) (lf 8523341879)) (node (lf 5973401625) (lf 17248141326) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 1125976880844013580) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12148121769) (lf 918834384642531382) (lf 1098987168514752562) (lf 12148121769)) (node (lf 118211393167559) (lf 9371783753541599313964) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 11141390374) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 6124994650483552600078) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106507) (lf 3211591) (lf 115454224056340) (lf 106507)) (node (lf 7583703085) (lf 8043483061248158040088) (lf 7583703085) (lf 7583703085)) (node (lf 14027448463) (lf 9371873833230728282170) (lf 14027448463) (lf 14027448463)) (node (lf 1007723) (lf 1126034058066739316) (lf 1007723) (lf 1007723))) (node (node (lf 6493974569610265067656) (lf 3228023) (lf 82470620250134) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 6862999529118679597084) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 945830697196208136) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323415) (lf 7305793433487435923464) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10404369013426501148682) (lf 981870486714081308) (lf 1099005860212703258) (lf 10404369013426501148682)) (node (lf 516145) (lf 7600959365160463040542) (lf 516145) (lf 516145)) (node (lf 16711884953) (lf 115459526115348) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 747674507313201164) (lf 2089087) (lf 2089087))) (node (node (lf 161631833538599) (lf 1117002666804314179) (lf 7748524331441874059332) (lf 161631833538599)) (node (lf 57730333745221) (lf 7896044228741662457902) (lf 57730333745221) (lf 57730333745221)) (node (lf 1056857) (lf 135250735710258) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 1107963581577773070) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112709673787531) (lf 3162451) (lf 127550328553492) (lf 112709673787531)) (node (lf 168228903354419) (lf 7822230218754297856024) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 8855401035659521736776) (lf 5436416017) (lf 5436416017)) (node (lf 140753663492304) (lf 9002641686692668473352) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 30238650343447) (lf 3375485) (lf 9002956946363166375958) (lf 30238650343447)) (node (lf 8254873627) (lf 9297996768450533867548) (lf 8254873627) (lf 8254873627)) (node (lf 47834326425623) (lf 88520081489932) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 1044909887589253128) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 17044242358287) (lf 774711499381112872) (lf 91266713272358) (lf 17044242358287)) (node (lf 1450145) (lf 8855220874082240544808) (lf 1450145) (lf 1450145)) (node (lf 16846119123) (lf 141297310908438) (lf 16846119123) (lf 16846119123)) (node (lf 1056889) (lf 7748524300655548481548) (lf 1056889) (lf 1056889))) (node (node (lf 11342766217) (lf 1135043453861691459) (lf 13154222148) (lf 11342766217)) (node (lf 114912455598217) (lf 9371909855430677545006) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 1157559257807093828) (lf 1712289) (lf 1712289)) (node (lf 3408159) (lf 9529868302) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1155205) (lf 3359023) (lf 115458251046926) (lf 1155205)) (node (lf 1342130966965370890) (lf 6420241635954756255760) (lf 135253218738246) (lf 1342130966965370890)) (node (lf 119860593524874) (lf 9150422830154240180278) (lf 119860593524874) (lf 119860593524874)) (node (lf 16577781959) (lf 14093533217) (lf 16577781959) (lf 16577781959))) (node (node (lf 43432789794827) (lf 3490145) (lf 14093533204) (lf 43432789794827)) (node (lf 65425170161715) (lf 6346391615862070296604) (lf 65425170161715) (lf 65425170161715)) (node (lf 133604958691475) (lf 9372081014206750490710) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 1044909887320129544) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419859607) (lf 900799095143686160) (lf 127550328553498) (lf 963870386419859607)) (node (lf 12685058221) (lf 7527046288075924013086) (lf 12685058221) (lf 12685058221)) (node (lf 135804116164759) (lf 78067540377614) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946297033705294348346) (lf 9224011624975863758860) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 999903581619609750) (lf 918829986596020270) (lf 137450094542886) (lf 999903581619609750)) (node (lf 1026937276964864197) (lf 9298113868637915480104) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16980353229) (lf 141303619682330) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 747675606019375118) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001391241) (lf 3440961) (lf 9224480000436622770190) (lf 92919001391241)) (node (lf 105015105872015) (lf 7600977371862391160848) (lf 134155988795496) (lf 105015105872015)) (node (lf 13758931085) (lf 8043681238323460374586) (lf 13758931085) (lf 13758931085)) (node (lf 136905372803241) (lf 141303619682412) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9346855575561) (lf 3285391) (lf 882787994900316182) (lf 9346855575561)) (node (lf 1107986675685179542) (lf 7379454319987958022172) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48933972254741) (lf 1157502079175065608) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440148023) (lf 1107960283042889736) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 1080947480969371672) (lf 108858899480602) (lf 32437673631771)) (node (lf 12819325111) (lf 8855256897381701435422) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 1125988427059118094) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 7305586270103599759372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12148121733) (lf 900822184887869498) (lf 14093533234) (lf 12148121733)) (node (lf 1035945575865450695) (lf 8855401020266358947884) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14967070879) (lf 1125991177113255974) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 82472901722126) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597722763) (lf 3375433) (lf 134148203429908) (lf 9597722763)) (node (lf 11879702701) (lf 7822131139562495524888) (lf 11879702701) (lf 11879702701)) (node (lf 14966972559) (lf 8855419042361449857082) (lf 14966972559) (lf 14966972559)) (node (lf 68727060930637) (lf 1157562559697469558) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 3375481) (lf 7748515298953851863062) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 9150395794262824747036) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 10805641224) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372063017957968363734) (lf 9076680864566774104072) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 51129237069845) (lf 1144000075715338268) (lf 134148204101658) (lf 51129237069845)) (node (lf 1564861) (lf 9371864810638310735902) (lf 1564861) (lf 1564861)) (node (lf 67626206978075) (lf 10805411860) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634616894) (lf 891789696731332620) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127005875364007) (lf 1135019264605519939) (lf 9002902928456405270596) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 9371783754641110941742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827033) (lf 891820483057057825) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 7305658328797149446158) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112710479126669) (lf 3293523) (lf 135247849472020) (lf 112710479126669)) (node (lf 31339638579221) (lf 7896026202248525037592) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948559) (lf 9372081006510169096264) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 639585915622244360) (lf 16577896691) (lf 16577896691))) (node (node (lf 1252047977422454807) (lf 3473789) (lf 9224416954439885979670) (lf 1252047977422454807)) (node (lf 137451705696443) (lf 7822338307344378200092) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426780905495) (lf 882794047046451212) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 9127690248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882915343) (lf 900812289283219496) (lf 107763280150566) (lf 52228882915343)) (node (lf 565315) (lf 7379517376979811090472) (lf 565315) (lf 565315)) (node (lf 6241869901) (lf 17248206870) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 9002902897670079692812) (lf 2105593) (lf 2105593))) (node (node (lf 128104447402121) (lf 7895891089861657165840) (lf 135253084520516) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 9372080992216517935150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892581) (lf 1044943976006484038) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 7305793436785970806798) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 22541666230281) (lf 3195187) (lf 127552879132686) (lf 22541666230281)) (node (lf 11068532865974057410572) (lf 6715398548333900709904) (lf 9224480031222948347974) (lf 11068532865974057410572)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1098993768604794962) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863934074890) (lf 3195235) (lf 1126027458379579412) (lf 9961593105863934074890)) (node (lf 65424633159703) (lf 7379409283991684235292) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361344659) (lf 9372063002007264231514) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461525) (lf 7748308125674411048968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301653) (lf 963849490866397200) (lf 135247849472026) (lf 31337759301653)) (node (lf 16980091053) (lf 6715398556030482104350) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571270) (lf 88520215904270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 76969169551372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270367) (lf 981880382318731310) (lf 107759387836466) (lf 270367)) (node (lf 1026937276964839556) (lf 9372026945722454507560) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6376087639) (lf 137449758998554) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 945833992576466958) (lf 3178761) (lf 3178761)))) (node (node (node (lf 756688309946753156) (lf 3547567) (lf 882787994900283412) (lf 756688309946753156)) (node (lf 104465417232526) (lf 9372080975723843518480) (lf 16509747308) (lf 104465417232526)) (node (lf 990906280989720716) (lf 9371846811632964010042) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150666052579048063144) (lf 16375881844) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361898505) (lf 3457393) (lf 10066542614) (lf 44531361898505)) (node (lf 8120639543) (lf 8043555121041219354652) (lf 8120639543) (lf 8120639543)) (node (lf 64327135043605) (lf 675614719553486856) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684415537855774774) (lf 882780298319118344) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50031738724379) (lf 711654507528044572) (lf 1126008766681628698) (lf 50031738724379)) (node (lf 12819292335) (lf 7527109338470707314718) (lf 12819292335) (lf 12819292335)) (node (lf 14564384969) (lf 91270269943828) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 882782497342177292) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125355869667460) (lf 963872580610580538) (lf 15570108466) (lf 125355869667460)) (node (lf 126458200178887) (lf 9372026947921477763116) (lf 126458200178887) (lf 126458200178887)) (node (lf 17114587343) (lf 115459526115378) (lf 17114587343) (lf 17114587343)) (node (lf 3457297) (lf 78068681228302) (lf 3457297) (lf 3457297)))) (node (node (node (lf 24740957921293) (lf 3490121) (lf 945847186716147732) (lf 24740957921293)) (node (lf 11879686313) (lf 6641584554839210524696) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 9150666026733141884986) (lf 5436465229) (lf 5436465229)) (node (lf 13429734148749316948012) (lf 6124949611188743929864) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 46731190542357) (lf 3473785) (lf 9224254824853300346902) (lf 46731190542357)) (node (lf 1531963) (lf 7896026204447548293148) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 1125988426656464904) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957162926262) (lf 108860778528776) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85837127663781805736280084) (lf 900806791725080606) (lf 16509747226) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 8855419026968287068190) (lf 2105535) (lf 2105535)) (node (lf 12765696389844770185298) (lf 134151224066068) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204578693311) (lf 1107962482066341900) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 126456052433063) (lf 1117005965339246659) (lf 945863681135755332) (lf 126456052433063)) (node (lf 128106595147973) (lf 9150485876150976970798) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810649) (lf 945863684692525124) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 9002758783581515202574) (lf 3522841) (lf 3522841)))) (node (node (node (lf 6346382602072256233604) (lf 3539285) (lf 107759387836436) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 7379535382582227583000) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 9372081008709192351820) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 8559928836122088685576) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 3383707) (lf 91262820859930) (lf 100615582834835)) (node (lf 4094124085) (lf 9298122869240100470812) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038389123694614) (lf 1044923633632083980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238745) (lf 9076897037348888281096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52231030431767) (lf 783720897659125804) (lf 9002902911963730853926) (lf 52231030431767)) (node (lf 46734412161093) (lf 9371765736944066543656) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 10804936730) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 115458116829196) (lf 3195139) (lf 3195139))) (node (node (lf 15637881001) (lf 6641530507245635469328) (lf 945864780647383110) (lf 15637881001)) (node (lf 8560262142083443769480) (lf 7822257255745224917044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990887) (lf 13288874054) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 107761669537806) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1138821) (lf 3195179) (lf 8560181040999756775438) (lf 1138821)) (node (lf 7181131823) (lf 9371648630159615164432) (lf 127556637229126) (lf 7181131823)) (node (lf 15772377293) (lf 9371864822732938641460) (lf 15772377293) (lf 15772377293)) (node (lf 1908965) (lf 1157562556476244038) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980976582788) (lf 3359067) (lf 108858899480596) (lf 7527046286980976582788)) (node (lf 134153036562613) (lf 8043681219631762702360) (lf 134153036562613) (lf 134153036562613)) (node (lf 12470404365078758056002) (lf 9298239993616737894484) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 66528305913909) (lf 9224011622776840503304) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985488019) (lf 684626312694005776) (lf 11140382746) (lf 100615985488019)) (node (lf 8389107765) (lf 9371927859933582409756) (lf 8389107765) (lf 8389107765)) (node (lf 119311441649815) (lf 17248124940) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 639588116256112652) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 1080958476085649452) (lf 9224317884044176670758) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 9150422822457658785832) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 141301337702426) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 9003056020057410568204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989885655154697) (lf 3391797) (lf 1098956382189486094) (lf 1188989885655154697)) (node (lf 3288719399) (lf 7379517363785671557136) (lf 1098993765584830546) (lf 3288719399)) (node (lf 12249124504285802504260) (lf 9150548930943806783542) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1621357445551554600) (lf 17248878696) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113811198828687) (lf 3178857) (lf 16375513108) (lf 113811198828687)) (node (lf 105015642742935) (lf 8043492070646436053020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1089990970954113170) (lf 9372081032898448162936) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9298276040563618382004) (lf 74770146344968) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 101715094462601) (lf 702645109250031640) (lf 107759387836442) (lf 101715094462601)) (node (lf 8523341883) (lf 6862999530218191224862) (lf 8523341883) (lf 8523341883)) (node (lf 5973401685) (lf 1157552657113350158) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 9395404812) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319069) (lf 837768491234181172) (lf 1044943972181000242) (lf 1319069)) (node (lf 1468216364308684866) (lf 7527109346167288709164) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523604055) (lf 945847192018108454) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 1107963581577723918) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138699) (lf 3293509) (lf 3355656212) (lf 1138699)) (node (lf 3288719377) (lf 7379400274593406222360) (lf 9224480056511715786868) (lf 3288719377)) (node (lf 1504253957957607438) (lf 8043708259921224646714) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1925227) (lf 16778272890) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 3277173) (lf 91269531746326) (lf 79724190736521)) (node (lf 8120639513) (lf 7527055294175667142684) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 891801246032773128) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 9127215112) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404224882845128286218) (lf 918820090991370268) (lf 1126015363751493658) (lf 10404224882845128286218)) (node (lf 17114325151) (lf 9150422816960100646942) (lf 17114325151) (lf 17114325151)) (node (lf 14564368537) (lf 141300398063636) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345000124) (lf 1098955282677186572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324087980348211239) (lf 1144016568389754938) (lf 137447141638194) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 9150404811357684154414) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 1318962) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 78072573542414) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9887797121270329483274) (lf 3359055) (lf 107756703334420) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 6715425574329711493144) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 9372080998813587701818) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188794928) (lf 8559919828922833928200) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1243039680132481045) (lf 3244411) (lf 9224263832052555104278) (lf 1243039680132481045)) (node (lf 3959840795) (lf 8043618171436002656284) (lf 3959840795) (lf 3959840795)) (node (lf 65427317907539) (lf 141296639574028) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440295481) (lf 945830695786921992) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990895282853224588) (lf 1080950779504255006) (lf 882796790993535014) (lf 990895282853224588)) (node (lf 1515697) (lf 9372080983420424912926) (lf 1515697) (lf 1515697)) (node (lf 14967070931) (lf 141304022384660) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 107761535320076) (lf 2105473) (lf 2105473))) (node (node (lf 10920940896786848227336) (lf 1117024657037197379) (lf 127556503011396) (lf 10920940896786848227336)) (node (lf 119310502125705) (lf 9150539919346505515054) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 13154656324) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 945833992576712718) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 9463472261) (lf 3326251) (lf 9224263827654508593166) (lf 9463472261)) (node (lf 1342130966965370924) (lf 7526983229984559317008) (lf 1107994367904022598) (lf 1342130966965370924)) (node (lf 14698537099) (lf 7896044233139708969014) (lf 14698537099) (lf 14698537099)) (node (lf 16577798375) (lf 1157552661676752978) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 3408225) (lf 1126008766681628692) (lf 25840603766799)) (node (lf 65424767508503) (lf 8855401009271242670104) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410953392339) (lf 9150666042126304673878) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407238955171892) (lf 882780298318872584) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 819742003801809042) (lf 774698305241579536) (lf 107756703334426) (lf 819742003801809042)) (node (lf 12685107381) (lf 7379454321087469649950) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631447) (lf 1125988426924900364) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 8559928838321111941132) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122608365592719) (lf 819750794189783086) (lf 1125991174495895590) (lf 122608365592719)) (node (lf 125908377247941) (lf 9371846801737359360040) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 1318938) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 135249326424076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 137448483930126) (lf 92919001325701)) (node (lf 4228243471) (lf 9371783738148436525072) (lf 9224471030620763357266) (lf 4228243471)) (node (lf 14027432133) (lf 9298276005921082507318) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899561) (lf 1126027460996972648) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927837191354318991) (lf 3178861) (lf 1126035154961088532) (lf 927837191354318991)) (node (lf 855785096552431766) (lf 9371657643955939688476) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 64327135158341) (lf 2105377) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1044909887320178696) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454294) (lf 837753098071392280) (lf 1126007667169984538) (lf 972878685320454294)) (node (lf 4228243487) (lf 8043591150937750011934) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 1098966829294845966) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 675616911664529420) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11611218053) (lf 954863182198366262) (lf 1126008766681628722) (lf 11611218053)) (node (lf 127007486189767) (lf 7896107278036934131756) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070935) (lf 17248337958) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 675618012786769934) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1812062219) (lf 3260743) (lf 127550328356884) (lf 1812062219)) (node (lf 3288670225) (lf 6641539518842936737816) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 8043735281518988918842) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056427) (lf 1126035154961088545) (lf 2056427) (lf 2056427))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 10066739222) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 7379508363183486566428) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 1044923633363648520) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310323383) (lf 7748515291257270468616) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 1080949679992627228) (lf 1108013059601661978) (lf 1286173)) (node (lf 499761) (lf 8043681222930297585694) (lf 499761) (lf 499761)) (node (lf 1794139) (lf 141301337702420) (lf 1794139) (lf 1794139)) (node (lf 69827243728991) (lf 91268860657676) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100617059377319) (lf 981896874993221699) (lf 8560181070686570725444) (lf 100617059377319)) (node (lf 57729259970569) (lf 8043618181331607306286) (lf 57729259970569) (lf 57729259970569)) (node (lf 729121) (lf 141303753916466) (lf 729121) (lf 729121)) (node (lf 3277079) (lf 1125977980355690510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112711552835723) (lf 3195219) (lf 7248166932) (lf 112711552835723)) (node (lf 168229171789875) (lf 7896017195049270280216) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 9298239987019668127816) (lf 7583965201) (lf 7583965201)) (node (lf 140753663492272) (lf 9076428662987640897544) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 47830836387863) (lf 3391869) (lf 9076743922658138800150) (lf 47830836387863)) (node (lf 12752224443) (lf 9371783744745506291740) (lf 12752224443) (lf 12752224443)) (node (lf 65426781003799) (lf 141296639623180) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 127552476479496) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870935) (lf 783718698635870248) (lf 11140481062) (lf 34636696870935)) (node (lf 2105521) (lf 9150368779262130241576) (lf 2105521) (lf 2105521)) (node (lf 1126021967399051474) (lf 1157552657650221078) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056881) (lf 8560181039900245147660) (lf 1056881) (lf 1056881))) (node (node (lf 15637749927) (lf 1144052852273938499) (lf 1098986069003436100) (lf 15637749927)) (node (lf 128107668906181) (lf 9150666020136072118318) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445732885817342951584) (lf 1107993271278157892) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522847) (lf 1098956382189010958) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13221601413) (lf 3457327) (lf 9002956941965119864846) (lf 13221601413)) (node (lf 1417261) (lf 6862963493724590800912) (lf 137452242026566) (lf 1417261)) (node (lf 128656686547082) (lf 9297996782744185028662) (lf 128656686547082) (lf 128656686547082)) (node (lf 16577781927) (lf 14094180434) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 3514795) (lf 1126015363751493652) (lf 43433863667727)) (node (lf 30239992635415) (lf 6641539521041959993372) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605361377491) (lf 9298239996915272777818) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 74774038609928) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419851410) (lf 918813493921603600) (lf 7248166938) (lf 963870386419851410)) (node (lf 12685058205) (lf 7895981169550786134046) (lf 12685058205) (lf 12685058205)) (node (lf 135804653068487) (lf 88520215707662) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946306040904549089338) (lf 675616911396077580) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 999903581619609742) (lf 927837185984978990) (lf 891820483057057842) (lf 999903581619609742)) (node (lf 954875284611965060) (lf 9298140890235679752232) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14832738461) (lf 135250735710234) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 78068681179150) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187435657) (lf 3473729) (lf 82465117093908) (lf 110511187435657)) (node (lf 855780697969049742) (lf 9371864802941729341456) (lf 135255500439656) (lf 855780697969049742)) (node (lf 14832738445) (lf 8855337977568157040698) (lf 14832738445) (lf 14832738445)) (node (lf 132506789159081) (lf 135250735710316) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854093) (lf 3375473) (lf 891795194289274902) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 8043537106642709839900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 725157614459142152) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975031351) (lf 1125974681820807176) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859676187) (lf 1116976278525206552) (lf 13288128538) (lf 50029859676187)) (node (lf 12819325103) (lf 9150404802561591132190) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 88520752545812) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419772) (lf 82472767504396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15369412781) (lf 918836583665786938) (lf 1098993765584617522) (lf 15369412781)) (node (lf 117661570236615) (lf 9150548925446248644652) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038159) (lf 1157562554328760358) (lf 14967038159) (lf 14967038159)) (node (lf 3375377) (lf 9002686725987477143566) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155211) (lf 3408201) (lf 137447140966420) (lf 1155211)) (node (lf 11879702697) (lf 7895918115857467949080) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 9150566947541339553850) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727060930605) (lf 630578715964833800) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161207443) (lf 3408249) (lf 882787997585014806) (lf 14161207443)) (node (lf 12416524441) (lf 9371756723147742019612) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 17248092168) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968363702) (lf 7748524298456525225992) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 33537051025421) (lf 774706001822973982) (lf 135247849947162) (lf 33537051025421)) (node (lf 1564857) (lf 8043735266125826129950) (lf 1564857) (lf 1564857)) (node (lf 67626341195859) (lf 17247862804) (lf 67626341195859) (lf 67626341195859)) (node (lf 14093889002893577273406) (lf 945832893065084940) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 100067236446375) (lf 1144026463994478659) (lf 9076689904751377694788) (lf 100067236446375)) (node (lf 99135754527527676485861384) (lf 7600959373956556062766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827025) (lf 891820489163980868) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 8560036925811680657422) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552868493) (lf 3342675) (lf 137447141163028) (lf 112711552868493)) (node (lf 64325255864371) (lf 8855256894083166552088) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448465) (lf 9371900864724097204300) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 639585917232857096) (lf 16846332147) (lf 16846332147))) (node (node (lf 1252047979033067543) (lf 3506557) (lf 10067214358) (lf 1252047979033067543)) (node (lf 16778756283) (lf 8043699236229295472668) (lf 16778756283) (lf 16778756283)) (node (lf 103367511432038939215151174) (lf 891801246301208588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554777) (lf 1098953083654602760) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52231030431771) (lf 918826688061136936) (lf 9076680881059448520742) (lf 52231030431771)) (node (lf 581699) (lf 7896026211044618059816) (lf 581699) (lf 581699)) (node (lf 8389369947) (lf 1157560354231730198) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 9224263826554996965388) (lf 2105585) (lf 2105585))) (node (node (lf 11879653513) (lf 5829873768000938803216) (lf 137452107808836) (lf 11879653513)) (node (lf 7969930299079227113608) (lf 7822239241346715402292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 1157552660871446598) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 7748515294555805351950) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 40133852274697) (lf 3227955) (lf 9003056021156922195982) (lf 40133852274697)) (node (lf 11879686285) (lf 7379481334988652527632) (lf 1044950569519480914) (lf 11879686285)) (node (lf 44535388872717) (lf 9371864823832450269238) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 1108000967859552338) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593105864873598986) (lf 3228003) (lf 884756) (lf 9961593105864873598986)) (node (lf 93696104730989123407855638) (lf 7526983236581629083676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089990970954121427) (lf 9372081016405773746266) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664461493) (lf 675614718144200712) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346069) (lf 981863889644314640) (lf 137447141163034) (lf 48929945346069)) (node (lf 16980091037) (lf 6862972508620426952734) (lf 16980091037) (lf 16980091037)) (node (lf 8191327264458147414166) (lf 882794047180668942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501134042) (lf 882782497342128140) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270365) (lf 1080959575597277230) (lf 13153894450) (lf 270365)) (node (lf 1630279) (lf 9372062974519473537064) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 141304022384666) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 1044913185855012878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900803498022609028) (lf 3178821) (lf 891795194289242132) (lf 900803498022609028)) (node (lf 855780697969049742) (lf 5829873772398985314328) (lf 16778215532) (lf 855780697969049742)) (node (lf 1695823) (lf 8043699252721969889338) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 17248977012) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 1098960780235325462) (lf 82209907356971112272592904)) (node (lf 3825639449) (lf 9297933718055750565916) (lf 3825639449) (lf 3825639449)) (node (lf 102762089264516544363790356) (lf 747686057956655112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204444672231) (lf 891787497708077064) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 32437673615371) (lf 774704902311346204) (lf 1044950569250865178) (lf 32437673615371)) (node (lf 12819292319) (lf 7822257243650597011486) (lf 12819292319) (lf 12819292319)) (node (lf 16711885015) (lf 141298384551956) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 891789696731136012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 125356406538372) (lf 981886979388497978) (lf 1099005860212703282) (lf 125356406538372)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 127554154201138) (lf 14966972575) (lf 14966972575)) (node (lf 3490065) (lf 882783596853805070) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42333143965709) (lf 3539273) (lf 1044926379994693652) (lf 42333143965709)) (node (lf 11879686289) (lf 6715371531134182948888) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 9298239979323086733370) (lf 5436465225) (lf 5436465225)) (node (lf 13429788191944845393964) (lf 630578717978099720) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 46732801155093) (lf 3506553) (lf 8560181045397803286550) (lf 46732801155093)) (node (lf 33539064487963) (lf 8043600157037493141532) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 1157562552315494408) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 9002902895471056437256) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663781805736280076) (lf 918821190502998046) (lf 16778215450) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9150566932148176764958) (lf 1548473) (lf 1548473)) (node (lf 12765696389844770185242) (lf 141303619682324) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1153061709118619870) (lf 1125976880844259340) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1384489) (lf 1117009263874179139) (lf 115461874925636) (lf 1384489)) (node (lf 110514274869385) (lf 9371864819434403758126) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 1044942876494856260) (lf 1810641) (lf 1810641)) (node (lf 3244315) (lf 9076545759876487626766) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7526974222789667537028) (lf 3359063) (lf 13153894420) (lf 7526974222789667537028)) (node (lf 11363716799950966136882) (lf 7822257240352062128152) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948553) (lf 9298140911126400680014) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 639585921125171208) (lf 16846315731) (lf 16846315731))) (node (node (lf 118207768879251) (lf 3408255) (lf 882796790993436698) (lf 118207768879251)) (node (lf 4094124077) (lf 9371909845535072895004) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748167) (lf 1157552656979132428) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 9224470989938833129480) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86440483642843358226989070) (lf 837764093187670060) (lf 9224263840848648126502) (lf 86440483642843358226989070)) (node (lf 11953868503918762827842) (lf 7379535391378320605224) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6241820701) (lf 17247387674) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 9002956940865608237068) (lf 3219847) (lf 3219847))) (node (node (lf 15637749897) (lf 6862891436130552741904) (lf 115462009143366) (lf 15637749897)) (node (lf 8560262142083443753096) (lf 8043618184630142189620) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990891) (lf 17248600134) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 9002893891570336563214) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1204357) (lf 3244331) (lf 891790798793261070) (lf 1204357)) (node (lf 7181033483) (lf 6346391609265000529936) (lf 9224416980828165046342) (lf 7181033483)) (node (lf 14698520715) (lf 9372026952319524274228) (lf 14698520715) (lf 14698520715)) (node (lf 16443547845) (lf 1044950569250865185) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3490139) (lf 13288128532) (lf 1171471)) (node (lf 1499191) (lf 7822338305145354944536) (lf 1499191) (lf 1499191)) (node (lf 1522263958689046594) (lf 9372026969911710318676) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727329169461) (lf 74768535683080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 702640711203520528) (lf 1098969576328445978) (lf 118208171532435)) (node (lf 4094009373) (lf 9372026939125384740892) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415255) (lf 1098966829160628236) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979499) (lf 7231763265011608305676) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 105014031999119) (lf 1135001672419401772) (lf 127554489745446) (lf 105014031999119)) (node (lf 125907840344261) (lf 9297996775047603634216) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853197) (lf 127554154201114) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 9396125708) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989886728896521) (lf 3424565) (lf 1107963581578444814) (lf 1188989886728896521)) (node (lf 3288719375) (lf 9371765723749927010320) (lf 134154512400466) (lf 3288719375)) (node (lf 12249052440094493409292) (lf 9371909859828724056118) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621361843598065704) (lf 1157559260223012968) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 783713206245908618) (lf 3211625) (lf 16509747220) (lf 783713206245908618)) (node (lf 135802505322663) (lf 8855148809891132719132) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 10805583892) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 882780298318921736) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 119307280507017) (lf 711652308504789016) (lf 13153894426) (lf 119307280507017)) (node (lf 4228309039) (lf 7379508364282998194206) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 88520216379406) (lf 5973401673) (lf 5973401673)) (node (lf 9372076526007534436538) (lf 1098955282677137420) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319065) (lf 1080962874132160564) (lf 108858899480626) (lf 1319065)) (node (lf 1468220762355195970) (lf 8043618180232095678508) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 6376054815) (lf 1157552658723962918) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 1125977980355641358) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006739467) (lf 3342661) (lf 107756703137812) (lf 1006739467)) (node (lf 7583703087) (lf 7600761203478323494936) (lf 7583703087) (lf 7583703087)) (node (lf 1504253957890424846) (lf 9150512904345811009594) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 8255283307) (lf 17249026170) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059469) (lf 3309941) (lf 891795194289471510) (lf 114908697059469)) (node (lf 12416639157) (lf 7600842270470639566876) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 1157533965012746248) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310421719) (lf 1098953083654127624) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10404368998033204142090) (lf 954848888547205148) (lf 127550597431322) (lf 10404368998033204142090)) (node (lf 9371806279240076607646) (lf 9297996769550045495326) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711885001) (lf 108862456250388) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606779068) (lf 1107962482066145292) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 161631296618535) (lf 927851479636181059) (lf 16509747250) (lf 161631296618535)) (node (lf 57729796874311) (lf 7600896323561772761134) (lf 57729796874311) (lf 57729796874311)) (node (lf 761937) (lf 2105394) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 9529671694) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9887797121271134789642) (lf 3457359) (lf 108856349179924) (lf 9887797121271134789642)) (node (lf 32439284441139) (lf 6862999526919656341528) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 9371864833728054919240) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161131920359472) (lf 630578721870413832) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1243039680132513813) (lf 3277179) (lf 945838392368316438) (lf 1243039680132513813)) (node (lf 8254873651) (lf 8855274910680699322396) (lf 8254873651) (lf 8254873651)) (node (lf 52232641470487) (lf 725162012774154252) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528306077785) (lf 115457848393736) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 990895282853224588) (lf 1116979577060089886) (lf 891803990382493734) (lf 990895282853224588)) (node (lf 1515681) (lf 7379481348182792060968) (lf 1515681) (lf 1515681)) (node (lf 138003676356819) (lf 88520752578582) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 9002893890470824935436) (lf 1056895) (lf 1056895))) (node (node (lf 11879653543) (lf 1135039055815114819) (lf 9076843027138708570180) (lf 11879653543)) (node (lf 128106595147913) (lf 8855401021365870575662) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777825) (lf 17248583748) (lf 1777825) (lf 1777825)) (node (lf 3490077) (lf 1044913185855258638) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1122437) (lf 3391789) (lf 8560235084195285319694) (lf 1122437)) (node (lf 1342130966160048138) (lf 7895918111459421437968) (lf 1126008766681940038) (lf 1342130966160048138)) (node (lf 15772377227) (lf 8043618185729653817398) (lf 15772377227) (lf 15772377227)) (node (lf 15638257863) (lf 115459526328402) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 3440993) (lf 1044950569250865172) (lf 43432789811215)) (node (lf 34638307680295) (lf 9372026936926361485336) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211795902611) (lf 9372026971011221946454) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 891787497707831304) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191877664914) (lf 783705504496336912) (lf 108856349179930) (lf 963857191877664914)) (node (lf 12685107373) (lf 8043537107742221467678) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164807) (lf 88520215658510) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 639588120148426764) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 855771900802154638) (lf 837765192699297838) (lf 134151559610406) (lf 855771900802154638)) (node (lf 117111747289221) (lf 9371864816135868874792) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353237) (lf 2105370) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 137448349712396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 9076897040647423164430) (lf 110511187370117)) (node (lf 11142112670088899641358) (lf 7600959357463881646096) (lf 15570141288) (lf 11142112670088899641358)) (node (lf 14027432077) (lf 9372062982216054931510) (lf 14027432077) (lf 14027432077)) (node (lf 128108474212521) (lf 1157562558757945448) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837191354310794) (lf 3244397) (lf 747680004065935382) (lf 927837191354310794)) (node (lf 1107989974287311014) (lf 6641584557038233780252) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 46734814781461) (lf 137449759055994) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511255) (lf 9127018504) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576584) (lf 927825091357073432) (lf 945864778902454298) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 6863008537417445982238) (lf 8523341871) (lf 8523341871)) (node (lf 8120901717) (lf 1157559254183215118) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 675616913275142156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15369347241) (lf 1080963973643788342) (lf 1044950569250865202) (lf 15369347241)) (node (lf 127008023060679) (lf 7896125292435443646508) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070927) (lf 1157559255793827878) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 7231799294908138962958) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122891) (lf 3293511) (lf 7247970324) (lf 122891)) (node (lf 7583703081) (lf 6862900447727854010392) (lf 7583703081) (lf 7583703081)) (node (lf 14966972615) (lf 8043744288718243676218) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930667) (lf 1126035157578367094) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7674638256168252850316) (lf 3309943) (lf 1125982378402398230) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 7822230220953321111580) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 1157552656710696968) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 882780301003620360) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15944730714125) (lf 1116978477548462108) (lf 1126027458379579418) (lf 15944730714125)) (node (lf 466993) (lf 7600977379558972555294) (lf 466993) (lf 466993)) (node (lf 67626206978131) (lf 127554154201108) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243728959) (lf 9224119711366920847372) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 127005338443943) (lf 1080976068271767619) (lf 891820485607211076) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 9150422825756193669166) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 106390194915959185433296928) (lf 137449758998578) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293463) (lf 747675606824828942) (lf 3293463) (lf 3293463)))) (node (node (node (lf 112709673787525) (lf 3227987) (lf 409620) (lf 112709673787525)) (node (lf 168229171806259) (lf 9150395792063801491480) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 9372026963314640552008) (lf 14027448525) (lf 14027448525)) (node (lf 140753663295664) (lf 9224002615577585745928) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 47832447000599) (lf 3416479) (lf 9224317875248083648534) (lf 47832447000599)) (node (lf 137451705696443) (lf 7822320292945868685340) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232641372183) (lf 747686058225090572) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445145505848) (lf 9076842994153359736840) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915351) (lf 819747495654899752) (lf 1125991174495420454) (lf 52228882915351)) (node (lf 2105505) (lf 7822230227550390878248) (lf 2105505) (lf 2105505)) (node (lf 1810525) (lf 141297311383574) (lf 1810525) (lf 1810525)) (node (lf 2105599) (lf 891789699281633292) (lf 2105599) (lf 2105599))) (node (node (lf 128104984289447) (lf 5756068777307456864272) (lf 1126007667170312260) (lf 128104984289447)) (node (lf 119310502109321) (lf 9372026949020989390894) (lf 119310502109321) (lf 119310502109321)) (node (lf 876611) (lf 1126007669787672644) (lf 876611) (lf 876611)) (node (lf 3162407) (lf 1107963581577969678) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1613957) (lf 3522863) (lf 9224317870850037137422) (lf 1613957)) (node (lf 7315267629) (lf 7600833256674315042832) (lf 9076897071433748742214) (lf 7315267629)) (node (lf 128657491853450) (lf 8855337975369133785142) (lf 128657491853450) (lf 128657491853450)) (node (lf 15503777959) (lf 14093918290) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879765196810) (lf 3539297) (lf 127550597431316) (lf 9961448981879765196810)) (node (lf 65424633258023) (lf 6715326497336932417564) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953375891) (lf 9372026973210245202010) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205973) (lf 9126969352) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1253401) (lf 927820693310562320) (lf 409626) (lf 1253401)) (node (lf 16980091061) (lf 8043555122140730982430) (lf 16980091061) (lf 16980091061)) (node (lf 122609976533143) (lf 78073982828558) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140459) (lf 76967558938636) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8191210140627843072142) (lf 954858784151855150) (lf 945863679390810162) (lf 8191210140627843072142)) (node (lf 1026932878649892996) (lf 9371927866530652176424) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16980353181) (lf 135248588226586) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 882783596853755918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261177481) (lf 3506497) (lf 747680004065902612) (lf 110512261177481)) (node (lf 104465417232550) (lf 7896161305839299887120) (lf 137454523727976) (lf 104465417232550)) (node (lf 114912724033677) (lf 9150485882748046737466) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 141303753916524) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898509) (lf 3408241) (lf 1044917583901573142) (lf 44531361898509)) (node (lf 1107989974220062870) (lf 6420241642551826022428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51132995510293) (lf 88519813005320) (lf 51132995510293) (lf 51132995510293)) (node (lf 1684415537923154006) (lf 747672308289945608) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437539397643) (lf 1134990677303123992) (lf 1098987168514752538) (lf 32437539397643)) (node (lf 12819325087) (lf 9371765731446508404766) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 10804740116) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 747674506507796492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 98967590600836) (lf 927843783054745658) (lf 1126015363751493682) (lf 98967590600836)) (node (lf 126457663258823) (lf 9298140892434703007788) (lf 126457663258823) (lf 126457663258823)) (node (lf 17114587351) (lf 107762944606258) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 9224047654872394416142) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1171595) (lf 3424585) (lf 91262820859924) (lf 1171595)) (node (lf 11879702673) (lf 8043492068447412797464) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378695822) (lf 9298140900131284402234) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129722466349) (lf 5534653800828964536328) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14094090387) (lf 3424633) (lf 107762206408726) (lf 14094090387)) (node (lf 16711622825) (lf 6863008536317934354460) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 1098966828892192776) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372063017957968232630) (lf 8560181037701221892104) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 51129237069837) (lf 783713201077731358) (lf 137447141638170) (lf 51129237069837)) (node (lf 1564849) (lf 8043744273325080887326) (lf 1564849) (lf 1564849)) (node (lf 52232909905947) (lf 1318932) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093889002893308837950) (lf 1044912086343630860) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 126455515512999) (lf 963883575726948419) (lf 9224263857341322543172) (lf 126455515512999)) (node (lf 114912455614661) (lf 7896107279136445759534) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 891820487016497220) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 747675610717143054) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552835717) (lf 3391829) (lf 891820483057057812) (lf 112711552835717)) (node (lf 33538661834773) (lf 9150404799263056248856) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 9372026965513663807564) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 7231763262812585050120) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047979033116695) (lf 3539325) (lf 135249997512726) (lf 1252047979033116695)) (node (lf 16778772667) (lf 9371864809538799108124) (lf 16778772667) (lf 16778772667)) (node (lf 103366625961301253300994070) (lf 945844441829752844) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554745) (lf 1125974681821478920) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 34636696838159) (lf 1080956277062393896) (lf 891803992932794406) (lf 34636696838159)) (node (lf 680003) (lf 8855256902879259574312) (lf 680003) (lf 680003)) (node (lf 6241869853) (lf 1157562553255018518) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 8560235083095773691916) (lf 3162371) (lf 3162371))) (node (node (lf 15637815465) (lf 6346382602065745772560) (lf 9224480030123436720196) (lf 15637815465)) (node (lf 8560226109437932765320) (lf 7896026217641687826484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990885) (lf 108862456561734) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 8560172033800502018062) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 40134926016521) (lf 3277107) (lf 9076842997451894620174) (lf 40134926016521)) (node (lf 12684992653) (lf 7527055287578597376016) (lf 127557442535506) (lf 12684992653)) (node (lf 59929625468997) (lf 9371873831031705026614) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642281) (lf 1157560358258262098) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938927759) (lf 3260771) (lf 134148204101652) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 7600770212876601507868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380739747986) (lf 9298276037806919712880) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664330421) (lf 82472499068936) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210772) (lf 1080943082922860560) (lf 891820483057057818) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 891801246435426318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501134010) (lf 891789696731086860) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270361) (lf 1116988373153112110) (lf 1098986069003108402) (lf 270361)) (node (lf 47834058006599) (lf 9372080988917983051816) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 91270270042150) (lf 8523604059) (lf 8523604059)) (node (lf 3227913) (lf 78072573493262) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900812294115631236) (lf 3195205) (lf 1044917583901540372) (lf 900812294115631236)) (node (lf 104465350049934) (lf 6641530511643681980440) (lf 1126034055449444460) (lf 104465350049934)) (node (lf 52232104501263) (lf 8855355991966666555450) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150634525732254580904) (lf 16510099574) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 1107967979624284182) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 9371720694350722990108) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 1157516372826439688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 945830694041829384) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50029859659787) (lf 783712101566103580) (lf 115455969345562) (lf 50029859659787)) (node (lf 17114325175) (lf 7896044219945569435678) (lf 17114325175) (lf 17114325175)) (node (lf 14564384921) (lf 10804936724) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 945832893064888332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125356406571140) (lf 1080966172667043898) (lf 884786) (lf 125356406571140)) (node (lf 44535120453701) (lf 6863008546213539004462) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587295) (lf 141302814277682) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 891790796242763790) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217707533) (lf 3391821) (lf 91266713174036) (lf 42334217707533)) (node (lf 16174686381) (lf 7379454317788934766616) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 9372026955618059157562) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 3539321) (lf 891795196839772182) (lf 46732801187861)) (node (lf 4094124059) (lf 9371765730346996776988) (lf 4094124059) (lf 4094124059)) (node (lf 48934106587159) (lf 725157614727577612) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 9076689871766028861448) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 927828389891956766) (lf 1108019656671526938) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 9298140884738121613342) (lf 1548465) (lf 1548465)) (node (lf 14832853203) (lf 135250735710228) (lf 14832853203) (lf 14832853203)) (node (lf 9445881521099733975230) (lf 7305793435686459179020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241161) (lf 1080983764853276739) (lf 9002956971651933814852) (lf 57727112241161)) (node (lf 128107132035271) (lf 7896134300734210031662) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105565) (lf 1157552660737228868) (lf 2105565) (lf 2105565)) (node (lf 3277083) (lf 9224119712466432475150) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7527046280383705464964) (lf 3424599) (lf 1126007667169984532) (lf 7527046280383705464964)) (node (lf 11363716799950966136852) (lf 8043618169236979400728) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027399313) (lf 9371927887421373104206) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 78074452492296) (lf 2007157) (lf 2007157))) (node (node (lf 100615985504407) (lf 3441023) (lf 891803990382395418) (lf 100615985504407)) (node (lf 4094124061) (lf 8855419025868775440412) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415315) (lf 88520082161676) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 9224479997138087886856) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664234464075638292494) (lf 918828887084392492) (lf 945847188461338662) (lf 86441664234464075638292494)) (node (lf 1459208065542299714) (lf 7600896320263237877800) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8389369933) (lf 107762944606234) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 9076743917160580661260) (lf 3227907) (lf 3227907))) (node (node (lf 8560118009301034123400) (lf 7379400270195359711248) (lf 9002956972751445442630) (lf 8560118009301034123400)) (node (lf 14698537165) (lf 9297996781644673400884) (lf 14698537165) (lf 14698537165)) (node (lf 133056612319460) (lf 1098987171535028294) (lf 133056612319460) (lf 133056612319460)) (node (lf 3506473) (lf 9076680867865308987406) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p37093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc6178c210ee230c434087751856307c32a8ba326ea333c66c86010d561a842fd937b835618ea9bac76f0ee630bc610852f0ee230c434087650de2236c3c987fd11ae1e443dc87751856307c3298c1d0caa2e8c2f485df26e24d9c21d838707e2389c0f286ab03562dea9b3c05900ea289c0d09366983f1dbc3b98c2f0eea30ac3b88c310eca334471083e707e24dc460f88b90f22235c9bb937518421a0429786f0a6eb1dbc3b98c2f19a24ddc71083e707e2378c6fc83bd1362129c9ba8529074e0e049bcd27110914dde16182c516f600e453c537599a238841f383f10ede1dd46159371183e22e43c888d70ee630bc3b285e50bbe1bc49b9c67f09b5307e3b7877518561d942f485df0bae19a4232845f08da307460f8a270876031422b5371849e09445bd8037144d4dbe2f2836f06d204c29b6c76f0eea30ac3b88c31070a30743298cd107e238829b5c76f0ee630bc3ba8c2b0ee230c43b285e90bca177c1b7836309b6058c33f8adf0de24d940a788d70caa194c3c88ba3183a1ee421d8075144e4da6128936788da030a9b2c30b0b061bc439d936391aa4d8647788eca6bf4d6c513801b26bb04c453c535b8bd20dbc1b6807501a54d6625f932511a921164448844a6af06ac5fc5355810e08ea9a9c7710ede30c43b98c2f18421a046c953518f2e1f6a6b0cd610dc235429a7c70d1b394d3660f85a9166d4d2e1bf93498be220f447088989b2734243b793471b262b7a9a3c5df06de0d8c0b34d939b26053c6ae534586c60d6c61682f0a68719f4177487189161e0e001887111661e0a96bc80710dd1fbe3f7879b91c21e6a3fcc7f925ae0e9a9a0c29525214cfe28883baa67b1dbc2dd85ec866f0cdc0ca4abda67a0c0417e8abca67b2ae41848aeaa6771dac294859b0b9d4cce23b9332a6730d6c2eb819491f3173c3a988f911154cde0d28162a66b094c1105333870a0fd2998c54109a94cbe23885af17aa17b41ff8541073519c63ba847d0ce14cb633c82b0a6571dd43384bd58b0a161c1cd4b4b90620d4258fcb4b0122023c58f4b4b969602345ea5321a6420d4236dc6730da91b5e36b85fb0db54a5e3cb88968f974a5c3e553298f22235a993c1a50b2a01e40b2532591de21da449c7951126173a991c309102315fc32c821b08562044431c89510c54c8641788f991f623e298fc8e30f954c762a38700a63721bc3eec8cd0fb94c663018398a62f120c06b53158c6e1c0a989c6370d414c460af827f0fca209e46c8826a61f19e42ff530d8c2217fa094c1a70251063e0d1818ea617150423b9309870a0ff2983cd3b1a7a0dc2982c5930e914c0e19982eca6031f7c404c8b3101104be0d38549025d4bfe0d3812ea5fb068c19b818e8fe702743f992fb919a1ec23abc7670b4a1d5a26fc4e709be173a97cc7670ead4bde3b4858306a2057c41892f591de1f8a979c76d0cce0d4445d88bd10694bc646688e4a5df0f6c1d952ed8c1217fa43ec8fb10f922d645a886591f62192401c803115b238445652eba54e071a974c89b0be14b9e3fa87cd91661f32972c5df0bae0dbc1ad856d01aa064a971c36d06b608da970c5e90bbe002c0088b85801a10ea5c1c5e906de0db403a80ce96fb1dd43b98b8516fa18745c1484f9112213a96fc04f0456084a96ec77f0fb94a4e0299292901b004c931478d8f1a203296dc78710154b663c687f8a5af1e3442852d58efa0dd442583a8a58f0ddc96347af91c61eba969c51102294a4694881caa5a30dd43ba87730c7218ec1de81dd074a071c967c84f11121fda3c2c81f0f0a4b363c18002a59700440054c298eea1dcc310862318514b2696283a8a58f0ea424592c59096238c4364c2d8ee21dbc1b1835b0c9a30b41768722a5870124960c383257f20f43bc87778eee000a95ec83d11c2206295dc4ad255930b66168dc6a5730054219839a89130ddc244486ba4e221aa95bc04924c94ad61b4836305094a8632685fb25411f0647087c0a56701240a781489ab309ec6ac52b186ee1a0c340826d25321222957c88910e5227e44f85f0a55b17c4244889f913e4aae4598870985b15ac95186750cf2386471e92a503820d6c1b482af0a9a30b43c2889f06ee17c43248e30985b0ddc3b98771103e21c41358c2d09114aa6172927ea54f17c43f888e311354a9614b8e40a5471934950c7710ede4a7e1b1835b253b0bb438f529b86ee122c137929990e62224410529791c6206a94ac29724ff17c493f826ea52700540054c2d8d0a1a1c61652918fe21df440d826ea51f17cc3ba87730bd2179430783f50c854a360a780e6a51709ac40d877d0fe20722944c2951ae94a1e14b826ea50b227c2f847a591c21e92941c27b250317c4136927f913e49f6459881e8eff23343bf527b842a49e69288210a4ef18347204bf18d6a2fc293ac8050efa1fc40e352738efe000a938c8e1107949be3b9876f0a1e1b4a936c2e504dd49ae02980c5015549a60e5925ba4b61fc2933c6450f1317c445087878f121e1c0015265829e019a931c053001549860288212a4bf0ea492ec84b24b71df43bdc77b0005496644d925791c6212a927c5f1249e084a403c8cd100d1e063c09255913a17c2929c511094949462f8924f900e233444e524d900a492e47187f0890b0ddc242524988d2093c3108666a48f17a42f283ab07e5) (ReplayFast.packedGroup 6 0x1e403a8adf144e09449b387b90f761e443c987d5106a22440bd812096f7364c3b78773185e1dc461880710d062fe46558a79058a1dd4615834d1836187429984690bd2177c21d837903560f545bd885d049e07943cb880080e31dbc3b98c2f195629e41628c1f0eea30ac1a68c1b0c3a14cc234877118621d942f485df1c661bc432988db183a1e4c42c8d9307aa01c41bc843a9b271dbc6558a79069a306c00c801d26b6289a655c76f0eea30ac3b88c31183e378c7198653183a32ac3bc85e50bbe0dbc1b484db09aa04b400b80d5001601b46c94de3983e1dbc3b98c2f0ee230c41b483630d060a145fc4cab983e1de43b7877518561dcc617834d183618743b88c310bca177c1b783691746195471084db0262180c0088c2783fa06ea60fc76f0eea30ac3b98c2f069a306c30e84690ee230c43b285df06de0d8c33f8c1f1746092c32a83090cd222dc3c788ed0e76160c9704c1f983e18043b987710eea0d3431c85fb0d4630860d5864280e301643b7877518561dcc617834d1836187429984690eca0b1437888d70f2230840cf87b915be01c451382510185308602c876f0eea30ac3b98c2f069a306c30e85330ee230c43b2936526da194c51380751839307e33f876f0eea30ac3b98c2f069a306c30e85330ee230c42f485df1c4219543298ba3183a308421d805900ea01e45138adf183e4db2610c76f0eea30ac3b88c310ee630bc1a68c1b0c3a38843298c1d08661dbc3ba8c2b0ee630bc1a68c1b0c3a1dc46188e210caa2e8c4d8c36d06c608823bcc76f0eea30ac3b98c2f069a306c30e8771186230843408779002e0e6498c86071c4d1de63b8876f18621dcc6178c210d021dd4615834d183618742f485df0ef2307421d8059195626c46138e329957177c2f4876f0ee230c43ba8c2b069a306c3bc8c1d087601643b98c2f0c3a3884613c655174601d403c8a2715be4dbc60fc2c3057e4d5c5bd49b18eea1dcc3b886010d4217ec31c47798ca60dec6f1434d8ede1dcc617877518561dc461885e90bca307c00c8779183a194c1a68c210d0238cc43083fd1bc6180435086771c2212bc6aa48618c0e20f600b839a869b17a460f80190bca309c1fd861b107a0de43b7877518561de460e84650ee230c4329857f0ee630bc3b289b100b210ac42f88610f1e1e4c45b88f30cd20d34125824f0e762e8c5bd868326ad309e41e83790ede1dd4615877118621de460e8653195611942bf8c1f00321dcc617876506da0da41ad83db1c42187c5bd81ff0c2e076c4d8805908564d7442f878f0f6e22342e78c27144e09449aa80be984f1dbc2f4836f06da0344050809f269926c63b78779183a307c00c85e906de0db40699347144d20f660f80190bca17a41fa876f0eea30ac3b88c310ef2307432985df06de0da46aa813109a629e408c8d6f01aa14440884779983e00643ba87730bd217942ef883d0ef20e141fe928f0c76180426d47798ede1dd4615883d16f6307c00c8771186217941b783690ef219549af8ba28ef31dc43b78c310ee630bc61086810eea30ac41e8b7b0c3e106c7108e330c021de241ecc1f00321dbc2f485e50bbe0dbc1b4836326a620f430d83fd070a30846aa813114f2036c970483da6a64dc4719841b1c4218bc9b98779877a1dbc4d887730ee217942eb86ab0d4209c433986771c6e38446e1826b10321de441e837f1bc60f6c6fc851b09d2309a9b9d3531c4218bc31593711c66307c00c876f0bca177c1b78369070a4ccc6aa813109a629e433b81190bfe35bc200933ea6e31dbc3b98c2f0ee230c42f285df0cfe1a04610838509b54d4e60f80190ede1dd46158771186217a42f285df0caa4df45d1935b144e4d4c21d83fd00b201e430d8adf26de30849ae937326d94d7660f80190ede1dcc61785e506de0da429b935ca6db1dc43b78c310616160c3ba8c2b08da09440d08773185e1d941b7936ca6df1dc43b78c310616160c3ba8c2b08da09440d08773185e1d941b786810a5e4db637888d511ae1e3c3c887e30f72223c0ae80bf0b9e05cc0439339166d4d4e3b8876f18620e146108773185e1a041c38775185619545d181ab0d5638f260fc76f0ee630bc3ba8c2b0ee230c42f485e5183e186c30f8b7b26a633441fe86550ca6182c5d18c1d03560e145fc86ab0d0633629a9c76f0eea30ac3b98c2f183e187c5bd877118624dc401c803714f2289c0cf846d26a630742bf8653268e016406187b726d71e3c42f8428a68f1dbc3ba8c2b0ee230c43298d0100ba4d1a9a9c76f0eea30ac3b98c2f183e187c5bd8037144e00e453c937726e217a42ef936b08760e141c3936d26a62e8c02d9347a68e2b7a9a9c76f0eea30ac3b98c2f0c3e2dec3b8935303561aaa9b6c7710ede30c43b98c2f18421a043ba8c2b1a02342432a86ab03562e8a9b5c76f0eea30ac2368773185e14dc0cf85df06de0d8c02c80c30f721eec3c887930faa20d4448812102f64b860b18ade82f703a43b8876f18621d942eb836f06b6160c18585cf06a205ec0c98b36983f1dbc3b98c2f0eea30ac3b88c310bd217942ef8c1f0caa194c5d18c1d26fa4dd49b6843b00aa016403a8079144e2b7c0d082510b060c2c9b387b70f1e1f8c0ae815f26d6134c2948537184e29e424792e126dd4df63b78773185e17941b78369058a4ddc9ae53758ede)) (q (ReplayFast.packedGroup 6 0x1f626ecc0570015307e3108c1e9b87040c97f4c6786520d425d1c30b02bd2bde57b8ba31bb20f246ef4b8d8eea1dbc5c6861d18cd2e363ba876f171a31ba0dac61f036936be6c9888a9b531f5446c888e9b2723ec3f44d6f824630ac0af46bb8d76206c464c8e3119133760f58c4299a34a641354cc79ade370c1b4835b056238dc14c807098f31dcc3b786130da92e3e3b9876f06d20d6c15682af0ce6184c28c86d295ef2e8c1e68af691371dd43b8876f11362e3c6514c778bfa1a8263acdc31c6e0da41ad8da898cf188c5cd4c438c1206f25c6c61f1719307e00f8cce980b1dc43b78773194a1dd465185e90bca0ff4639861d003a333a5eec6b3191d2ec63b987710ede32943598c92971f195c5de489b8eea1dbc44d4af7878a37d2544c7750ee619043b78ca1151e2e6c63786230042333a51acdcd251236c244dc6530cb22eea430c6b31ae9212e1f883968f270154005477d8eea1dcc30881f30c7508a63cb87be836b006c667417b82d634920bbc76f0ee631e43b88c7b0eea31dc3c9801302ee2e3c30f817b176206ec32a86051c4105ee0bd876f02ee2e3c3b9877506da0da41ad81b50452378c31d860d046e0abc5ee8071038636b21d0c3a10e6749642f8422982f608a43b9876f18f21dd463b8177171e187c3b8836306b621843be87330bf24a72399c7730ede31e43ba8c7702ee2e3c30f87330efb36fc3b7836306b638bc17782e718851cce3b9876f18f21dd463b8177171e187c114817b10c206d432685fe845308a43b9876f18f21dd463b8177171e187c71242298ede1dcc63c877118f638f43408c7502f606d43ba8c7702ee275431d85f90c1e38c4327872b0e6617c444d877d10961dbc1ad8de306da08dc5ee87750ee605dc32083bd18f231dc5c7861f049e0b0c3c985e50bbe0dbc1b484db09aa0fc40988a89033e28d46d6822908be4bca51ac76f13aa015420b856b074a38120bdc7730ede31e43ba8c7702ee2e3c30f879300261dc463d8c05037a1a0c30486051c4d05de3c9801300b21dbc3b98c790ee231ec3ba8c770eca05dc633853308d218740bd8bb1035606bc60283970d060c1415f86f111aa1e3c412827d116e389c6d78638916f1dcc3b885e50bbe1a8c352867709a505ee1258655116d05de3c980590ede1dc463d877518ee2bdc00c8037146a0684128846d01861edc3c7880f02ee30140d58bb10caa05ea0bbc76f15ee00e45448037146a1dcc63c877118f61a0c0bb4af78f26004c3b7877318f21dc463d85df06de0d8c57b8683180a06ac0b18b538bd20dbc1b680850106014c0684af78f26004c02c87730ede31e43b88c7b0bd217941b7836d06d22d4c51a80d100a630bc57b80830b060c2c0d58c05057e32fc06c8c1e997f06749884c2f86de177c1b1816296a71e4c00985df06de0d8c0588b530356058c0424b538ede17941b78369180a307c0bbc76f0bbe0dbc1b1817701b2058c57b41778ee61dbc63c8537057e1dc463d83050eea31dc236825103421e4c02c87650bae0dbc1ad827f104a1e3c3db87d3106202fc08f8351010e03a40bb819716a51e4e1b6836304421dbc3b98c790eea31dc3c9861d18ce187c5c78c1d146a1dc463d85df06de0d8c5d886551a02016c6174c1d8bd20dbc1b6803701a51e4e3b785df06de0d8c3c98c1d185f059c57b4793985e364c6f1876f0ee631e43b88c7b0eea17a42f285df06de0db41b48b8f0c821e4c3408c7509b60fc40698131146a2a2400d8cbf19a230b43958cdc8f27364c3ba87730ede1e4c63c4c2f9b261dbc3b98c790eea177c1b783630cfe059c57b8c1d0f272e3c32082c30ede0dbc2f283690f2628d46638019185d331e3ba876f18ee11b4127876503ca1fec3c888b90ccd1e4e3ba876f18ee093c3b98c790eca17a41b7836d01a6006401a81e515121ff429b879311b61bc260ec76f198e30146c9877118f61dd463b85e906de0db40d581b103fa2ec40698c1d1469378e30287750ee618440f6863a998f364c30287730ede31e43b88c7b0eea0da41ad82710d06331c71986a31b8617ec339863b1c6e07b46d4cde31b51331e3b7877118f61dd463b836d06c6331a6d7c36906b618443068daf1c92378e157829700e1364e1b1836d0ede1dd463b877118f63884663c65504422ec2661d3490705226644c85f0995714a437848618cee38343b78d510d22218463a84af1bbd30be00d8c1e98571f8c47787d298431e4c45d4c1f82622a2260ec14d042a195402d80851a01306e3ba87730c7600e431c4bf98eea1dcc713864383fa190632185f30c812e8e6638cc30786333a56fc6f107aa236c355c8bd10b11a9635585f70d492b5606e80db15a9289e006800a8ef3027c5f9466986da0da40ff834d801e002a038c7750ee61dc43b787650bca177c6188c2b185e0d3460d84690a6618743bc8c1f00e22e8c12586550cd222e43c88857144e2b7c1ea4a2797f201643b78cab14f20d3460d85e906de0db400c801d01a6289a5fcc76f0eea30ac1a68c1b08d21dcc617861d0ee230c40388ba30caa1d9412588b78cd222dc3c7880f02f70c2410d40718ede1dd46158773185e0d3460d861d0ee230c4038868317f205ec60e86531c422dee3ba8773036a308256fc37909b505ee3b78773185e32ac53c82c5033e0d3460d85330eea30ac2348d9316f6) (q (ReplayFast.packedGroup 6 0xbc2998c6f0a52323c2e087d3020a2a3c15f88310fd61dc4651830b033a03e43b28ce90202040c5b1807106520d440c2824d01722e6c01c8cb2805f1dbc3ba877319421f4c0828a8f057e1dc4651868304e223543db819d01f21d942f2836f06d21bb43788131025a006401780fd001605740bf8a390afe342405e80c28aff03e4122c4671a3205da05ec0190eea1dbc1b6835b049a09145cd8bef007231bc2358cdd017a021c11a417f806600d45c6415d86de0da43b787750ee632843e98105151e17940ae812d057e1dc465186830eca235437688310fd60c2c0ce80f90bd20db40a780b7191e04040818b6300e20ca40be8351010e02d42bf40b7911a1fac3b8876f0eea328c2c1819d01f21dcc65087650bd20dbc1b686b300e203fc5b185a70b9e05fc04380b70aff033c51c40fd8ede1dcc3ba80fd194105763b787730eea328415f877119461a0c3b288d50dda1bc43e98105151e09c42f2836f06d205740988d5d005e15fa07ec0fd01f6323c3598070805f00bc0168b8c8aff1dc43b986a506de0da42f2813100321ab444688550ede1dd46518583033a32843b285d70afe0de430384cb1a9a16a41c28c6f171a00cc51c846b0b9e0f44272839d0a36323a2d4c76f0eea05dc1cb805d006a28e22bfc609116d057607c8ce4820b0afc0ce853701b2047a07cc7710ede1dd465187731942016407c8a8f033e14dc162815d180e04146178ad4820b1dc43b7877519461dcc650815d180e1a0c0828b6301f22a3c162853700b21d941b4835b01d203ac03882b10d5a1bb446a878f0fc60a7c6178b06853f067c2c180d91745090e09a934e843735846ae415d82ba378c1b48363050a05743ba876f043617a412185e50db60fec30b81d703b221845cd810516c61dcc65080f9151e0b1429b819f0ee2328c3b2836906b619fc303829f05621ab433986d30dda1a841d588d7070a32043c881770b52116c447857e853f057430b81c10ede1dcc3ba8ca101f22a3c1628537033e03a414f8a390036093409081e30fae2e0e45e87fc853f17a41b7836d01a20a7c949810907751b6e430821b0486004c07c83dd00764ad406286070436004c2f485d7037601a45c186db0bf2115c20a46db82ba0db41ad86da90c3086c121801302ba03e42f485e506da0d6c1fe83f30076185c06286db8476075a184c19f1add090e00980f900822a2210dc0130ede1dd40828b6302ba03e454785df06de0da41b182851bc618240f581ab0cfe2eec10d824300e203ac184880f0db62184086800902c610cc04146db8ee61dbc36d48618ede1dcc3ba8ca10bca175c6ba851f17b9203e3b98771099619dc35043098ede1dd40828b6301f22a3c03880eb02ba1dcc65087710bca175c2fd86170c2a1a84265851b191e044c43042438ede1dd40ae836306b607345f7820105da317a10dc7710ede1dd46518bbb0612004c0828b6302ba1dcc65080f9151e0b1429b819f00b21d942f485e506d20d6c1fe8c6f15ee185c1db83b91b3207345f7832d04860d4441888330f1e1e4440788d704361bb444d86ad02ee0ac47088109001536663b8876f0eea328c184810516c605743b98ca101f22a3c1628537033e1d9403881db01d60ca414f8a39049200741a881211066319e46c87d4853f17a41b7836d01420342082c79906d20d6c14f8c67056204146154c6786b6175c1b7829f02ba0aac0c9429f80e21e6414f8c2b8026002a56acb070b0603645d18c2b023d20a64198350853f1dbc3b987751942175c1b7835b053e1acc647810703251e661b7805326710a7e2eb836f06b6064c074815d03821dbc3b98775194203e454782c50a6e1dc465187650bbe0dbc1b1835b15aa058c33f8b070dda160c18588d311aa1e643c7882911da0a7c39b83210e0a20ae1788c5e82bb1dd43b787731942004c4158055001605745b18105020e01c464786d70d6636646d88dcd185a4d1472982e918bd05763b8876f0eea328c1b1882b0026015400585df06de058c583830b01f22a3c56a867f01d21dcc65082c50a6e067c3b2836d06d20d6c0ae878f0fa620c446a81210de21bb400c861b0d5a07fc1578b9b00e20784633415d8ee21dbc3ba8ca306c620ac00980550016177c1b78163160e0c2c2c180f9151e2b5433f80d5033e01643b285d70fc623b40ae8737026a1c1463cc56d192d2b563b8876f0eea328c3b98ca10bca177c1b7836906c6035414284d502c6301c6438ad50d063572415c0130ede1dd407c8a8f06d20d8c6b98055001638dc14287750ee61dc43b785e50bae0da41ad860910560ab4350807101de323c247851d18f2147a71bc7750ee61dc43b78c071c6e182441586a29c6f1dc43b7877519461dcc65086830bbe0dbc1b18d5d01b2058c583482b8eea1dbc2f285d706d20d6c3398677056a147c415457f8afe173a717c19f0246030c70fc7d511b21ee2415cc8f01de01c207cce211c5e03a43ba876f0ee2328c3b98ca10eca03e461780fd01f603545b18b07191e01c436b85290d660aec1948d991c3e373409a81332562317c376934511be0a7c3cb882a9c5f38bc3c94e3391f620a2717c5e506de0da400681309c430dbc1b485e50259384602a8d198eea1dbc2f485df06de0db41b1840700ae100c64b80cf02ca4ce46408a39160e2d8c04781351a31381646e8df9912a) (ReplayFast.packedGroup 6 0xda41ad819316c6028c64b813502fa2a3c075807101723674326932d0e3902e63b8876f0eea328c1b1835b0e0a1c3441540a3805e03a43b787750bca0dbc1b4810101721dbc3ba835b0bae00bc074836f03262d8c3b885e50bbe03b40758c8f00e2028c0ae8c87091a15b428f864d0d921c7a051c76f0eea02e405180fd190e057606d8d3881731dbc3ba835b0bae00bc074836f03262d8c1b1816f0266317c0ae8c8702fa2a3c06d80b90e0a0bca0bec02f01d238820aec76f0eea0d6c2eb802f01d20dbc0c98b630266317c05185e506d203f4080c12d151d03f63b7877506b6175c01780e906de064c5b1877119461dcc65087650bca177c29b82c501da03ac6478071091a147c2b686ad0da21b2438285ff01fa19fc30584d081fb0c2c2c1873726c61bb205cc7710ede1dd4651830b0b06067407c877319421d942f4836f06da1a04297873711da23c447a878f0f221e543e9888d10f21f9c2e784c1174610740bb83ff1902118422e8a3918de034c60e803500322e6c54782c3024502d624684d281470d8c1ad864d05e500be05a80a3001e00bc3c788770ee21dbc3ba8ca30b0603e43b98ca10bd2177c1b68363017210ec1bc83850c16321c340852f0982036c5478039017b08840dd40b982ee03e41b68363017a02e468040bd81f21dd43b7836d06c6018407e40b98442226a05ac0a3001e00bc3c788ed10ee1dc43b7877519460c2c2c180f90ee632843b285e90bbe31bc29980b5190e1a0439d80b7087605dc1bd889b1bd6130435281ab017102de3058398816b00bc3c788ed104a1dc43b7877519460c2c2c1877319421d9405a80b9016e301c34182bf0e6e02f413e40fd84422eea05ec7050ede1dd41b1835b05e20b9c62f40b981f21dd43b7877319422e343208cfd029e362205bc02f0f1e23b43b8876f0eea328c185858301f21d942f485df03564ad433f87370e76226c0bb843b09961c143b8876f0eea328c2ef85d706c60d6c1778c5f0e1a31e205ac02f0f1e20943b8876f0eea328c1858773194202d460380b70cfe4ad205bc76f0eea1dc4651802f0f1e1dcc650830b104a02d460380b716f606ac5c68d50816f1dc43b7877519460c2c017878f11da160c3b2873b033a1f8c5d18219177502d634182bf04fd028e017878f0ee21dbc3ba8ca30ee6328405e867f0d06301c05c80b701f21dbc3ba85e906da0dbc0698a390ee2328c2c1819d005e1e3c3f180bd0cfe1dcc6508683180e02e45d1805d02ee02d464385e501464c2205cc7750ede02d464385e906da0dbc07c80d31472217c3b88ca30b0617942ef8369017204c426d8a8f06f20e140bb805d08ce03f421540bd8eea1dbc017878f016a321c2f4836d06de03e40698a3911da1f8c3b88ca30616160c3b285e506d21cec05e8131151e036460380b901460ff41c2817700ba03f644d8cb30356006c5cd40b98ede1dd41b783690bca04c454780d9180e17a41b680f901a628e46378a89017206ac02d8bba817b1dbc3ba85e906da0dbc07c80d314721dc46518583033a177c5d1805d02ee10ec1c280b798de1dbc3ba85e906da0dbc07c80d3147217941b481311972007454740b58ede1dd42f4836d06de03e40698a3910ee1f8c3b88ca30b0606743b98ca10bbe1a0429780b71746130402e8379016902de3ba876f0bca0dbc1b480db016d02e63b787750bd20db41b780f901a628e42f283691966007405bc131151d028e3b787750bd20db41b780f901a628e4017878f10be1dc4651858301460de41c2817700ba119c21340a39bc61dbc3ba85e906da0dbc07c80d3147217942ef83f50146017405ac43b02ed028e2f285df06de0da4674813109a6136c06a8511171e0442017c7710ede1dd4651830b033a03e43b98ca10eca17a42f285df06de0db43e988d5005e301c0518a8f0a6e0b14090811f0032036c0698c871472006c00e8b9b18de06ac5dd805b016e0ff405a84da816f09241bc838502ee119c40840b58cfe186c37840a38bca0dbc1b4812d11aa03e43b787730eea32843b285e906de0db405a8c8f0a52028c51c80d302fe00cc01a8b9b0c820b0c67e8d510dde053c05b40a38ede1dcc3ba8ca1016a323c0178c070172028c16180bd1735028e3b78775005e301c05a8c8f106206743b8876f0eea328c185876511aa02e41a8888d0bca0dbc1b48131001e0da43b787730eea3284294876506c6028c00580fd050a19fc37640a38ede1dcc3ba8ca10a521dc46518583033a03e43b280a316c6169c12285ce81471dd43b785d706de03fc0388321064e317c5f780a3066d02f61b783690bca04c400c876f0ee61dd46508529111a1edc3b88ca30b0606743b2803918de11ac2e780c10b4e021c99c8b62816b1dbc3ba88310ee2328c185819d0ee632843b2810102062d8c03882bb06520d443b78775005e301c3f5819d01f21dcc65085e90bca0dbc1b68369026202d405c8a390066033c0bf8641010e354467e814f02f902e63ba876f049a09245cd81ab177502d63ba876f006a00e451c824d173500be41887eb0fa61dc43b7877519460c2c0ce80f90ee632843b285e906de0db415f8105151e00bc2e085290a66323c6378e210202040c5b1807106520d440c28087019e28e405c87750ede17941b4834b049a02d45cd818500722d8c08092fe81731dbc3ba87731942)))) (q (q (ReplayFast.packedGroup 6 0x17942eb836d01d2048400e8a3b01a60344035807300162c2406a83070a3602e43bc811280630dbc2ef836302c600c207fc1b5173d00c63b7877102b630243b98ca5005e0dbc2f485e506da0da407f803102620ff45488c73180a187457b8a3b1aa2060466781b301a2008408c8053173e35b406a81b1001500c607f876f0ee2056c6048b09033a19fc3b98ca5005e1d942f485e506d20d6c00c82e1058a14dc0bd861d0c3e31cc5cf83f3006200dc0d98a3b00b2094423680c30f6a1ef43dd88fb112a22f440988dd0fae1bb409086ad01d21394005879916ca03b40758c931862491c15a81cd190607045f9808f065a08ba272c009035601ea0bdc7710ede1dcc65282e10a6e0b1400c80ff1612067433f876506de175c1ad8d5103021bc406d88dd191622543ec812101d21394006817b001612440c98d89193a04d45b2417b8ee21dbc3cc805316ca05ec6c444e58ee21dbc1a7c24316110b8600c80ff0ee21dbc584819d0cfe1dcc652802f0eca0dbc2f485e506d22a4409682e107e600d401c81b314762e7c02c825108da187c16180c303021ef428888951926237465542e186de0da42f2876f0ee22a44096801901fe2c2433f8773194a00bc3b28c730c3a14cc0c080d505c22e7c12782c30de2236c45e87fd03c90b863b78771152200b40058055048506063b8876f0bca177c269882b191503fe3b7877102b63024584819d0cfe1dcc652802f0eca0dbc2f2836906f21f8c1708c7308d218742998d511c1a13c400c86db07aa0d241a782bb05860b14429885b10ae30c45cf8a9111f6225446c8033025a1fa446e87b9147603a408180ff0dd2030c6498b65029e13940c044f1805e1dc43b78773194a18741b785e90bca0db41b48131199e2a44010801d173e28ec0d580d3036210cc5a942e186f21dbc3b8815b18122c2433f8773194a00bc3b2836f0bd217941b482e102620fec54881b3058a14dc02c8015086631ec5a984650b0206ac5cf861f0de22354477885f084d0b863b8876f0ee6329417084df85860b145cf803915210b861ee80190fc619fc3b8876f0ee6329401787650bca175c3758a910a6e137c30f8b9f006e28ec128846d0faa1bb4356851b192613c463d83851916036c6a682e11a9113c60ce858100ba030c3df87bb107622f444b87d70b9e13c409047d5805e11b412887710ede1dcc6528537033a235c46e88d9112a1ee43ec80c30246017406d8c7b070a322a26fc7710ede1dcc65286eb152214dc1ee80190fc6067433f802f0eca17942eb8d511c1a1bc406d88d711ba322c46c8895070a223c3ec8c7b024211942c080e909be147464946eb87ba00643f1819d0c1219fc3b8876f0ee632940178765006a00e451d8b9f04a211b430f8e0d1bea0b8471586eb0ce6235c35088d9070a1ee463d805d01850b863b8876f0bca175c35684e90a36324a0adc7710ede2c24304867f0ee63294017876506de17941b48271057e22dc1bc815b152204c400c86db05c231ca36dc4690c3a14cc56f42e18c1222dc1b783690bca04c400880391885056e30487730ee209c435186730cea22dc3f186a506061dbc65282bf033a27b401787650a6e03646a88d411aca1874639838518f6160436d8d5501d2198c323811f0be21f643ea889d112a236446688370fca23941a8815b05c21c4242ac2b1102120c606d8163161120ae6a88ddf095e3832412c7730ee21dbc2f285d70a3a028c61886d70d9120463648c3088571dc43b7836f0bbe175c1b1835b00ae101c176819502ca3194391842b1611203e33986010c1a17fa3f6cc1f18e51fae288810e820304040bb47e780220f741cb47e38c0e203a364c7710ede2ec43648c928f6f067c1628537023e38143784797912a1f9a3cac6730bfd1e461dd83b50c1e0ff23c7c7750ee6183c31d473b87ba010236dc02f0ee21dbc2f285d706de0da41ad851f198e04b4158865300e22ec46498a910d9303bc6ba41b383660e461b1835b05d90c9e30385fe82ff05fc5828aed02822ab20bfc17f169204d462c424399fa36240a78d508367177c1b1836f02ca0c9c3b987710bd2175c1b682430d9215b433b86090d461a84248800b001e06cc1c880d301f11b263b8876f0cea193438f45a98056034a1c8c5e90bbe10ec1c8880e8487090c3b8876f0cea1c82121c5df06c60dbc0b2876f0bd20db42d4833718b21b240679339145a2d2409a8ced00b6088412146c9864e1dcc3b885e90bbe114420984190bea17e42fe83b70d4215fe1c2843a866f0cdc175857e8b531dc43b78b09160a2bb438683370aff0b946e845298f2e1fb2215c76f02fe0cde6ce82e71af90c9e02b832684871dc43b78bbd16322ee41218baa864f177c1b1836f02ca17a41b6835b019e26c407c8407080608ec71885df06c60dbc0b2802f0ee21dbc1938b090caa2afa193c36f267217a41b680cf005e1dc43b783270caa28ec5f98c8300b6024467043278ede2c645dc81351b1d03e60bb889b01f109f61ee803e848b00bc3b9876f18c6187c5c4417f827604cc5b0417d85d6084207cc76f06da0d8c680822101f228140308a1881f3017402f8abe805f1dd43b785df06de0d8c07c802f02ce2c1a0aec3dd0079040644d8d0081fb028c0ea40b985760c9c1a840a386d20d6c1568615056100be01780e90eea1dc43b785d706de) (ReplayFast.packedGroup 6 0x2c401a80310ee6329401785df185e2c2406d8c8b09b60f6c0da80fe82f31dbc3b8836f06d217940988a9100621dcc652802f003a0b8466c8427197104063b7877106de0da42f28131152200d4018802f0bbe0d8c0b383d51612036c06c8c8b1812136c305810100b601745de8c7b03560e145cf878f0fd904061bc87710ede1dcc652802f19660b8400d8c73173e0e1408040358ee21dbc1b785e90bca0db401a80d114760b0c0bc83fa85870b0c3b787710bd20db41b7803501a228ec3b98ca5005e31cc30e842b1a4a333c0598cfc88571dbc3b885e906da0dbc01a80d1147605e66f1817887ab339465c80b31a210b0e3b8876f06de175c1ad82c3032a2d92184c43300aa01f2161c7710ede30bc58480590bd20db41b7803501a228ec3b98ca5005e17941b481311522004c161837905c231cc1fd86030612006c5cf862b036a34446a4808d011e4b446f18d3c861300d466a42e18a6e11b412881a10c3a007406183d50f7e20ec42e42c38ede1dc41b783690bca04c454880310bd2177c1fa84db18e6322c00e80db197106d63b8876f1612036c06c8c8b18120e140d58084806b1dbc3b8802f0ee6329401a861d18e6187c5cf8037147607ac0bc415b9612036460440358ee21dbc3b98ca502b6137c0ad81b3036a0fc401a876f0ee2006416188c1107620040f281fd173d0b0e01787650ccd00d600c80310ee21dbc3b98ca5005e0dbc2f485e50bbe0db42e485c708da119451d8c7b019e00dc01a807500e601645cf8a91177a2c2416183070612036c17041b582b606cc01787710ede1d941b785e90bca0db41f981b50cce11b42328a3b18f610cc06741b582b606cc00c87710ede1dcc65288bb118222f441d8801036a2a4401c8b9f049f0b0c0f241b58fae236c6548df50ee21dbc3b98ca50eca17942eb82c50a6e1bbc09086ad09e603a40da41b3805e1dc43b7824f04a22e7c01b8a3a82b7006401887710ede1dcc652802f0eca31cc234853302b62a440d98e271aa2109c1ea885b112a22fc333924904a22e7c0198a3a884f00c43b8876f0bca177c1bc84bb05c106ce3b7877102b62a443b987750c8207cc0198a3b02f317a42eb836d06b606ca0adc7730eea190c3b8876f0ee632943b282c518e614cc00c815b01d2067c090802f08d21f6c41d885d07a6225c2f485d71a4a05e42e7843f08ae320a0bcc02f0ee21dbc639846900321dcc652853301d2067c16281210fb620ec42e83d506f21d943ec889511ba1bc401885e50bbe12d4170415b8ee21dbc639801900620dbc2eb835b032e2d947108a9102b6389c6928d6d02f2066c3b8876f0ee63294299802f0c3a11a401887650bca177c2eb82c501da324c29086ad0dde235c46d88dd11b222f444a888f10b21f642e783d5024612e41bc82e189b6322a0d9c457047a1dc43b78c8317e602446954105912a1ef205fc25108da02fa035c19702f22d92018c0310c36182433f87710ede1dcc65287750eca0dbc2f285df0bae0da41b1835b00d600643be810503660f9c1708167161206742138a91058a14dc37888dd112a1f6409080e90856307431d860d0a420ad4408442b83fa00ea213c7710ede0d8c2ef836f05c2059c584819d006201ac0d983f1020a006430d86090ee632942f28369025a306c01a80390bf217ec51d8b9f0d420b0c26980d50016109c02e842b18f5109e017846d04a2030c3de88950ffe0792170c03100d606cc00c861b0ee21dbc017876500b20b84548803514760684128846d01861ef444a88bf0ccd0b8602c806b003200c430d867f0ee21dbc3b98ca5005e1d940cf82c50a6e1bc446b88d90f720b849b48a3a85c31dc43b78773194a14dc162806b0032067c33f80310c361d9437888dd112a1f6409080e903660f9c304877506de17942eb835b018a00dc0cb863b16ca183407681b58a42324a0d9c03100d6056e3b987750c850416007806b8062186c33f87710ede1dcc652876506de17a42f2836902622a44035815b01d21edc08283f50366004c0bdc76f0ee22a441b785e50bbe0d8c0b18b0901b6322c26980d50a22002c3cc810e820b1dc43b78773194a0dbc1b485e502622a4429b82c50cfe00c430d87650de2237444a87d9033e056c074812100d62354477885f0bd2177c1b6836306f205ec1c28c7b036a059c0698b091476041400d805d18122e7c080c1ab020106d601784650ee21dbc1b785df06c601640b18b090b02109a0bdc7710ede1d9433f80310c360dbc1b485e502622a443b98ca502b603a43db85df06c620c4645415b80d61dc43b78773194a19fc1b783690bca04c454882c50062186c3b285370de2235c46c88b90c1205ec1ed878f02b60eac641802f08be182445b80310c361dc43b7876503562ef4125866682b700c40bd860f0ede1dc41b783690bca04c4548877302b505ee03587710ede0dbc1b485e502622a442f483f50fc605ea0c0c7730ede1834369417b8bca175c28e87730ede20940adc0b90ce61b4a05cc7710ede0da41ad885480d71dc43b78773194a19fc1b783690bca04c454882c50062186c3b285370de2237444a87d911ae236441986090eea175c1ad8c730c8218e42fd860d0c1e184435181ab03622ef41578c751862226c63d806b0a421b22035c7710ede30c4017824b0ee632945488537058a067c3b2836f0bd2)) (q (ReplayFast.packedGroup 6 0xf1c1c547f998261874605477d9c8217942eb85210ef901c6720861b0bf617cc3b987710ede17942eb802f18c601c430e86e10d6630ec71e8c510d921a84247851a8fdb2fa45b4861f17cd1fa627987da8fcb1dd43b98c5b0d6249fa3c7c49701aa028c36b45a9866e16a4723864b0c2637f41ba878f050e49fc6e3478f8b52184c6fe8e470ede1dcc36b84dd06ea192c0b285f90bbe175c6c7878f0a2615b470c84190ab2122c21e92c88b530db41ad82370fb2186c30c8d2b02ca17e41b785e90bbe175c1b6835b08a2106420a80ab015e15b40c992e50a22002c1da806f0b511f663ec86111c491f8e143927e8fb31f643068e248fb30cdc712860f1c8e1f646d647db86ea497a3ecc64b1c8237f41ba92951b8d1f563b9876f17a62f3c5df86b11c811efe44f848a8f6b1dd43b987b51852305c30f8c188f7b21cc24547bba4c20dd492847b7946a0a5c14d8d6a8f6b1dd43b98b7716f218745b947b1a54e07223ccc7730ede2e345ce478f9b5a35cc6e382e70eff0a5493f443f8ee61dbc21f477d9bfa35cc6e384f305ce0a64606443f887e1df435886af17851df63b78773087e01c43598bea8ef33044609861f16e11d1645185f08dd71ad438a46e9993e2e643118c6c8d9305942f485e507e64b2c1fd468f8e1e1c3401846678b9231fc3858c7c8c8717cc00a83968b931dc43b78c4518961c2462445c78e561b8463041658ee217e43b785fb02ca1c742b580550e3e0b6c0228e310a663864324821106ee49420b2c5c90b8e0d8c1b78055010e0d6c17993390c86101c2ef836306de05946c783370a662ae45888135174d190e1b1836f010e0db42f480cf06b60bcc2ef836306de059419b8d050a662e9455c805d1429172602b8d2a8b8f0d8c02a836d044114ce68282191c6114be5d3870b176d147650f8a33012a2832278cdad03d63352272c5f124b20e9226fcb1f145d12e60b5809d00061dfc3d844b5833a036c160812289270074124805b1c5d1246347869b0bfd11a612e80ce887f2f145f88be887f3493410643f787ee178c1fc442b863a1d1a213c4770b0e17b21eac76d0ccd0f4e23f80ce8717091c332434f8d3e163c3a242c38ee20b4c34a86fe82cf06940b3424384ba088210dc30b0e71040e0088603109502e608182cb017106d629d85b508e217b20d9c5cf1b5e06120c0c1410e1a099c88e417b8a5a0dec1e84179834201742c0815e82c70674183805b02bd056e00192dd0289040616285370b9e36a408f40ff80aa104a05cc53f025900c63b8876f185e00c458440358cf21c7a018c03500621dc43b785e50bbe0da41b184db191602e406f83d481731dc43b780310bca00d42ef84db19161dcc652836906c6109c6ae4035806a005c02b80b9001503e63fc81c88173040407c80310ee21dbc3b98ca506de17941b4836301fe35741f88131152202e4215410181f21dc43b7836f0bca0da407f83f102622a4405c8c8b01b630bc58440b9806217942ef84d50926123c06a8181017103fe07c860300621dc43b787750ee60dbc2f285df06d20e6431c84d50c1a123c06a80b9025a2a4207cc035010e1dc43b78773194a00bc1b785e90bca177c1b1810101f2322c29780ff0c3a187c6398b9f07f600dc01c8019036628ec54881a108da030416287bb117a1f5c418812281ff1dbc3b880f919161dcc652803102f2389a07cc0ff01f2040401a808700621dc43b78773194a00bc2f485e50bbe187430f8c73173e0fec1c2838b006e00640d98c7b001628ec23281a101821efc41d889709aa123c2488c93193a15cc99d40f9820200d404387710ede1dcc652802f06de17a42f285df06c6014c0b28b09033a056c30e861f18e62e7c1fd8037003206cc01c8a3b152211b4162853701821eec45e87d70246036c06c8c8b18120e140d580f882b71dc43b785df006a014c1b1836f02ca0d3a080c101005e1dc43b78773194a31cc30e80fe82030f7401887710ede0dbc2f285df06d20d8c09882c302c60a140ad8a9081ff00c471387710ede0da41b18d51050a36fc13d8c0880d7184c0da4035806a00c43b8876f0ee63294017836f0bd20db41b4836300d628ec06880cf001e03fc639861d17f2086c305839700ea0a140df40ff80621dc43b78773194a00bc1ee83e7006e086c5cf861f1c4d01ae01a80310ee21dbc3b98ca5005e0dbc2f285df06c603fc007806b02ce2c2408083dd07ce136c10d8c8b1c4e357468480df0c3e016c6048b9f03562ef2080c7710ede0d8c2ef836f01fe003c0358167161200bc0588773194a31cc01f861d03fa090a035c019005e11b412881a1006a0e743b8876f0ee6329402c80c30f7e1eec41d88bd112e21743eb806b18e6187429983d280d7006401a80310ee21dbc3b98ca5005e1d941b785e50bbe175c1ad83dd07ce136c645852f0202086c6978e271bd6187c25b8b9f0b9e00e4548817b058a01ac090421b8ee21dbc3b98ca5006217942ef84db191605e61b48363084d04066ae8d45043612b430981b51a9903fe01a80310ee21dbc3b98ca50bca177c1b4836302020164009817918e603fc6ae82c307b6136c215cc8b084f1a141eac28518110b0e0188d5d0ee21dbc3b98ca50bca177c1b483630436184c1428c090d0a322c26a81b58cf649ba07fc7710ede01640bc8c7306de0da42f281311522) (q (ReplayFast.packedGroup 6 0x230a3f8c8e1114917c645085f08b9f225c2e747e59122173a3ecc88f0b9d1f5644685ce8f17222c2e74351906e0d42001c78b00051ef63b4859f0e1215d43ec448786ee121a245c3770915060e0cd81828183068406043a986ea0ea20c2c19b03090d3e3b8834e8f6b1dcc98e442b8ee210aa234c1a908d10f4e0d483d28613005418440b7802e02da3d9c30f266902fe0d080be8f1f1504999477d8ee24c12069c1a901a503360d480cc819706a406540d183520342067c1a9019d05860d28160832f068c0cb41938346064a337c7750cdd19b63ba866c8cd71dd43354131834e04c2095c1a7025504b60d3812c8e931dc43a447038ee61c0a3b1c76f0ec51c063b987008dff1dcc37f46fd8ee61bf20c8c1a3032106560d181948ec31dbc3b0475f8ede1d7a3aec76f0eb91d1e3b887468e871dc43a147418ee21d0205cc1a701711de618c93268dd723643fd46e984de16a410846c986a2173c94b88388cd320bc1a8466786a220ec41c45c984de084c2d4c809103d12e602980c500fd08fe2f8927f1142227444488cd10e62394375848a847308e41ab823e81f30dd407c443f8cee17fa1b7c36f1b590e9601687730ede1b5414383a4878f035415843a58be2228493f88890d1e1ef21c8c3750e6500d63b8876f00690e2e2e4868f0ee21dbc333436fa54a371a145c6471c6108d692b881a82cb1a1c64840fda4ba0e92051c8890f65024e27983a880e317a42f2838707e500b61b6836906c60d6c0388087005a183c30b8613047a0e4415783c72542204c1768337177d00b61b1835b25420bbc0388087012603f40e88615051605941b785e506d24ce4723877d01aa0434016800a812703f40ee8071010e17a42eb836d06c60d6c11a92a105de0e2c30d83910146115c409843f1b5a024c0e3443f8ee21dbc5e38be317c22f0438585a91b690e4607e828b01aa19a2117c04d097103f6038808706da0d6c117861104760e4407e884b105503f61b6835b00e2021c117823b01fa0a2a1c8c22f0c2238941b1835b25420bbc11786170bae17a4038808708ae18543b9836f26720cdc1228e471c8237f46e3864b06ea1f944128095168a187c585422f851601c4043836d06d20d6c11a822f25420e2c30786130ffa204c15786e887170d8c1ad82ef00e2204c2eb85e9010e115c1b682350ee61dbc19b8bc7179e2f4c712838b0d6249da1c5c071102636b40e580938fe2238c4028e4706c60d6c179836f010e4ce419b881306da0d6c04382350ee21dbc5e88bd3163a1c1c0498212845f0db41ad8071010e08d41b483630716204c11786131b620abc6e68c2d05de1f54729422f86da0d6c0388087046a204c117861b051605942fc85e90bae115c30c84190f1e1b221c5c36d06b601c4043823506d21ab4157838b102608bc1d7843e87174a8419b8071010e186c35692a107221de41ad8369055e0db411a8773048a1b2411787b516fa2154358838b0c4230da3bcc6ad06b60da4157828b0bf617e43ba87730ee21dbc1b180d5078e0bb438f83370ef121561158db481fb035407e484b8c2e184436448358dc21ae2415c22f1c491d3e3b8876f0e9d205645988e68fab0b9c3ea428b80e220ac30b881305161374043835b06da08f43098e411b5a386421f8377009e0a1c934428b80e2021c415861706b60db411e86130c1e05942fd85f90ee21dbc2f285d706d20d8c409828b03fe003c005884b102a147c08482ed0e3e0cdc3ea481580e2185c409808706b60db411e860f106a2052425c36f267120d603880870c2e0d6c1b6823d10261dcc5f4877517ce183c1d68bd70c3a3892145c0711056185c409808706b60db411e860f02ca17ec2fc87710ede177c2eb828b07620ebc1178da708324d1441a428b80e2021c30b835b06da08f4307828b1c4920d638f856c90672044720483181220254507482b8bf617e43b8876f253e01c404385d70bd2115c0b285f90bbe15b420c422f8ee608ba412cb7f0c3e311a334c1650cd1205e6fa8e2b09d2383240ac0870eea1dcc1b785e906da2f7c5f38be91642023c7128a2105161874068803717ad091e92892de845f08bc1238b6d0c3a2d9a409c22b1b5920466fe84e91c3120061ba83a48ffb184c1ad8369055e183c1d78511078e1ed471247f98ee61dbc0178c9b0c3e2e5a3f6c7750ee200bc64a870b18a51e3e3b9876f0f1d1f662ad8753110e225448047b78e2a1e063c088e48f3315643df422f8eea1dcc11745a99ba20a546bb402d805a04c2038c0710f3218542d4479980e21e643db47bb8eea1dcc64686b118451e6630b87990ede17ec2fc87710e3a15347208dfd1c32363c1ba84e900a221c23dbc5a900e11e663b785fb0bf21dc43a7c56b0e391ba621f8e2a8b5330b46d643c78f6e35a451a82991b410e2e1c587750ee60f1c3858b7d18b6188c61a43c78eea1dcc3b886e887171dcc3b7802f171a1e643108c7085171dd43b987ec848f187c3108bda845f2fb45b5862317b101c6723864b0b52185c19b80711b1e1eec6fe40718b52391c19b864b0c2e37f46e383750fc6371c2d486171bfa0dd430a8e41195a088c19b8e470c9607043ec861b06c60d6c17985e90bca0754038874f0fca091c1178817102a20ec45e88c1106a0a2c0f583fa8517091c3a787730ee21d943fc828b0d620d446308c370e5e) (ReplayFast.packedGroup 6 0x32a659f8b2f01de293a035c5f50e9e0d8c1ad82f30c1601ac2fa874f066d171e02a8a2680d717d43a784831c8e32a40358e310ee61dc430486051c7a171c7124ca99bce38c43b885e90bca18243028e3d07e632343958c38985701546154ca580aa10cc20a4ca38cae1954620406b9c8201ac70c4ca19c3220cc4394c9d894e0e021d0c6af0741326e173927e9933004c0dd4c97902634aa442c299110931ce639848a992b003c0f580409927003c5c34c7589ba122a456c8ad0cb92e563fd8898970f07ac0dd47f998ea09b2347c1dd179d09165c382450d1e1fe25c3c7750ee61dc45ca868f0e123174630861f170d2e563b887ed1926187c5ca870b1701324e3b9877119321c2c62a4c91a4e20e02647c8d70751323671283c31bf900d61b1835b05da00d2272c3c309c91ade37086b68e9f19f43a74c8b909e2002643c41b06fd320e2568872990301343c34b9997320e0263fd34907012cce9b087d494eb29d40768b32914b011c452488f808e223a63ec2e718f7012c3744c798c9617c263ad299091131ce2a682db0e4131c60f581d698df012c1074c6d85ce1ba2632c3c31641317e9bc880096432004590884898b70f0c9a54c59859a1c02628c005019e033413080409897005c1cb4c4986320882623c2590cdd30ee11c823b04aa076261bc341032900e601c82d5026130c62a08539076530be30384cd07b200541cc4c29815e02a444fc25701a51f8e111889e8403088c10087e2983f09c410a81b6983b0b1c1584c1b86760ac260cc73726c22d2a5cec60503fa0f9c5ce81bb076e097c5824c1783b2088c14385c898270a5c0e44c1181aa43323f1c7e303b5303626e8c0b894e1282604c4dd094e1272476c21511d9301e1af83650509301612d822097f30a641374bf389760e0a5f8d2cd0fbe051a5f7c193015d2fb6189825306e12fae79084bb1ef92fa667c8cf706e12f9e6c28d8306e122d645a83d497c712b434648a783ba229a5f0c29704d52f7e00b860b1772098c1cb847926552f7628d810e97b712b48314bd98a8a04b25ebc25f0cdd2f3e13881bc978f0a5c584c1c903ba2c240de4bbd8c222ef25e1cfbd078a39ca5e0cfe1078a39d25dfc4e9074d2ef60f681d68eab4c843aa4bbb859e07fa5dcc0170c1619c4131825f03752ede0fd8bb18502310a5d1c54d09112e7e23d846880cb08640324b9d8c0a07f41f3863c9737121c5ccc3bd09ba0ee25cbc5f3076d2e3e30783b6951f0fc45474b8d908a0e0a042d2bd04d90206042800501012e26393871d06221d225bfc2cd0dfd2df640382108b53084415bc5a904d90ace15b835505652dee172928696f30f0c1bf4b7785ca4a0a5b8c29924fd2db60ef81c896d7180c1ed839696d3181c265839a8fcb1aac3f24b5396a6128a2b3c5610ace17b25b3c7250e920d4c3b148ad915a22625b2c607072d2d8e8b8822b1fe92d862508b53800e0e6a5a4c67d09492c86938837e83e318440f84b19a57e0dfa0f8c1f105420762584c27104d52c1e23c866e960b11cc3374af7a4fa09ba0f7c1ef03ad2bb689484b1208d2b7e258848695ab19d455fc6010bfd028e051880a8f5b1eb44234ab980220f741cc4aad858a1b22548c3d7076d1c8e30783db076d1c8639185fd0e412a3e0089318945f183c5174a89845628ee14d81ca94734c7c07b4a358456072a519c8390fc928be1ed83b894431ccc1d34a1f8a7a1bfa50cc54d0915285630185fe940b0ef42538398936308ac10748fb87860e9a478c6b90d6e1d9c195887f0ea923be1e483a691db07740dd48e7850e07740ec48e583d606da471c6e10d1521ce43985f091c3202c10748db872e0e6c1de88d9894e0e9c46bd2c5090d235608c88cd81ea1f3496648c58f0e208413548c3895a0e0a45ec28103d2310a45dc27b04d521a63058868917311ec06848b783ce075a459c7fb103122be305801308720e6a453c271036d22960598064914709c413648a1878a0e9a44fc28703b522763d5880a913712c413d8cd1090d225e111820e912b0ef421e83b6912312bc430488f816649cc3d48064864f19d4193488d85ca222e1368211111309c410a81be910f1b84442d2e911921ae2441c30f044121fe449890090f3182c1cd483d8c1620f243bc377000521ce957848690d3005c0df48678ef6495c1d34861890e217e435838290bb19d497647cb84d61f2c07a485b86ee1e22249c46b092504060cf810090b30c0c65f4857833a4bda36dc76b0db512d629884b48f771eec017417b88c605ea39dc0110e7509f6008827c84371da410d48558ee64c521c1c37307051bc63b586f08ddf1dac377415f833a057a3a9c7670ea51d563b387548ea31d9c3a8437d86e60df21c0c37307010dfe1b9837e8ddb1dac37647358ed21cd21d1c37507450e9e1ba83a6818706840614123833e048a08fc19f023d04860cf81208e6f1da439b47398ed21ce2332c76d0cc9212e44a888690772254441482d912a21a2001c82d0005208e41688228fa320b43e847c9905a1f223d6c82d0f591e8e41687a28fc322243f047cf91121f3a3e3c8890f8d1eae44487aa8f4322243d04839917a219a41bc8d910fd20be46c8856905723bc42f482591f6221240fc8b311891f7e45987de8f8b22cc3e24809919a22ba3d4c8cd0f511ff647188a68f3b238c3ce47fb91c2))))) (q (q (q (ReplayFast.packedGroup 6 0xe0252dc1ed0c2218fa478c1a9034e23c2516cd79029e34ea478c00f03d600ea45ac81707050dc63098370915b21d4243489d88360e0a42ac04f0005205e4358488902713ac963481188e61fb612c932a8fa3185c1db47bf88fa19aa3ddc5b903211e0607b83a90eeb1f444284773802a17d42fc83dd0fce0e641dc83b7087211bc3b8c5390edf16d40bb47658c96326a25cc56b082d014e02980c5001a12e403e874f86324cda397c0570c9a105a372c6c516fd1b8e29e87008b9b17142e585cd0e160c9460c45ed81aa144c33d84a08bcb0b5c42a45d7857e1a0c37645558b6e15522b3c5b902160cf40c94555867e1b3c3af45338c9231ba278c31b0e8d12ae2a582d9026112a613280d2884f152c09643718a320eea1b7c21900ca2274637436d8a961c0a1b4ca5b16de036c55743638c0a06e21adc56b0cfa0bde20b800909450bd62c3858d09450a4e041807d04ba0342016c02d17d90a2e0168566847f00b421341b5805a06d210bc02d265d05de01685ec80d700b41b8403585ce0bac822403185ea0d4c17b402f89d20e8a016c02f006219d471e802d050e05dc1bb8e310c924a1493e84f11b8d00b6035802d1c6208fc370828b02ee0ddc017864d0e9e00d432485f1255e4ba446487050bca175c65682170a36328440884a909561eec35b848b0cc2167c478428b805e193401a877325c60dbc5e2402d844600b40ed828a80d701ac145cdad185a00ba11fc02f0c9a00d4720406b82ee0ddc017864d0e9e00d471886490be24abc94287710ede17942eb8de31b7e085c28d881718e601aa10bc177005e1934016836d06b6076c11d805708a231d20bbc02f0c9a1d3c70c4165a57e0e02035c7730ee249f4955826d090e1a140b24031a54600be0358e470ee61dbc3b2836d06c60d6c145836906ee085c01780310a6619cc1778e31195a39046e381770caa1cbc39682e7252a318c5d58dad044201d46f18a2d1c4a0944236927f047e1b8c37282930aaa1b22373c54d0cc710f420c45339c8e085c01885331c6117a620d8337887a105210bc36306b601ac10b82ef0ce60da4723828b0ee61dc47188e3d1b8e1cac1738c6106ee1dcc3b7927f0e8a0a1c41186d704da13743428872842f0da4723828b1c820cdc10b8662866f0cdc3b9877106c60d6c17785e918c1198e1bb86af0f7d17a61b48e470e1208fa1b4c06b1c3219dc71e8e3100d6386433d8e471b8e0b9c1b1835b05de1dcc3b8872b18c20da472086e11c490da61b1835b00d63864177867b0ee20da46f182af06de3052299c72b1c7913c66ac826a87172e4c5af423f86ee0a2c720823f1b8d09e609a8aea84eb011c3c3406b80d638c2122c8ed0419085e2ac8d8e80d701ac01685ff1c8e0d8c1ad82ef0c8e01ac3ba87730ee2371c17382750e5638f43518271042e26fc94042179c8e09d43958e3d1b8e0b9c1b1835b05de085c3b78653048a2eac5d28709080a2e9a122c77300d61dc435182711c8e0b9c323802d0eea06ac31d8e25048a09b4202927d136a4a1213ace471b8e0b9c1b1835b05de085c3238771138609d43c0871284eb1dc472382e717521dcc63089c30eea31740188cad0c8e01ac3b2854d0b3e0e2c620857308ca13c412286630e8a06ac3c686a317fe083471e827504f20cbc37386c889e31dc43ba8c5d006232b4035802d0ee6389431d8de303564b8c6d686a317fe2f441128e3d04ea09e419792f287171dc44e18e470c8e106c456421780d61dd43b885e90bca08546638dc705ce14cc10b801303761fb462e8ca308021014219838b18ae379c2ce88130382378c5c384f11c4a0ff41e68c3890271dc43ba8c5d08be0db41b492e317a2204c64b926b03fe111430d88b48fdb1dd432a8659005e30fc38484050fd9331e035802d0bfd32fe411826c997310f44004cb38866040a655c1dd03793236228841899130dcc3c44c7588320eec2a68c7491f316ac19888f8987b09ec1d24b51954603ac5244a41952e03b45204af595ea2d440998c3c962f2a4c58b813b16213216062803c9907077431348e78ffa232431388e70d7105de655817698d7077c0e34be5802e06ea5dac2eb04252ece3c68210975f0dcc3a24bad8a320aba5c9cc5702662c0a04dc7af013512e600684b8918707cc11b4833a6521f62404c3bd0701177e2568380874b4a1493e826a80e321141c0406b90120ddc2fb85f50ee21dbc30586091c6201ac723871d0a9a379c71e8649257501ae71885df00e2182c2f2806b0c1213440d7860510121dd43b987711bce38f471284ad0e563214644861f172501c630588091c62192403886091bce0ddc6418e3c80e301c4404806b0bee00b43b9876f0bd217942ef836d06b613743698e4107760ee42288d2b0476182c30486051bce134471e8e2507fa12b43708c7110262f92038c80906ee17dc2fa802d0ee61dbc718864900e21b4c01a84dd1b8e0e9472340718eea38c4324806b196620241bb85e50bae146c419889924e231ac5d98653175e01c430186011bce230c71e40718ee62ed43ba8bb31c4a01c430e8bac98d738c43ba85e90bca1954305860507e6379c6468c6a996732cc3028e249967186c404806b0ee217a42f285df0c1618246f384d107e638f464684ad18d120260358e188cb7202432d4cab805e194c01840a386ea1e2204ec0a30139) (ReplayFast.packedGroup 6 0x37f61dc8471077504ae095853f0a8a127204ec09d042537d620b846f083137ae00883949bcf11cc9954de3a59a1f1493e80e7027609b26efc3dd077137462df875e9b9b12b44714ced8b0e02dc23b8cec9b8f10cc20947918ba617543c84b898c9a2e226dfc40b07fe1034670477188de19f417a867d16921dc42514ccf89864c62658c4af09113246006926298470dcc6614c0186ee4ab25d6c60f07b6180c31e4b5983da18f2593c00700f92c3611b80a695ef4b544364ad983520694009807c95870dac1ac823a95370d9c0d18359034e04345d6810e951b003401e4a858346069c6118b5901d62a32541ce031bee2a0632385f094e3012c0278cde94d306a40d180a8948b33241e48e089463179c0d485eb034e00ec021801107e527fe0d481a313e7114405449f18352068c0d2800713e11fbe0d481a3034a011402787ef00a2012c675801313e301f41ff80a88fdf014468a4089878a02223f5c1a3034e03543f541c58de61a8a044c013011106c6633882882cb0dcc0b240f986161cda05ac6010de618fa044c1a90346069404480b514162a6c07c8b0d19c603640d88b26816b02d44f987ee816b338c044801719e606a40d280b513fe071406d8cf113e201c60388820816b28c405a87ef95861fba518ca3111e232c2518cce3148a022400b8cf306e6001c0d181a7158604640e28ce71462043c41084dd1509298e3c2826e948b213493e808919c6003c6588ac3038a27cc518ccf113e3036413440f98352069c0ee801b008632c2044c01719e60dcc00381a9034606940d389f1148a294405a81c501f229c453181d314620aac673808909ba0ee467a84eb19ee19ec25084a714d232444244a69900200140d481a3087a023c0548cde919b10f40544089919a03d404487cd19be21345404a31834e069452281a314a227cc0e28a7119e228c42a6800706ce0d64158810f09ba4a6c67b851119ea0e9c57b884c93e704cc67541c5816a001c2f385d90352068c0d38287021a339c0e281dd0086076465886150c2e342c2908cf509e627cc00d8a82838b001c0d381a3050e043467381c5016a005c67981eb036232c46718119005229a43ce80df199d2a163c3808919be2a0600281a9034602a421e83a308a233d20e2c1a3034e2c340758a5e816b02d467140f9800a06a40d18c00816b06a40d381c5008632c4677801719e6179c1b385e106b22b6451280f914be077c67d8605016a0ad4306863f0de636fa05ac0f9146207140d481a7008632c4677801715b22894679800706ce068c1ac810f016a2a042578cf70bda0aba05ac5e70bc202d2518c1a703462944542813519d503e60e281a9034e010c6588cef002e2b6451280070bce068c2f080db0232339c08784dd1462006c5c580f909a6144467a4a318bce0d9c0d485e106b228c42698b738a260aba512c1a9034e2dcc538801b14492b6600381a3034e2b626dfc4db1a0e12ec54041c599de001c0d181a719c6071456cc287021a339c14a8cf0838b077400281a90346069c56c89f114a20714600c223011a029c66f41c5838a1fbe0078cb0838b00a43f781c495b3077400b80070bce068c2f081a701b6036400781b11962300408c84d319ce043c26e851101f233d2561c01719e606a40d281a713fe291400d8ab31586088c56c8287039a33bc0d881c519c62b343fb80dd00e12b660d381a5148a068c54d8007021a2b640758ce6958706940d18a9b035227fc00280a71586023466f4cc5879a0f0c6624db585960762682c4751a0936c616782c703b136be1b987869b5b15642454da98b16059a1f3c3e7076d369e01d804108fe11a24f9ca0f01d627ca6d0c25108da0f52060c2c50a6e048470f80c09b3b14ec28d4d99811a0cb40c24d8f88ce15e43ec4d89859209540e681fe9b0b0b143764d7d8b7e065a6bbc5590911190e21986429aeb150429c83b8843f087410f806a9ae7121c435c86b070135be19f85b70d9e1d8a6b6c44d08aa35a40bb83d907710d3e18b834e9ad7015c22884149ad30eac6728c4b0b1a02da6b2c6170fa20eec29d83fc9ac3184431e4d5d8c2a4c3a6acc53d0df935563cd80269aa30a940ed4d4d89d6121a6a4c7c9108d35162d784569a8311e46234d3d88e619aa69dc1eb001e18143088bbd037a324c69cc1d906760b1c0164c418c1606f21e9c00f07a60b441658c4103790f4e01d83d3192934be1fe83b89a570d142df81949a4b16243a34d198362075a688c8e5058e3172590c3c51641342630881ed059a07623cac6090f29341612b80a1019d34062a38543016d33f639087270cea1d2267cc5bb067e1d7a676c5ad02ee33a629d8539016d33960da85b5016e14e40bb4ce1802e182c43cc879082e312c2a085af0b0a11c40bb4cdd876e0eec5d5c5ad175533662dc8c3699ab1cac3464b3396661cda668c59502cd333e41f8380998f16440b34cad837e0b3c0dd4ca3879a0dfa650c0b3004d326e00781eb18e5325e8d283c5233131d62c6817698e706ec18981bc98c714640884c6183da18440ec4c5d992607ac620c5f303b1239600788e4987f16ec3b04c398f46211a616c3c506fd306630b81da982b0f245ffc119005100e62a4803897db0f0c1c04bd1863601aa5e2c56b16912eae29d823e975310c41ec8176970f02c40554b6f84b60c3c0354aaf8976)) (q (ReplayFast.packedGroup 6 0x9fc09b834905720b1415e8b3116ba2cb43198b5b08da0b8c0bf82c30d5a1b145ab85a50ea62404449870709831a543a442c3834604cc0d48a1105fe179c1b382c30e022dfc3838b5f0c3619fc39b88f318423682171c5d906b21b043b1413785c604da0afc36b06b208da09bc249026606a40d18a110bd60dac09b825102c504de124813304fe06a40d18a1105fe14bc1c585e70332199c414835111ee319c08282fb169a057c596813716ba179433f86950e0e12f639b8b5e826f092409981a302be2cb429781a91422066413f82ff1052319c1a8810505f62d3417e8b5b0f2e199c43d88f712c604dc1b085e1097a1d2433f869f16aa15f40bc415f83320924099827f05fe20a4633852f01b2057c091417981b605e458c84c0897b092417f81330716068c0d2870716be086c39b86830caa2cb40d58b1685fb17ac1b5863526550bee00e846b02460b760a780c284ff068c3b6876b16b618cc5ae415f8346092409985eb06d6057c3b681638cde2d6a0afc249034604cc4b1852f0352284409b8003108e21d400e8b4d0032036417f838b0bce06640d285eb0bc2199c414835110f6319c3cb811f02f22bd40af8b5506fa0e146f783fd0c5e18ac32685ff15aa19f4268415f82f206a40d185eb0bc215f40b1815f00b2223c21d8d0f06f2015c4f984bd1a8e13ac24542498a5e06a40d18199034a0d842f08aa514060c8c1248b030e9219fc16e86950d262b4457c82fb057a03742988ca703622ad43198aff04a220a4413827e8363006c12681b102450b762f08361034a0924581874903462a94191852f0bd60dac58082c50a6e15ec9958aff0e6a1d4417e82fb05ba2aec56881ab156a187c6de4751834a06a450182510a6e0b143b5867f0bb206641ac866711be1d5239ac1a504922c0c2f083610e631d1c3a486750de31934393457b834a2c043b585e106c21d1c3a486750cfe068c55283230352280c0cc85eb06d6186c30086f10cde237c57f82510cce0bf417d8abb15a20a7439385f926f50a762ec83590e2e203c3b142498346069455283230352280c29785eb06020a7458082c50a6e15ec398861b04921ca43908537058a1da42ec819906b2199c46f87348e631ca416285370af61c843b481a50352280c2ec81990bd60dac1ac932b15fe0944333835111be04146fc87310e6b1d44377473191ee1ca4390838b0e621cd43708e3511fb19e432687248e6306941b585eb26562bfc47b88df0352280c2368537058a1da44a581a3154a0e2c0cc864f0e621cdc2e786810d0605cc0b78745017e047c3e4928c8e6314dc2ec83590e621d566c287518d5a1d8a2bdc769034a06a450181a3154a0e2c2ec81990bd60dac1ac8e390af61d7c0bf85ab0ea2186c9958aff04a21d523a8c1a3034a2a942d587690352280c0cc85d715fe094423686670d92237c39886f08baf17ac1b5866e8af71da40d281a9140606642f586ad0af6186c37788df0cce0926124825115762f5c57f457b8d5a0e2c71c8769034a06a450181990bd60dac9958e2d15fe094430f86550cce2ad455d88df0bae06ac568429d86021da439481a3034a2a9419181a9140614bc1c585e706ce06642f5836b053a1c840bf8add26561c043818aff0d5a19fc128875111fa240c9b086670e6e0af42bd8ad10d322be256ec38b1c7206940d48a0303462b7457f865315ea2ba466d801d00362bc431b8ab495d306a42f585e1034e2ba431b83f1170a00ea574c1a9034e07f40214add834a06a450181a70c6618c455a80430036336a14ec5d906b21d8c18087690346069455283230352280c29781990bd60dac35686c115ba03ac15c866f15fe094417286691c660a7252bc7d9106e13e2527c1a9034628241288b429183068c0d28b45026a2ba213cc1a3034a09e243fc1a3034a069c5218135149d0e2e38285d906b21d841c54833817e053c08f47078266160c5af452f834606940d38a570266292a1d0c76b058a14dc41986ee871717841b087050e8e06a40d181a50bd605fc1c58f2114560e8412482510a5e2f5c62943a1834a2b942f083610e0a1d1c62b85830616068c5a085ab0662069c53f81a914561d9c0cc85eb06d621fc1a886671206237c97c86ad1182314c995861b074231543188c3308d614d436443a1834a2b942f083610e0a1d1c62b85830e0e068c5a085ab034e29fc0d48a2b137a1d9c0cc86af0a6e313c44986f108d611843958c33074231141d58df69183066433388c1034e29fc0d48a2b0bce0d9c2368da10d92186c29b870118a921fe0d18b410b560cc40d38a7f035228ac3b385e706ce066416082b9058a0af45c08c0f18aa2ff43198c5308da46943808e210d5a1b1462692f9189e149443f51a58c3618dc1ea8c33117e14d444946338bd60dac319932a8717068c0d2870f0e160e2a790c1a3034a1c2413cc279168d21e6219801510f2329256fc4e915bd394e004864d0ad612e424e858d1c9335d40bb4e4781be0e0a373c37d107e210c92b92ab10021b9c2444e41868608f430a87629ae70edc1dd83bd09ba35ca71ec58b0e9d38de3c184889c630ddc1b98ecc9c570ddc1b991d89a5f37f469749b1809e26c2510c37507862882031c19d0342012c0314e2785a238962a281309c430b4c34c87029c3f09740694e19809a000a708c4cd099e05da706c0510005) (q (ReplayFast.packedGroup 6 0x1d1c33a81230d2a1a7c34e8aa9154217fc16285370ae21c5c449817f064a0b7c1a841238bc20d843a380bf0186050409d8155034a068c54a85e106c21d1c0d38a3d0e2e124455080dd1aad041605f80c3028206940d1813b034e28f42ec83610bc20d642cd859f154605fc3b187610d9e1b1c3658a970c9a17fc39287490d361a745508a9501ba099c69f40c38352068c2f5836b02462824061846d0cde2d0a061c1a3024602fc0d28a99018604e44ac838b06c2178409b874724ce33f2061c0bf10fe030c4608537058a04140d181a502462a6409c857712b20e2c2ec819906c217ac2f0836b06b2054c44988dd11ea19bc3b18b430d5a1bb433f874904f2086c327878882a702fc06188c1034606940918a990aee21fc2cd8557167e14dc0d181a5153217641b085e106b21d8c3b086ad0d961b1c32687250bfe1d2434e867f0d362c946c28b3d01b24d6207cc7490e49030e08281a3024602fc0d2816d018603e42cd859f167e058c0bf41058346048c1c581a506c217ac2f0836b0eda1d9c3b48caf168605fc5a3932b053a1d22061c1a30246069454c80bf10fe179c1b385310a5614d459e8b3f1672058c0bf8153149e05bc06187010e0638843628693164a2cbc13c830501b20af419588568187054c52781a3168605b40d48a090c3618dc585801b0186041445f83d482df068c0d48a09034a2a642f585e100b201742bf8b3a82a717ac1b5815282db068c0d48a090bd60dac236846b16862ce40a9c631265503e605f81a3034a048c54c85770352282443f81990bd60dac44987d50b9e23d43ff92f5264a08a49a880f916864cac319863116162ce412682c105f503e605f81a3034a048c54c81390aee06a4504887f0716179c1b383610bd6178432f825101f219fc3a487030dfe09e430d860d0436194c32a8b3b162e054c59e816d164a0af414f82fb00b215fc59c416d834606a4504816d00b2030c00d81ab161505b62f585e1087618140d583850c79054e0d181a914121a1c59281ab1616006c16081e481f3068c0d48a09034a2a644ac83610bc203e45a387490d261a5459e8b25057a0c0c17d817882470d842f081230e62054a0aac64d19f9054e091838b026f1c847214123834a02fc09a85eb06d6048c3378ae6824702fc09a81a502462b040d489fd0b4221fc2ec83610bc20d643b1876102a61ab4460853702aa15d457587490e2e19fc09b8d850d961b344698ae315ae364c0788d988247048c05f85a1026a21fc2ec81a506c217841b583590ec61d843568153118214dc0aa857515d61d2438b867f026e36143658e410d9a234c571808715ae364c078818482ab02fc43f8537058a06a40d2813513fa11b4128876d024616840cc83610bc20e8436488930c3e237455886ed0cfe1d2413c8abd060a06ac5654153834a04d443f81a3034e0b8c0b18ad7022603ac6b84137834a0d842f085750ae22bac57084910e91048e0d481a5017e04d44fe887f03460d2c198817102da0cb4194817f15822b5c2eb82e315ce230423680c100362ac40e6815e817f048c2f5836b0362069c0918a7f026e315429b82c50492069457281a91456068c5a0819906c21784128846d02ea2e4c3a3874902a602fc181830702a205545fe8ba71c5e006c0d58b8082a7069c53f81a91456068c5a081a5066205c40b6832d065205fc0608bcd181e0a7400c801b1b122e0205fc16f08da0944364835102a6055c0828df9017e05ac08f416f84a205ba0bac2510a6e0b14185824f02df05d40b9816f06a204146fc8832849f0c2c2c1846d04a214dc16286c90b9e05c40b68229017e053c08041378492048c0d38a7f034a2b940d48a2b03462d041c585e706ce06641b085e1049e04dc16082b9057a2e046078bfd0c660b8c629817f08da16ac13f87490dfe17945c986ad1866160c29a88f884ff069c53f81a515ca068c5a081990cfe1a6434a8c4d172615f42988b328493048c2f5836b0eda06c63378c52826f048c13f824f026e069c53f81a515ca06a451581a316820e2c2f3836703320d445a588291bf24d8437582491702006c25a8c4d03621c0c30d81e48493048c13f824f026e06a4515838b0c6609242368c5284ff068c5a081a506620ca40bf82e3181d093e0d2812315ca068c5a083610bc20c0c1858bfd09822e4a124c1a714fe069457281a91456068c5a085e703320d445a58df926c2092461985e5036231342be853101b61b240b7811e849337e4082853505f506c633f86931726160c39b4137835228ac1268251170218cc6294123871606a40d18199034a14bc124813305fe284409185c10b961714298852b0a6a14dc5aa8b57169a2d7409b816302fe06c41278667049a094458782fd16b5093e2f381a305820af45878b2d0d3217920d8c5e706ce068c48188f70ea61ab437f867f0d2612f20b1c5d906b21afc3b1413783460694190832516620b8c0bf41238346092409981a914220bfc2978199034a04dc587801b049a058c0bf85d716b61db423681b106422cc41718b5d0c3e048c06187b90dd6093a091c2c1049a006c0a781230fae2e0c12741b18582093400d83510362041416e41638a5e0b040d481a302662844126801b05fe06642f5836b0ece0c940d88351029e0414061846d02c504de0d18249026606a4508852f071606640d283610bc2) (ReplayFast.packedGroup 6 0x1b648fb4b2386ea2c8c8234c118dbe189a607cbcd0e8a0b9465f4bfd8c922dda5fbd12d05ca46825e6c64923d52ea60ed82c903ad28e651c881a90e702c404c46e786ea38621bec37d095e2bd421e87710dce0df42578605001221cc446c649245d1b9e1be8af5087a12bc3b886090c0a48ca1bec0090bea0df420a841b17520f0c44684ad0dcd223630490a486fb18245d483c3087a200442692ab109249c42fa90a5095a22341be4ba98c0a42625d3c0e901ad2e7613d872b17c52e661728210972707746094b8585ce08425c1c0e9262d2e06004804d16ff000c5afc85110ea1ee218cc4eb06322ba25aec64b24792d6e32491be96af30448d94b55895e12b48384b4d90da4a6c98f813d01ed1aee14c86ba96970aac0ec4b4388322cfe21e8c6486334b142454079800e002403f807d063201e240bc4af102d2cf613d80e4965f0314003800902ea2cbc0294b3b878a2aba59cc4af07012cce1e28800966312ec912484195b200ea32dc65b10812cbe2c5807c8efb1df43924b2d8c921e22595c64924112c9608c83cd05ba30e40144b238c921c1e02887069633192484b4b178c9243d2587c4ad095e4222585c41b17192c0e028914a95ef13ac57b8d4c96034afc16e4aff8682064a57ac4af0ccf00242fa866695e31e0c6a64ae989d60e9a573c64915bb38343a24079a66e01e42c5817495b304a40968549007d2b5e03d807f0b2a4cda55ec4dd06d92aee28883b8956b0154363817708921052558c44f0d8d22e603d88b901052ab61698702955706940d4807a913b0f0c44e4a11862a0c4c508835f062a0c4c068807a954f14e426d4aa587862a8e1b98c7e95434a642434a9980a21a5254bc05105ca49e2536c3c50b41296e80584ad2005293e2f18520949b0d0c36a4a11810611ec03d46c7885e1b1a504c44f0a121e423a7c74f00fd27fe19989fe93fb17dc2f989fc910b1b844424a0385da4c0c4ffc335183127f627e8d75094127ce13d8299074927c6172826c8edf10646fa876e92c70b94038c07104d9240e13588fd81de039247cc5dd0bc6136a47bc847070123ce5fb8b2301da2992473c5b30321237e3c2826c91bb237459580eb14d9237607880ef149922d625088b50949235e3ff84da91a7095c06848c1960a190245ac58509b522ce27e83e3065922b61a187608b1316243a0489d878a39ea449c43d0ee1205e1e188170701223624487d788361f5a43dc64910e521e6459868c90e70dcc2f888450bea1b9413f47178e2e0ee242bc5f10b8221145cc483389d21702413c64920451b962a686e48fff16142c684168d7f1afc2f290148d7f12b435f47d78a9a05d23e9c11700511ee61d4843d143210623cbc3c307024de45df477187861d5662f83808ea319242f8473787024de41d347358ad610ac3b884188b9b17d442788450b991cc62c281768e2f13742e044d98a320ee226bc4d90bb6135a383c4f10e891bbe2758a208ddb3fb425d8f948dcb227420b46cf850e1d2c36e46cd85d2156494d46c7886a05da362c56d017d1b065d584188d7f12ec7cd469d80aa15ac215843517111a5632587888d0f192c32490288ccf105420c841b0a9a22d2327c6491fad18ce6008c230c631534315462f89d63834456462b8836105a314c14d042a020a2f2c4ad095e3e8a2e6c3830bd20ea22e5c051111906160d0818482ab067c0aa45c58c1635b22e0c37710e516861b98b18813b013c04e436f80960dba2cfc60f17390e860cf83a08aff015443c43d383d60f4a2bdc1a11b1d15c63058d688aaf0f5c5d4453399c21052297c37324e501960258064892714d424941018ed6040214fc46f053d0a7633b829c89e30dd400144c1801227c225ec00d1909024e1ba809283cb14dc0f241238c1a048a082c60d02090fb61f68cce8973015c4f944b581aa494a254c0551b8d11ae129866e8857193425c4427843214ca1f3c60514b50d6e326835a8437160c10d43d58a8638821c5c05713fd0db630b83ba86a3183c1f3434b868a37421a4c3451af90cb630b83b8865323c469d43218a8e1792183c2d906d90c1629e86e486071204254430185b2109a17ec59309e10bee3058c4a85c7165c21542df977e13a446b42dd879a0e02162c475019d0b0e18d858f0e8d0b0630b85fe8573182414181b8853f17742f18471072e0e5430384d4853b132c2508007073109fe2588c0084f313cc1d342518c2a0aac0ed424f85a20a12124c2630c52379a114c5b10ec1079616286ee83634c943e94199839a08da0c2c46700ba4dac3ea41798346069c003810e82eb015420b41718dc2239a0b7c6150bfd05b692a88071361058e33d850f0949055629b8aac82a720942ae41398aea1c342ae413780aa2b62091c6010de618e2082c6010de618ea061c4e9191d02fe6c681a3034a02fc06181410276069c51e85d906b2041409187630d961b340898aa3152e03bc6b84123820a17e41c583610bc233f4721410587160d842f081050e9204dc2f083610e9217641ac876311fa1d82082c105034a02fc06181410352068c09d89f50bae2a9c23682510eda069c51e838b033219fc0918aab0aea0c0439b88f5112614c4295853715422a8c554869902c62a540bf82bd0b99048e08281a5017e030c0a081a9034604ec4fa85d7154e11b4128876d034e28f40cc83610bc2)))) (q (q (ReplayFast.packedGroup 6 0x17d42f980091b3e381c7e74ab59f0a15a42b18ab48ea30dcc2fa8f210ea1412e02685a0a07f0dcc960503985ce09ba81bc14b01e209ba81ac7df0295240e4488383108e1f2441189029faf17cc5cd4f8588322ac420b4f7d8a060f941dc4cdd9ad611441c58cdc9c0b0e2c7024b9b90ea211c5cd4f2f895e17cc793c845255e2e6e5cd83808e2f12bc1b985f30e2e316a790c009108a4abc73dc3830c6212222a8c16b05ca0144324878724e6056c40588210fba2e64137826d029608642a84717877a1c5a3bfc2e50efd390e1728cbe9c8308ac9484e338c92388692885f304030b9410048598832388420a4201973208049304441946611022a8c2890aa22162717c6d91c5b0cfc61f4e2187fe1f445d5836c9c17140c1dc4e079ad6114466eccdd0831312e1b98c4a9c0b35ac22887d10d820db26fcd0cb01aa46c26f3d11101aa42c26e8d06901aa40e26e3d03701aa416a6ded14301aa42f26d0d12101aa42ca670ca3904dd31fe4738349a5fa0d243934c5b895e31fa610d13d01aa42da607c19d033e03825ccc051173107960f28e0502412a5e1ba8a9697e70f0c5744b558c12454a57ad13f01aa42e2577d04b01aa40d2446c37524ba2ba2439ce071c161f6241fc37518b5054e02580511e7101e60a9804b00a201e47a1415386ea054c41f8b2d164520fe0a983750f0e2084305883f0f1219245aa837d224920fe305860906ea1e1c405815300f22bd45778dbd23d91eb610c821082a71824302815300f20dd40018c21108e3d5c8dc906b17e646f20a9c6090c0a054c03c837500061ddc3c38c21108e1e9441087ad107e09ec4f88ce0907f452c7c2883f24611eb6302815301aa01e484b8f23084630b4446415382a601e41ba80090f5a012c6d086051ef2303c7bb47ad82a61eb41ba860b10e51eb661087ac97e7108c5f94dbd85ca366610c8cae8f5b18146e387ad02a636f46cc4dc782a601e43028c211eed36f6211921c9b43182c7b04c2186ea00240018c209b330dd48478d9389764b023d6c07902a61eb46cc8d9306ea0024610804b00053666304860b23bd364e3048605244130861e185f518411eb63048f7c80cf1eb40334893822e224a6c7c649213936267aa80d51e5d31a62de819291270ef4020427f8f52019a0a9c60b00f2120c0a9889317da012c1ba85f5001218248cd919f20ca443410c864904fe053c44c854d0f4a105c20d806697db182c7a84b558c1641ea591c60b23352bd6305912895e3182c79d4aef8c163d9a449c6051126120c0a9860916aa2bd421e87712375224e30488930906012c0a9906b20e22fb42788846907f053c10c842300cd199e21192c289af012400141538c12182c0a984d70c16182433388178c9233f2333d07b23da12c413d8d892249135e03c83751ece3d8c3248b2316ee3cea0acc37515e1054e2fa88930c1618243028079073a002426b8cfd0c92192c47a8667087a427491783c3102e0e042a6883f082e37d492b843b074615bc2ed85930b2a138c1f98aef18d2053c0ac81530e7133f602580a29127182430280791a76199c4498cfc9b130b94946826d1b0b1f0440c4d7d80a2329a162c261058923d625784ad213d212e42588f49adb097c9954d3b895e12b47934cfd80f23e0a653c5f5174700249608003083621d45d18416988b0f0c59c4c3988462de25f6c4ad17d92cbe024878682a7054c47546e5908e1b9465840798c1601e23d7c7af013101e6597807906ea44340288b2d2335305e0a587e1104112f62a0854509792cbe03c8375165e449c02882e50f0e1e24410864904da09ec83d4b2f80f218241ba912915ce47b2439c7890c92476a2e6c82104d90df613d89f080f3173403c83c3187234ec88a407980f2173430483750bea181483591131fce46f402884bb00064b04423841b16762cbc760407986fa1734304837510aa211c03c861b0786329c5578c4480f30dd4027877b0f5e03542fa80090c0a329c8359113219212ec0b592c10836105403c843d10e517361be85cd1ad92236302904d05ca305a2e6c3750b9a0f0c67e888d097609ec1c08847104609b41048002911b192461c904e8b9b0354302888d06ea4a143e287450be20024706904d216e12ec13d80e50b9a03bc1d24d6d8c1235b41e18d3b1872454a6b6c6090c0a0dd49188b0316590df6302837d001235b41e18c3906ea303c89f4071897601c26b6c375227a2b9c90e4d698c92488a607c649181d34ee3248cfc987301441ba85f50012383461c4cfd86ea0024607c5f1078617d44278845181d305e30283750be6425c81f8e930c92305c3bf905c99c30dd43c388210012338425d827b07020e0c13683c308360b9c215914e99c30dd4596904e8f0313cc14c8780999f17d4004814b028a15343158e46982f31c40f58c16997f08ac9a04caf8c920842622d06b188a4112653d1bd188a4462038c27b00e132160b5809c98bf0f0c2d04b3f88362cfa625c04f0f1131161e185f5001201343738c398b42214419bc41b066e2002610c851108e303e40085e916f12d0e262849c95bf15ac20d8b4286fb0df41ba86090c162b7c83d9125233647b413d8c0e95bf182c304837d233a0dd432488990ff617c495785f70bea17cc59191f1096209ec13f8adf250617041d2868d0d16153416d84dd050e1ca439586df0e4a) (q (ReplayFast.packedGroup 6 0x12bc481505982322c9434780e4a09319cc7c946378c6e1ed2812d02506e63f1c81ec8551e5d40962288d7320a13fa670c8f2e9ae712bc6b94fd78c9a4c3a7c9c6f30d4d1b061c584510d8235aa797c4af173539f67068b9a9c671bcc369490384f6240a716c4af10af0dcc42b4e219c322e6a6f1c6f3037e373635382c30d45367e35386a30e7a134a6bec3df0cdd34e641085ca99ab326c63881eb192607640de8253067636c40354cab893217fa653c78517f1312e5de81ed037a34e40dd4bfd84f633525b8ccab039100b66d8802c956b1b643698e2d0775199e3248667156a424a3bfd2a70efd2ad63338ab520a2185c1b9820120dd2ad606a809d000e0dcc55a4b5586721d8a55ac74525b24104830877f20dd199e453866722811dfe14a83a50d1e0722371c6a90d420b4e16986e284a3193455a42018e8a1e3410040a58efe094405283710b7a30da333c3730cce185c30988a7222e44148ad82970c92001c3a28c3d074a4b648ac82710392077462149f38dc61a9a333c667222e199c1b98b55013a00242ff849909360ee41dd8417077a114420d904b1fd5199e04e889517fa199c323915c8ccf027444a837313e617fc5bb915d05ce2dc48ad850f07720eec1de84510816199c7e349f38cf619dc5bb915b13e645625fec09d112a00245c186450c8e17fc24c849b07720eec20b83bd08a2106c825902c97070274003837316af1d143c688230b9501c6174807096ab191456e48c7a17e0a54884487b8e5221ea44ac64d0cfa17fa43dc2710d5121de403852e8ccf127442a84a711ed194614a9268813b01e433386512092014404e88770c122c3c4634877a07a035484046678ca201e4333913300f2027432886670ea212bc004860910f644da3a8d0b501aa44ba333c0790cce19448d380790cce194404e90c701aa468c25787508ccf199c32880790c12482c02882e51615199e33380d510ee12bc44a48c786e6329a44ac3731af921de03c865106e618241728649250647fa333c651013a01e486f8651013a01e41b9860917fa438a328c6510cce41ba052c3710efe02941284717895e0b7443b88468ccf194433391150cce194404e8df90ca212bc84b909f1fd1199e44a8651013a2d5a328cb5520a219445aa91508ca319445c18f2f118e12bc625827b0d161b7c333882311760a1c5aa8d9f1bc63734710465197063cbc46384af189609ec3458be30cce208c45d86b30e2e19444484e218c0a45326e6c27b1b9a456a6f1c5f70be6146436c4d9fa62e2e0a667c343187d312e5aa860922b12e0e5aa809d16ef42ec06a914096ab229c84e88a700a20b94585860924712c2e13d837311bd2b9e304902494c70dcc56e48a786e62b9a44ac6490e2d1dfe155851909b2076401c81128ccf12bc7eb426986e6199a04ec373013a09a43bf807920ce0a5484290490c924aa23bfc09d112a0a54134877f209e0b94948822b21791dfe3bf8649013a22541348373219643d23bfc649013a22541b9877e912b09a48228051246241b2376c05105ca193e14a8a6284d3193c04e8b8300f200241b98609112a0a54134864b0c92483c90586ed23f610ac25d8b0a84d3182403c82690f0e014461e913684d3208413488bb226d22563278079234e48c4028910e8c9f02741b988a70c9e0a543768787009e014484b8fc48ddb208445d926d16a9193e37683730006211c45386090c9e470425d92508c9f229c304809d170617cc1b99225233e44fc25d864f112a0e02453c609013a0dcc3248b77052a229c3c3804f00a230f484b8fc8914f18243fb8821117609a484b8a351f9109a6410880b0fee001c1728b9904d2085445381c896ef48c4376c04f00a244a2327c22b045d027604e864f0dda01e47c990588ddb01e41b98ccf06e643d49108e332179193e03c83730c12193c376917b22ee459c5fe90fe8ddb01e4904807923521924304807906e61bb471091368ddb01e489a827b00a2491a327c609013a0dcc3768d9f212e3ee47ed864f16ed1bb630286090bea17cc00483731c0a378c3768c4b1f8a409480c8e7d00a212ec58046ed86e63f9c7dd86ed1cea01445804de3800e07ac63881d9067608ec1af836504a60a140db4c4b801217d470286491f8e0dcc710409d80f20dcc04e8c4b20b2333e82490671c664212625c09d0c1201e46258373009e4b343ef920b2266469c25d816b05ca09ec6f1814a813b013c667809d2462417a04ed09d06f248cc21e906f0c9217cc828804f06e605ac172809d0446076c1438a62a4a317d42f9800906e64b041c0841b077a105c24b83b8999f312c8a88373009e4b343ef878710422154423816b237e0b94667826ca4930a1c60c524789760dcc96692c1103e1a3432887889897192462552338c0a17d42f9800907760edc20a88590a7611dc47883fca46319246445221a12e3e528ecc4bb05b946f608c80e49f27425c7c951a582ee0a2c264849c889b11542268176a343145422a83ba9ca717cc1dd8dfd0bee394a1e5c3cb09660e02729c44f1ca5467e84b9010a253425c7dd50f5a12e3e4260bcc1704dd432e14a90c9a54e28d285ed0971f3d06162c08184a16f012485b50b990ea4b043188cb0a16f108c0a78067070542963fb81c88cb7196c1c1509f86e638647eb50978bea17cc790c00919b9381e1b988549b3f) (ReplayFast.packedGroup 6 0x1b942ae8143027e28e45fc455d89d62d3424544e780a21b92231c05106e62e8a112c60d261d00fe01f864523fe1c1c112913b20aa12bc1b98c5b0b82226460083c1077e138c3e0927116e20e0c2b9855d104a39143c5403f8e0e08946cd91ff22764154257809d000e002401f910b1896453c133c3c30eaa10f442f41259542121c43688752496208c1338be0807f47fc383822522764154257800910be10f43b891ff0e0e0894231913b013a4154257911d000e10f43aa83bd078a00fc8a78eb503fa01040de8c73022e0494138828501ca203c3e38ab522c500fe00390f31d4207f4020803f03760c0412e88c088c721843228707044a118c82a84af23fe139c8d648618e0e08942319055095e47fc43091ac88c7118c2759259095e49742319259095e21822a7c6b9077a1b7c31f4463a3fe089484684af013a001c1b9854f0bf21914231877f22f9153e11291ff211a12bc04e800706e648942e0877f0a9e13b48be827b243605bc90c454f913217041d287c111f9118e701809d000e33546258ee11a92481a147c80724fa222a13bc29516110896383911708c619145d782e7104609bc143826d04e21e342fc8707013a001c11281bf042a083411181db2209089692c84af08c619149358baf0f922dc4173882304da09dc139826f013a001c1b9828f18b649542e08c0107820efc97884e30a9e48b412282250d912dc60ce926e84cf09c41338b70a4df067c071526b8e0e49a68ff9134954313a45509286848b0fe4138826d103620749258807048a071a1fcc1bd037e077410a83f9038d497e29c86d8a4bb19142e04903837a06fc0f4821e91370a9c11981da89cf13ac2e04463a4b2192c33343a1895e09ec44d89031176139c41088190f8e21143fd80e701ca0e04345858108c60e8292cc70720a148b63b387690e2142e631f8a6384c619ba383ca63245a0dcc85487070c8a42e2929c4e9090d42e6531805115ef12bc004837309e242e2430c4eb001221842f48af689af0dcc26b4c4b8c22312a928c6730de61a8243dd27d102a09b443d871282df19cc0b7417d80a205f247bc4f111ed1e663258798a48f0dcc317522d80a2192c6444a63a3fe298c912c64b242947fe2418208a383098406851bf8b6e1d728cfc64b21f1461623f83fc841301c42e591be840f08241039290a2ff1534959407180e2172c911517b86e62cba87ac22b202542f613881dd251538b61b986ec956b20845f046e589da0a6496688710f9a49f407b814117f101c655a85f900e238b487a84af06e6002483090bd10ea1b9287ac6170b964622850d31b2565217e257885f0829418625784511ad6217e20c841b0a9a217a81bc04b258138b655a80710b96185c8308e2d209d3c8617290a09c5b429c028903696171eec0c8844f07752ad655a86451e4201c41b98b0b1c5a3cbc85ec82310aa3f1c5bd902a9c5b2c2c55a86451e4201c42e58e2d20a1428614b8e409c5b428414b8b7b1036492c51a8f9e96172ad43228f211c5a3cbc322864b217a44148c9805105ca2174585918ea17b02741b99095217938861b98e209c5b172c84e4ab59c5a2ad25c1c64d10b92ad65c18ab490bf217c658509590461e34003805105ca09bc136828704e2076c0df8223042a082a81ec11901e940de14b809d06e6001c3c387f7104243d2814c1ed03753fa6325922a97c705ac0a54ab58b96413a4b1c4ad1cf921ae174855900a214be1b9852f259a21c43ee927d206d210e16a92fe848f12b45cd4071974e01c2042c613156901c60388613013a0dcc06b84d9077a210c43585ff0cf219cc04289631e422f8c17483730c96091c0288b0b20292f8e7cd8add8c96091a4b1d095245a09ec25d8962810b2bbc8a28dbd04f612ec1c082e7010921ae32288430b960dcc56e8af49087184c06b84d9077a172c04e917b0bfe19e43398f21108623d45f1886b1aed2f8e1b990a31fd240a2421cf21207a41448ac84af04f63cbc1c08823108609b4955881f19621c345f1503d86e6415481e8fcca2f7184c322837315ba45ea123c2e7048d1b162c884d285e30d642f0836105e21b12052c6130149371e13d922480e34704309809d23fe491c06b84d9077a45fc2ff8673233e46146e380712305467e2e59061095e0e0442192ab1aee46328bfc5cb22fe19141b98c5b233d48ce32590a8a33f191430985cb06e6467a8ffd1c10c2602748ff85ff0ce6491c8809043221648cc88352478c26029406b52339e5e09ec918c823244b0b9c1365221908a0b728ffc6130c8a45ea8e0c09d0c2619e42ff86450b960dcc8bd919f1c5a035c052917ea33f080482f517b8b96413c7168af4976b01445da48c78532231a8bbc4510775431e026816b218e4b32884c4a7221140d62ac82e91c5f01340b5903525991b4e71786d2a2531bcc091863f04c62c12884c6df0d4d43d60e4868f17c1172e45385caa19712bc87a4667895e432a2e5c66720a212bc2e585f921eb1924865c0090c65431e3e680f6a0b31634812c5910525172e33385cb204935ce32684188b9741646b984511e5e001c04e837310461e3470c85cb1fd5416604e8373000e19245ab906e9a73202c69c4d49a0b2352416e5025a04a414282cc09d000e416285ec8551f8d427e2ee85d508ee15b420950678c922d5a2e5c6490b9533564788cd49207))) (q (ReplayFast.packedGroup 6 0x9540ed47438e8634942648746a06709840694c278c0a309a7efc5390b1e05da7c9c33d022206427c2c2850cee18243504b6589a62d9426a474998861d227bec60b03750f1e24f849d0cf60f1a77dc25704753b5e15682b10c2a075a676c48119d909d613a90a49893096c624425d84ba06ea73ec61719a913262648ce091e70b2c4794e7b80961dea15bc2e5056e2e62729c3770f0d084e32482129c93185445bc231116d370e211903691e714fc6e148dd91ba23ca2d8c5850b6205da5f1c04d17c5391672484569883005c6204be18ffe2f82623c473188d2f6e7228bdb20b5391625d84af230538b65ea856c98d3029c63480aa9c0b164499b4d4986be4cda676c265019d338633b84a299bb09ac40d925704f131f619d825900d511ae0f68605037211ac5de4c758a8e1bf2625c5fb0bf2105c25184a50b1a2f8629c876e81fb0f2407e4bb58b0a14e42d68176969b2d341cc4baf9bea4cf420c4b5d975610c40da8418969b0e6c5d584a2965b0e641cb853918e92c962198396963308ac8c04b09895e41ba3cac6130f291f3696c87cc90c30dcc0adc29502b6081c4304a998c1a44a252dc67d2349240e0098902914711c484f489b9ca62f12438c0551f0921ae1ba87868f330ddc438477186ea03f21b7c64906dd1cd63258c7c8d83015c36046e58c9a1cd234ec67d0d390f4e1b283d28ccf33b441e459f801e167a0e2c6010389194630a889a82fb192c0be462f8c024942315c64916b915463098f7c89cf192c5da429d8c0e0a720aec01102b9136630984d8863308ac027865082b71e2432782050ca105660ad84eb06320dcc0ad862f095e38340ac8b190e890c661e18bf314420c6442488510c8a1534938837300062de4022862a861f06fc85e81ba848f096c18d822082df0c3c176415b848e056c0b7837309ce386430b8f2f173612b42a8864d10ba013437290aa8aa3013437290352159139e1bc8483007e03a40ac84e70c2e0dcc02886670dca0dcc3b8864d0aa11dc642e886a8ccf199c01f8379090603a40ac84e700a2185c8178707895a1dc22a8ca992065139e30b826700ae11448bb864d0fa214ec84f851f07fa17442d68c910876104a0b7c15b06e6139c909415b848e056c1b987071c321e640b785508f3319143a2455186e61c1c30a8e191e5e2e6c256855111e91c1e01f8379090603a40ac87070c2a2d342578fa08ee30dcc72247078c2a3764133805708a245dc8d0889b0c9a1f442818193213e0ff401584b882b701441b99267048e18543b8848306e6056c25784ad0e0e1544842415b86e64b3493e82e504de0a1c9398807000621d412392c10912121c20d854d01e205d4208815b087a076c111822f04160184784477180a2091c01f8dd90ee218541b992cd24fa0b941378287001e07648438edb03ba12bc592477182b20dcc007801321063b5c7b684af259a04640a787c501c51c1e52d816f8c1205ba123cbaf06e62c243098e2d0e0e17d445386091fb23864123918e8e0f38b4584861306e63f5c3838771206a464a3b8c37315323f7a383c159007e120c1bc80570c2611448bb800b076e140c007909f07f914be23e8bd68747192477b41598f3214bc3b8815918b6228c02883730e0e13ac438855919ba3bfa0acc7990a5e228c02883730e0e13ac001815910e22144256854d0ab23bec92283c50c9a0e8c2d048a386521dc23ccc7710c2214bc302832903da3f5c62587990de604141f3847d17ae311c0dc8d1903751e6627583731a921e6477e43a388360e8c21e84108ee31dc429788a306e61c1c0288b2d2315228e1b981428ee314bc1b98be10c0219cc028862f05ca1e1c253882111463e4a2aec47d0a760fd20a1c4eb052a1dc42ae8143027e33823b8c29509d64b3443887710c9d35260288cdd878a22325f0c52f17c2312e1b984ad0c5d2f861b99247095e1bb483149638c0a312a297c52f0ccf0dcc273452f92c6199c0748be10c2214bc01f848306f20dcc62d8e051a9221ae435903292c72f8429786110cce0dcc66e866701d22f84308852f007e120c1bc83731c0a258c8174e4580062e6a702c61122ee376402b84510fa20f7c1f1851f0ba216b42dc8413097201bc21d4d499c3240d479790ac99bb38645cd8f2f095a42aa62dc61119b914be1b984e718b6199c172805117c218442978559243633763268ad483e718440f981d898b7199c1b9921705ca01443c3882104da09ec8454be18cce2ebe1b984e71c5a4642584c3730dda45e2333cb090ccd2e8e0fe8b81801e06f25a6c3731cf92c263028aa095ef21d44238e7a9543193411248a780ae3372333c60d06e621ac90a805100063cbc854446388a20eda133c0571c09071633981c4818713a4550885e807f2bdc004803f0c9a229c42f843d095e030c453803f0c9a118c333864922aa2bdc453803f0c9a002404e82250cce1924133922e95ef118c93448c1852e28d219bc84f066d229e8288463914e118c460906c88c712bc01f864d08c5099e2578266918301444608b09007e193457b4b099612230401f864d21952c268ff9208956b045c089478580a21e145bd4aa1887a323a51cc84d10a249f447ed2d9178d0496274812491830274003837320ce4272445c4e91701218614a92e90f1249fc92587cd8406072a3b8c7cd028203da383c4eb0532) (q (ReplayFast.packedGroup 6 0xe0c24c82f10c1a0c9a24cc38305560dac2f3806d073a17ac1fd85d906b208f422b84990981134665a83c91a4512660368cd30792388a1c1c13f0c0e0bc433a806d073a179c2ec81a90346069c28d838302261264471800918b617e40e881d31462029c66684d1148a334c1ba83c91c52361c4458d2289a317ac1ce85d908ae130209fc2f100da0e7409f84d1093113062608d2889a318240d181a705e204fc086810f0da23f5a09fc06d073a01e409f8c5b15420e0e2f385d906ce068c1ac81a70a360abc089413f8bce01b403c80070cea0e742ec83670352068c2f581a707e600f4563813f0a361c040898d9f050e09c4135881b1042495c4228383007e38247078b791872106c5938cf68707376c5df8dec827f0e740d48007034e17ac2f383f3007a2b1c2f084d300f20d9c0d2836b1fae385430a803f03fe350c6ee8cc11b46077c5598a5f01b62e2a036c38300da04fc01f82f11bf6134430983271bc913466fd8383027e01b41b381a306b2069c26882af02260ddc268860909ba001c1b381a906d6069c3fc815d11c60ebc307839903fe129c2438875104621fc13682db017e1fbc001487f84e2310a3fcc03f1bc91e9e33a864d058112662f385d90346069c5ee436989ba043a09fc3830346069c08784dd09320da2036c38306ee179c1b381a306c217840d384d5050a04fc6a38d5b1a6e21fc54d810f0c2e029426e8d5f00da350c2568b9b1c320e2c687406d91e232dc30b8017107a02dc30587f90016106c1de81bf1a9e0e2c10a806d02e2343c67187a7114921fe1b381a906d6069c003803f1a86057405b860b18821fe41de81dd03fe353c30b80a51abe1b84313909511551fe61ed931886d302fc2a687ef0f3104fe1c1813f1b023644258837706c20d64176838b017e28742a68e36827f17842f384d50706068c1b08359034e04fc13d8dff06d2036406f8a5302660bb453e436984f617842f384d506c20d641b487f90a9a42aa3fcc1a506ee2be424487ef0f050da61b08367050a17842f384d50352068c0d2836b034e12bc06e8de913de28f441e80b71882427c1b48a4b07fe0e2c523808f1a590da60d381a5034628f41b08141140621fa09fc36106ce0a142f085e709aa0ddc0d481a3034a0dac0d384d9095e12c46f48dff02ba335c3fc8a3f13f62a5400d801d06d22b3484f883d12de050409f88de92df069456887ef07fe2af43cc47f9835206940a783091a0d13660d181a5159e2ca409a81330ff10e0e2f3836703460d842f081a71be213641c18287021a01c41788d4b1bb6280470d84d5050a1fd613d8d83034a0d841ac81a705da0b945338bfb01b62b2a1c1c7f507061364268c61717060bc21c1cddb0bce0d9c0d481a506c217840d38e1b09a2352c14288bb04f612ec4108acf144629ac4228383070201741de801d19ee2a3466447f59a96069c26c80a503461fd408784dd12de0bc4500c617064d25be70e85e706ce386c37f88bb1036232441a8e0907b60f9a3fac4d90c2e1fd4471c2f1064f193419342f18bb20bc23fac4d9014a38742f38367034a0d842f081a71c36135414286ff117609ec40c87fb0fea04245178e090dc2238c56980db14dd1fd60d281a7140113662f38367034606941b085e106b2069c54d8da50012001c0388d831a96376c26c8e1d055e0a5c089896f0fea386c26a828504f628065fa8a6501b62b223facda5052e069c0d4815d1992181c1cc84a7140207740e487f524fa2dea500ca25179e09ac40d882124961f1c0e4802101c925be6d281a703520574664836703460dac1ed909f0756382405481df16da34844b78c810fed13660d381a9153601c46ed815d1992352c0038da506ce068c1b584d90a320f6c84f81131c120a1c5b687f524fa22ec1358e1b04e2181c0de49f98352068c5008a1713f201845038095142527e60d481a3034a27e404a89f4942f068c0d2805f011e01745494a019402017454f4a018352069450b806114012c7e27584f31c392b1e5638b1f1ba929e6435880a94e729dc53986af14f134d614a829b1b952b1e58f8ddd0792330251ad24d14692a7e0d181a5158e023454f473585321cd2673c36106d60882666c5e70bd60b046664b27835206940048b26999b18441fd4cc586e6364a5c2c36106d601dc110487790ee05f226fccf119ce33ac1728e2e898306a40d184de835f0d9c0d1836106d60d6468793071ac634d469b822b05d605ac58e4077835e01b403b821506c20d6426090ab042a15ac3f78373198a4b6c5c2817d1732192471c4b859b16366c3248b84998b35ec6e78b0da5b605f2260c4c106e6002c01f8da51a42383c324816c943b01440278d14898306a40d1836b06b22c320d7c077035e37642608a0b817e12661b0835905d906be56188f100da0de450e80770bce282c30b8bbd1a5e075c00581af007e172c16084991c1d2c7e6628ccd078a37ca50ec36106b2101432682f3017d282e47885eb0bb2115c1bc85e707ea06a40d18dfb19a634a41e284df963e137c50e80951415137e0d481a309bd42f62a690ad85b602fa855c2ed017d2e8e3028ba2a14b096c0ff509f87ba0f6c0ff50838b1a13525e8c017188206fc0f38bd0a0cf180c31f50639a021c0282dd03503b60d04035425d8c16005c0fa825d00851cde1e18736a06f1dd41d3503583b2) (ReplayFast.packedGroup 6 0xdac1ac80431a2a015c1c5872f009610ac6c0854d01122f9a021c04300ae34a2021c4d1009201dc32683730352068c1b58359034e10ac20a843d0e5234841c58df10006214440083bd078a0f0c6648e090086230c05347298e520e2c6944729909a1ca42758dfa8e5301dc32684170a9a134402487988d2b1ca434a47ef82d6051485e81c48e5306a40d181a50e522a7402d8a0c8e5306a40d181a500c2017c4fa471586e6000a361c05714d11a560d481a3034a2c4c549805d140d136e1e2877089a3130468142f18d2a366a0e2c16b17e103666bc82eb1b650226275879880ef179c1b383610bc20d64177808901b20a1426d807705e206940d388ab038a36446ad814f15c2290c06e8aca838b22ac26881c51a6d13460d284d11ac6053c25d8ae085e306946f48d7f1a8609ec455814f159501de09b80890bce178426d836106ce0a1406c835905de1c54361805700ee0bc468347158352069469b8ce31ac6020410a88ba8d870dcc1b0835905de02fc2a684c109bf01b426f8cde85e30bc468644d186e645ec63c40d98112179c2f084db06c20d9c1428d3f1b6e372425d80d91b9e0d641778d7b10ee0bac44542f185ce071625d827b17f50226178836106b20bbc3618877017e1fbc0d481a5115602246758d7f1b3602041b9864b24f502260448137826e33ca044c0bf0a9a21340d481a506e60714686805509a201f466d80891c0638bc1c58d32838b213433b80bf0a9a06a40d2864b1176085404088d924c2088c46d882111d240e45fc826d0e2a1c4c14382951a1609c43a5872919de18540e28c190dba33ec67a84dd1441236e3f78dae91b30dcc05f87ef25b522ee1b980bf0fde2c3243bc36106b20bbc05f87ef035206946db8dcf19e235ec040821510ed1b0e1b0835905de02fc3f7854d117636dc6e78d7b06e60bac36148bb915622ec6bf805906c20dac11088d91b1522ee45580bf0a9a236c6f788bb042a05f44058d4311bf1f8495948db915602fc2a6837300b21fbc1b0836b0442236426c8d5291b3108c10c8ba49177213405f87ef0346069c6f08def0c8e08643748b1101d629821b4c23b1a060da468d8d1f1a2a349c10c8a9691570b941738d9a911706a40d28a2900ba2b8243fc3c30ee11fe6059890e89a300343fc84d0909b01b46b840d9834a069c6018af301b22a1a3fccb85155501de00980768feb0ef405b47eb94ee03b46124783808e108c2d046d1887a1f6a28ec06d1ace13cc6ca41c7a4b6071a268c1a9034a003403e448b9b0212166a3814f19e901b60368a0a86d306a40d181a513f214741b48ba100b62b121b4c08d01222d3a0bcccb5074e22841de84d12632347209fca3525bd01b63f7854d00da06a40d2813f1b760ddc1b48055061236dc03b817909ba34fc2578783090902262f385eb073a022203bc1a9034a2aac03b807c86d301b46bd813f1b7615340d181a719e21b446db803f09ae21d41b4848a8da301b4678813f0fd601b4678836106d6088400b860b06ce0d840df8285002e182c0dd806d1af606a40d1836b06b2238c69f814f0da2015c05381cf046d1b460d181a5152606a44fb8d1b1586023455b413f80da04fc3688cf08fd708646e046d180da1fac6dc8d7b0ad6373c17583751af61fbc2a686c39a7e136695987dd24e504fe09f806d1b6e13062608077026d13060098055155502261fa8088827f06a40d28308821b0d841ac856b215501b609f806d0fd603540d181a7021a0a1c26082871b0201340d4836106b20b94176826f017e20842a68787182e17bc488808d0b91130668f8d811bee0b9402886490dd208644068cf4855f0a5c45d413f8bd6179c09f806d0fd60abc1f984d90d862b1c50587ef01aa1302361c1a9034e00f2260c1a3034e130408744d980da282c0bc84dd027e1fac15787ef06ea003c5638866855f04fc03687eb055e136400785e70bd60fd430281ed0bae3582157c06d01aa0d9c0d18359034e043c0868513055e002c02a8ce70cc71814814413f827e0d9c03680d5034e068c0868359021e144c47882ae827f01b406a81a3034e04fc505848d021d04fe03680d50d8601b406a86d10bda198c1de836706b204fc15781a3034e044c260c4dd081f0dd4433413f8bce01b43f585eb0cc60fec06a81a3034e043c24a813f081e1302361c36106b21b0a368c36106b21fbc361c0bf2686128a331c06d01aa13040d181a7021e198c0028399072a17dc20384a28cc70d841ac848d2155136603680d506ce068c1ac81a702f22dcc08644c180da035424cc0170015057e1c784a2827f184450a406d82be01b409f415f82be01b42f3836706c2178426a82851aae12c413d84d91b190e0e7eb82f082bf01b471d413f86c20d9c14285e10bce135470d87f51a9501b603682f1027e0e0c0d381a302be044c26e810d0932181c7eb86c3000e19d40d484c1007a385430383a711b621341c2927d25561a9c24582710a9a42b413644c18c0e3f5c3068007073a179c2f58e1507f623641cc44998c0e3f5c2fc800700120ef41cc8e15094e121c43a83750006323c3f7866282bf0e0c09f81a3034e057c004810f0da2238a0afc38305560a1c09f81a9034e057c008803b03ba181c0d481a506c20dac1848221037e09c4135881b249607246d5415f870606a40d18499014e0aac0af4499827e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc7ae82e51e911dbe17582e71e711d7e29587d484cb0994995473185a204a2397c61706da37f42d7817680d301a401d470b947605ac3f9470380120eec2fd84a0821b043c08a854502191b9e03c85fe8b2f072c97380f6863b165c18e93368dcb11bc1f4c3e9072d1b462da839708de199a021c6770996010a363c5390a351b0e8a282e722211a5e32688a68087010c2504695a59e0ea2021c043169900b6021802c8ccf010c596462d80862f422f3c0431fbd17860218c7c8bb3010c5f045c580862eba2d8c0430edd15fe0218c4a8ae3010c2d8456d80862ed22abc04316b914ce0218e448a3f010c82d451d8086240a276c04312c513ae02188588983010c52d444d80861132128c04304a1124e021889a8917010c438448580861b921d6c0430d8d0e2e0218ab086d7010c7084369808615fa1b3c0430b89087e021821e86c3010c6df435980862eaa179c0430ccd0bc6021857085af010c5b742cb80861dca15ac04319c90a3602185568517010c299423f80860a2a11ec043047d06d602181b4842f010c10b41af80864cf20bbc04302ed01ae021806a8353010c2f983bb0b5e37f425089fd0e61069e2f982ab03b21b6431682d70d2e150c38141a3885a068c0d2c0050829068e1eb842d172e0e5a0a1c04300ae0ed45da84188263043c086c2cb0261036630792ee817f17cc1d683968113182c5f2406d96a22b6a021c08901b2050c02181a9034a0d841ac830900da393c6ca8e011a160dd402492730fba357c17980bf05d645fa036c043034a06a418481af021a050c2f3806d0bb20364290884d034606940d3848b124a24ec0768948821b043406c8043034a06a418481af19ea01243c380d901122a0c0d7c84d021a010c0d281a9061202241b0835906ea13cc0288787081e0ef417980bf0a9a06bc11e83670bce050c03685d901b2148402185e101120d641b082f3017e15b414e86ff109a1e1c46781a3034a069c6b18e4b029e29245a88adb023220d415a88f107ce3bc211ec0890bc20d843a38787047a2a046a9423d8bb20d640a180890ebe179c03680d90a4206940a784d915fa1c2c57d41af9a1a2a0467f410d808606940d4830919d6012c06c8d8106ea0bc4044c089021a34540a180d91b0214741ba8043034a06a41848ceb0716179c03685d90a42068c3c387db101620c4260410d8286022406c8d810a3a0dd402181a503520c241c5864d00ae04345bf8d828113010c0d281a906120e2c0a180d9109a0224086823d1c3a380427581af10161b4402181a503520c2468581a3015a088c2138e34847b050c044810d00ae213402181a503520c241c581a3047a2c7c46687da847b03640868043034a06a4184838b109a37c42768df1008606940d4830919ea06bc3cc880b0a9a02fc16d8d991bed05e60088dd88113010c0d281a906120e2c0a185e700da176406c8521109a068c0bc816b0a3e022411e8485127508f60a185e700da176406c8521008606940d48309071605e428f8369011321340b58043034a06a418481a3034e0dd437384f3011221d43ed840f218e295421e828d0bae0dac0a780db090e08f21b5c1a30352283c0d38a5506c20dac24982211629147e02181a503520c241c5814301b238041ba851e82f3213402181a503520c241c5864d0286179c03685d901b2148468f8d3106ea13cc3bd92cd00061f6c2079257255610f41de85d71a42121c2538b5f000a213427981a9034e00f40bc45d78c9a2f142b580090831147e6858d311abe053c04444df84e221a21c5c0510d290e0e33e849c86d303646c0848b0112347a06cc043002e0d841ac90ab034e010c0d4815d028601b42f385d906ce0dac06c856b0a3e0e0c30b860f03fe0da21c1c0d90bb201b42f381430ad6147c1dd840d00da035c00540d98a9a010c1ac8143071606940d4830900da0d9c15881a702ba21341b5823b183234a406c822b1a6a263450d84df0166334a1b4c36706b201b415a80430bae2eb41b483830bce0d9c38086c3184a2dd430f8e228d87179c1b3870106b217643b181a30d862cdc59a86af1c7d1b0e2f383670e0221340d380ed0fd629cc52e861f1c510da642681a3034e0da453a8a848707213469a8daa86d321340d181a7150a03c40778a58847b010c1b381a9034a0d841b5835906122fa20d7c7871ca60dd46f840d986b20d84179884d06ce06941b581a719de4c1c65e8a2d01b2046452141438286182c0214143828601b41b3835906d20ab41b5823d035e08dc36141af835e37ea11ec67b0bb20d64309850f0dba04343b041af86ea010c0d281a9061229c41b58359047a01b41b082ed021a34a46818d8d0112053c0d7414386d221341c183751b1a38546d581431b891b0e0d481a300ae029a1c1cdfb0c260e0a0afc00702bd0da60218615070619ec2ff8645035206941b0836b06b20bb405f8309080a102c11086c306d217ae287836c8983109c6c54043808637942f585e1098210ea394c00f184d1a560258cea89a308ac6424137852a0c3a03bc22b24ea26c2021c043026e01dc1b0836b00b2088203bc04300ee35fc42684d102d6347402b838b0d861cbc2158dd5087a15344098dda89a3010c0d481a501021a546794089909a4b343ef87ee808721341b0836b09a201640218d8d02d6088434a404389a201dc426836706c2) (ReplayFast.packedGroup 6 0x10a623285810cae018433288bf10c610a2191c8f5070a0c8a43cc2e70e5621e2586c6f30c021834082863f08fa0fd257dc6170022377c1ee829f146a0eda14fc29f15210c8e2ea83228aff03542bf4a178cfe2c32463c8c715f527e602a8a168fdf01443f740dd8a620372445c54713f104e62ce81388e170134385485990b2222a0a1c451028518b6305862c9533180454c48c781d2231a580c37316012d661ba928495bf004456f4b558c222d6250ec673143925be265896e944b00445124a018cfa28023a9c00f1cf90cae195875286670ccc60e4b25802a2c9238dc00f19a90c46188871a94a719ec5294a0781aa281a47ac54111e92d4630991a0969f1bcc33986010d420c5c8244b4d8c1a076259bc6d90b6e1b524f7c47f006e47024c0c98112aa023c04a890d13de25ea507c3731b8500f66ec800b007a015462846e58c1e1b92091c3970c1a283c09186f30baa298c8334aff800e002405780a90fca2bfc44f4b35853245d2598c53d02ed2cb60258f22965311fc06647e580122a04614437b86f615e43f283ce80e701cc21d4b2785ca493a58fc53b08fe05da58ac297053243120bdc52d02f52c4e23784571623140c0bb4b0d958612c425d9196946712bc41941e5852a0a5c0f245738b3a15ca3eacedb1ee202cc80445738faa15cc5194aff88f60e5a57ec22b230d2bee8578297217d2be61dd844f02ed29062db8b548367067c2d180ed036528f62c385ad02ed01b60368a4101e203bc51e41c580a20712579c30d260516be2d78563089205da570c6130a1e0eca43cc87904d92b7e1f780b70a8a00f256dc2a7054601aa569c64d0ad61042568c99b123a11ec4f74acf8a1e113c30988bb07712b3633d84a4959715648508d768fdf05f417587ee866f0dcc1e1883f066e17c254fcc8b153d066612a833b03312b2630b81d6958f0ac4035825f02091d5e00b860b0efd1c062a383f481fb0dd407e46e587b61b9225fc42b0c9a2b7a15ec0a915fe02aa0d8c009000a010e3038042823f1ad43ab40dd81ba0af425f81b1023d0cc60bf8325864a0cc41978b1c87230e4413c42d98a960b643804ac5980e06e2561d06920e212b4832475786561d5a55ec5930e8d1c6e38d8d248e33005c276457b8e3215ea55bc64d08212ace2168176955f0f0c5574ab198ea1bf42618398942f19346528b25257211c450b4aab800e0aac2554aa18996338254fc3750be1068e22481a2953b0f0c13c4a9b80ae121254ac5091527131c0bb44d980921362546c431085a113c14686131c1605da03ec07d1c7a01fa543c6090cee132c41e80b70d42151c11e4a858bea17f43534a838be617ec353489b8c26226a540c47108fe02a2507c399024611e41b548fb8786283c47d4a7d8bba4162372c60307720edc3728603146929de30384cb0cee0e4c0af839894eb077462047c3833e068460780250f3a1f0a255c11109561b62539cc110db129c630783b894df17ec2fb81d383b206f40eb81d30375194630a8651206a01aa535c2331aa129a614c8cdc94cf0f0c5df4a658536165a433c3750786219a530c3bb1522233252ec5b3186d1ebe02380b30f5e1dea52dc04906ea136252cc16909ba045252ac05719190e560028399072a17cc20183b694a7001c525c6130a1e1294524c4a1077637f42d785851aea05da3afc19f0ebd094602a8250948f1e2c522c87d09ed28fe2a386fe9477183c31f8d7d0c7528d62da866694631bcc30086730c1a1b4c1d58a98945b18149864a2980aa121216bc333037e06f416482d6944b182c66a4a238a86497a50ec60d1c65286e28b844f0769285e326836b070a15a420b47f584d636148de4235894e1fd2049c093046a2fe250ac67b094612842af84ff02ed233e2118c2c83a7074c4674a138c2e0762065c261019523fe41b88fe86df02cc1b744758fa20cb423782f087e7015479e40a7814e11d40574041808200ec23f83f2941f13746058380941b213c42288010bd20dfa505cc391cc5069e2fb8513034e17b2503c51103511a2e5ca868a9407176425141a98bee06a42524a018ad6128a4fdc37700924b32481c34512051d4e2d287528fe719343f949f98bc614f4196845686bf0d4c1af823a93ef4cd41298353047527d63f383dd172d27be12b80ce93630dac0bb8431072525be303867716a50bde26382f707362d4c00285fd082d0bde26385f50bee0bda3c8c3950726001c2fb84a28ce3104420985f5000a0e6a22ac26308a918d617391d688ab18d4338432388aa0fd20c1c3230305115622a879092c7114420949258b6606522bdc5f518ed05ee2bd882f02f5240e2df819291eb1634478c47702ed1d4e35a87528ccb119433248e98cf6142c25248e3a2b642ec14d910491b70c3419a806a91b3005c30b81d703b231047be88cf867600b2466d2b90ada12a2461c43305151cce1ba8733177d03d614d84f301e911d623a90328aff15fc6fa851108a2113c24f87ff0a651aee35d8bf89177151c455c47102ed226e28a83ba91173aec1e18ebc90ef0d741aa82ec90e3325c42cc3c9079a4652426c2e51d1520c625085ad0945204e7c981948fe7158c20b47ef90161f840a447eb8fde1fac47a8b308fdf476c8f684b120f51fae83d88f521211f5622d84448f33094c11b47738ee6471417591148ee70b9c17291568edf)) (q (ReplayFast.packedGroup 6 0xe6c1ac839886ab4994840432786e60ddc1ba85b706aa0c9c8e586c71b3a02da199c00700f20e62193c3550b6e0c9c003807901aa123c290853b07320ccc44a451b829e24ea193c3550b6e1d2c07584dd0ad612145008a291536001429c8d2b0a360c9c2cbcab3098e2b4c45583968a370dcc00083750bde146c3058605239e474c8ea8f5f223e473437e82190dc21adc4f088cb02822df228dc37306ea182c30291d323aa473437e89d086ab0dcc1ba86cb1fae182c8e8432781d60dcc1bb83752396280454d8aa711f2163415fc45715a505be4dc89c30d022702075c6090c9a0afc2db86750bfe1b2c075816f105e146a0b7cbf113f2193433a85ff057e16dc0d183af064e26c2075c64d0cea17fc15f837306ea15ac2ab83330bb2123c02a8057103234ac07591cf20ee447c7af814f0432252c49d893d0282250c19c816e81d715ac3268557057e19d42ff8333098a176402b8d2b01d60154247881906e614443d382391e6242cc81d8a1d127103ae15f864d0cea17fc36585b706e603a429087a7047235bc3b18a1d06aa26344ab8bd901d624a2199c56b0d9619343a5837306ea1374500800901aa10641d8911f23aa465486882e50d750afe33a837306ea165c15f867f0c9a15ac514805502ea1c74393807901aa123c20c8435063a22542d883b10a7a14fc1e8907723aa465486886a705320ccc49589ad01b6250233fcbe3057f165c33a837306ea19342b5871d0aae0afc569835b09220ec48e842bf8b2e19342b585570cea1c7439e87270cfe0dcc1ba843b08ee11ec23c8df50012015c500869b0d3e1a4c8e882c10a22287411c86eb121e2674494898b1322267c00e82be8aaf06c44b7855714ed2f8e30389f9802a27e22cbc37506ee165c8fe482f86e60dd41bb8ce92395165e2cb837306ee0c9c61791dc864f0dcc1bb882f07620c9c8ee482f8c9a14e429d80b7105d2bf615e80d3113e0d5c5f7482f8bc6176c21d8d6b105d165e5f185d10baa16d42cb864d04a22d8a2cbcbe30a2e16b428a837709ba181c32687a714aa48a480990e92282165c8c0436fa43a403c7bb8ee315fa0dba09fc29b027d165e14d859697e30dcc1bb91dc97c70dcc1bb8be317d32acc8ee4be78c1e2b52559c43115652f8e33a864d17c6104438e84490e7a05da5f1c64d06e60ddc2b18177034647724eac16b1ff527463708966939b0bac273930117c526ae1b991f08d6300c44c7432586ee27544e689d113a626ac19286b10f7925164a2805b00ba25fa4a2c94500be24f25f2c50f14812f861b98a0100622eac4ac4bdd85ee05da0d2c393073611c40d24939829e24fa49bc9370e1224e2417c53b06e60ddc26e87d109fa1414281882e979f35ac2c38a549437114450d842d179e0ed2226c3d707b205dc226851703122bfc0874bd18b8228143994bcf8a0a05da5dac4b50a2217ec1dd43e38c1e37f41f183b897432e848864baf895a283a269cc3109a52d1e8b0915f22a63d1488c82990c8e08646364aeb8c9208645cc4135968e2bac09a8c5690c715944314bab97ee0bac173910c974b053c83c4ba185ce32fa5cfc95512d219644ae4b95895e40fa033c14f00cd2d8e0bb843b0b5a1042033c06706fd20be8698ff523c244848b88b63105d2e2e7f0822b22c923c61db83bb0a2e23c21f1c3e302ed2e161158c6a942301e4003800900d6284428e4b7f83ce07a40354b7983ce07a4304851d16df0a0c0354b6d8eda1da43b58c9e8d4719d439f86a28db70e648418396857f0afc36d4b5f80ba1dba539c00f03751bc62e887470ad21bc22cbc16b0456165a385d17323e6435c385912694cb1ffc2a0817694c3014479d4a4780a23d0a46dc0511e91226e26e8a72869b01e41a6487785ca305a0d4c079035118c60228630845319ec252860d045115562aa8cf90775212e325829705ce04fa417c16b14c920a62748b5e8353143c0d4481982c2162c26446eb90ee2f6216ac0d517b1086e23d8a3c80670b5401992fe8273194c09c870d1096086a167c2cf11b501d603a8b9e8d1b168c1cf8527148d00ae015847f01a510fe304843e838f013c11581c68cd3012c3c445c38c0a480a2bbc079000e002421992b9164a15dc07f87e7017e35d41eb8451089e40940bb457780f20da42fc840b14c113fe229817687a3131427f849c8427047403c800700120edc44d828d02ee2f5420941e3823604a203cc60b00f10546028804b1e7904761ec8e0a82370b546da40f38f7e34f41db409d8c9248e203cc079013a2e2a03cc09d224e2e145bf8ba516da013c5d08b7916de120c04e80790bee05ac172837d1c86206c4108819103a4c7c3fe87c70fc21fec4038b95028a15340ce857702a22eac1098caf044e08b408d84a701b6127426e80f2823709ec43c91bd0d1a03943b48655023a046c3348829104a1bac417855b03c6170c1e88624974b2e8406a8ba4975702748f54ba5813a435a5d0c09d23ba2e145bf804f06ee02743c38377179a17c25cbc649239d2e561728be2971718248f84b85a12e027403c91d096ff02747fd4b79813a46725bac33d031d2dce924903896df027483e4b35852a2cd25b6c605013a479257ac03f15e92d7685c8638943b3fec45fc22b22e5218e2af817684531bcc50e86d9067e08a2332c6a30d52150c62c4581801204422b8c5410ae1) (q (ReplayFast.packedGroup 6 0x1a6450f41338cfe487a02ec0330266061402e843105690176019805d02660614125853b036a218c17b42f38a722a4a125c2fb00650616099803308e211bc17d4133806633a402e803301d604cc2168a3d1566142c2db81850c0e132c33b8a770aae00c40ca86f106ba0c5c31b8a84832b4c4c371418580ba00cc0998ab30b6e10b451e8431086619c4075874106ea48549048f71030208644f689e3130e1c3c3a689c283034854904872b242105061ba89eb24264844370920482730dd453189df13ce27a43849214826700cc02e867103ba03ac3d388030bf217f4179896f16a603fc20984c7000a015c3a0839713de058422a8039064204e40bb850b0b6e16e42868141042a096c11081ab0e9a27dc1a9835d0562076c192813313be279c4d38965137e06044d7413386ea17bc90490090ca601dc4e1896912a204cc87f4141830a25140a0891e830b0dd47b78f0907e613447994141921a2454483824b085104e602e803312de0c8422a841300ae27bc07f867106e611642ea83eb027220140a0824b10322454491890700c24c8a0a0cb6d13b2277c4e789e7123e24cc4f2894d0b3a196429b8184827300cc02e867101fe104c02b837504b608843a68353032a04e43ea891e827320644848911122a245c4918907123a050409c481986ea1f52402c3750faa2432179c03300ba123417948038822105424680050b611e9e30580328f23194c4c246718ce2142427e8ab308920eac54a88630f2119c628484fd15661e4c2fc8a910a1213f45598a9510c619c23c9c1a310c6104202ec0330bb21bac02e837701d648ac175914080bb0ddc075805d2455032e1eb842d05f501762ec803301960174312c5ad05e614e42b68ab305870f5c17d40cb8bb200cc22482f080bb0ddc2ec805d006603ac3c98413082227d402b85f9076e1c8c58580cb077a0b0c8738f791dca404489f816b01662422161c1dd000217bc3d38219042220143ce87fd10060b0c312480386ee403c6508ee28f4f0ddc7bd479386ee176401980eb083610c4216869b237e1db43a68793244608647bd4793800217bc108880306ee17bc4c489830e121974911476d86ee26f44e2870924463dec4e1821905fa25f23a6c25b11050d563d5835480bb0dd41bb91fd00ba015c01980eb0a0a145c2288ab3082a104c2fa80171c59086e2b6883c80bb176401986eb06ee3dec07580330a0a145c559821b00ba0b0c1ee82fa85870ddc91180cb0e7a245432b8653121a248c161883c80bb0ddc02e80cb123e1cf680980b31dcd01764e7801107ba27d46f582c516ca164402e891e8dd715dc29ac0150f2500ce01982630d95122e02b886308260eb457e426386e60ddc8ee851121ad00ce1b9837523a200cc1b983770a1e477202ec05d129900ce1b991f301d60dcc8fa80e90066098c10d848b0a421754337448b8066178c531421b84c611545828b8f0cd900ce1b98377006647720cfc5d10baa174c2d685b509162d8a019c6cb01d646fc074837309fa142410d85f90dd6102c246855f080a218c37e84590f761e9c39e89ef00661f4450e899d134626444ca8929132e264c3b6874d0a6a067c2bc84408dd717e428480e901d61bac2ee844910321bf602b82bd163e0eda375c50909fa03a4375805708a20af420983b704c200dc1d680d28dd703a407583730f762eac01886fd12b1086e365850909fa086c453882f08921bac4318177099226ac07487bb06e647ac8938ffb0e5605ac5f085e712d1232e1b984170b262eac01889c5138622ae38489bc905f086c45380e901d620663dd87a70e7a27bc1db47a786e609540cc823b047227fc5d589a90532467239ec373224e02447fd421b8a1213f407483730762185c10d805704721eec50e89570dfb2754893421b86e6106420a821b057a08e43dd8a1d132a243c4ab808f1ff51bae03c8caa8d970dcc1ba91d088830dd42204395872a2462360c72b0166248a28dc16b0a3519fe33f89e5139618844bc467f8cfe25cc30e89768cff188c30f89c889a305ac5cf439592421a04491409182d6257c484809112ad03ae19380eb0c9a13441ca867d0a12143c2b58563971229045b34395864e13445f8853f072a19340d1869b01d6158c33f86bb86ee48a491386e1243d14fe32681a300ae295422888a71ad61b040a185ad194a17cc50d8ab915f90e5607583270c9a13445f8856306ee068c1ca81770b72145c4b390130d7643a21cac32717e2193407584d10ac614ec29c853f0a0a0ccc1ca893506ee43a4005909300220464773469b8a2a2c4233fc60f07b6180c5ae4563834614f40bb85b50a2a1c8c6ac44d1864e13442fb867d17e2158c2ee864d08621fcc2088005075628d2268c3270c9a2f3c2b185dd0cfe1c743928d6f05b60ce45f28a410c26146434d858d082230ec21e8c1905e2134235dc16b22811ade1bb8b9f12ba24ec4aa80611ef113461b983770bde134234dc64d064e158c33f871d0e4a2f9434d843117e11a6e193864d0ac619fc38e83770e4a290428c861317ca0ce416d8d6f179e0dcc2f787f3082210f41d58c3b072a3064268cff52242434c26891708cff0c9c326856306ee0dcc2c9858f0fe610441ad83ab072a4772193c3270bb219f433f85610c9a1c742c9858f06b519fe2ec867d064e03ac5c4856b0bb30dd41bb91fc8b63) (ReplayFast.packedGroup 6 0x98e131805b05b10c961ba8923033e247c32a920285b30dd44a8894d12961954386920e858b127c24e80090bfa10620b7c1610c16005c10a8cad011221a42618d0107da02dc5dc83ef206605bc3a38f8482df0dd418b828302de0b1402d8951128e253c4a686550d02482a162c37512460e5448f86552415098e4a1805b122105be01883750ede05bc7b940b188660ddc1ba91fb1ed60864219837506ee3dac8d1841b225e00041bb83750bde02c45cc41338b7e1d82058c355101502b609984330162174405683ff00ca098c0b0837706ea47f47b89087226a06145e2814f0e8206044a84263826610cc05884530b7a1744056837706ea47f47b89087201203540b091350a364382125c375201a401c7848fbf2016053c3958950830b132c33b849c816302c4099c0ad0d9502c6056806507fe10cc2188ab30bb204cc26183ef1176152424f8383093a035433d86770e8202c207cc3751e3e42247478f9901660e52058c16106ea1d74058921b1eea4234125913a816305841ba826301f206140588f71210e053c89a41859dbe046484540f986ea4382056c3ff00ca113c07c80ad051a04cc55940ad80ca113c0c282c501590b4e309867b159e1b4a162c5db07c60dcc8f240ad88020ffc20180f9015a1c14227846f00ca05dc2c6849d0cf61d744654263926e24c20c2c0f9089e0ffc23780650c360614131817707fa163424e85fb0771098e0c2840107fe100c07c857f06e6019486b861b06e646747688263093a17ec33d867720fa0ee48f98c7523e204642a486e11269098e1b984a70a82131419691f120fa45cc13d82950fe9092e0a780b0830b11441b98ffb01f202b4382844f0802100c1ff846f00ca0614111824b0c2e0cb460c8ba911ea0f941e38177067e232a125c18508a20dcc50e418580ca03e420083ff080615fc228844f0496186c69e826307ca15441dc82b30bf612742a182390309098e237843d06e605dc2c6849d0cf61c2a125c3ff01f201942278617065a23d424f80790e3503e6227837706e62fa41bb837323ba176c056870508a2113c201846f08660a3407c80cd016e13343a0815c833f247c489861d124105761bb92231dce489c7bd86c1202503e696583330a8a1cec162815c815b113c056828d016e03e40568403071e002a07cc06507fe02b4227828d156604cc218840106662a341dc84cd0bf6067c5c4876306a60ce407c419f86ee48aa099c4c30666127a056c3730802100c1ff8065015a2fc409991f50afe114422783730cfa124c1c1889503220b042a185450c260acc11c899912ae267c494898d01da1acc86c418586e626444cc899f131a267430e86b323cd04ce228840123ea19f424982c1143902f67eb8762816325244a986af129d02b61c5806507fe100c200844f08de05dc2ca858d17e2114422783730afe0e0c86d90011ed241fc89681910a3501961bb8373016202b403280eb04c647d48ee85090a1e13f41d691f31eca1cd48ce40b180ca1b2a056c37706e60854032805d016217d40998219015a32647b040ad815a01941b981330432142405e413386e601948f540b186e601948f58219015a01940cf8373042a02c405ec4fd075a3d92058c05d06e60ddc7b08013037601e461540ad842a019402e837306ea473c05685ad06b208647af8013085e0eb40dd853d0c0a4734335867e815b01941b9837506ee472c8e7821500ba08647af8013037601542fa85f700f2280a032c05d049610b4056853b15660194286850b017a0f6c21980eb06ea17bc058921b1eea46b4872913b05ca0a6463d40b1885a02b405e83db00020dd42f780b111621e34108817d05ce443a058c42d015a14ec55980650a1a142c1ac85b90b6e02f41ed80eb08360dd42f780310266061432e80b10e561de48d5913705ca25f20c2c00106ea17bc86f920d2266469c17582990dd102c61ba85ef0cba1cac0589136826710b4056853b15660194285838506b216e42db8431036a02f41ed83f1070e10cc670816115fe2ca40758031100a0bf44fb8bbd02660bac058813482670dd47df9139221e212c87f40b185d622ac0bf4065885a02b429d8ab30b7210c40da80bd07b60fc4219805d01d6106c1bb837523f63b549008f6b049644bc0be880b0f56019445280b12006015c05440bd82661764056853b156610cc1c2838707120174075850b030a02f2048c37521c644dc048900a817b31cc6208c070179061633b86e3157a0d7418b89f2826719c4056853b026614545594133826619ac056853b156616e42cc83af075610c4478835908660e141c38ab90712017407582d316da06140de87310d7627ac4b389db13ca27844ee89350aea117c298819b08810b4e17e8088830b14ec55985b706ee0d641c2805d01d61a941388031049606148a286c30ed9092e10a8088830b0ddc2f782b7236e0bac3b6413380ba0b4c62040ad8866061405b858d0a7205dc2dc838d071e28d42b6805d06ea04cc1258a770a1614345588c7303764cd46b68243015a19fc80290dd012244c2125c5d9026702dc1c6838f0b1a061429c81770b72106c02e8377152a1a6c335824b0e760b64099424b8cd614e454a8a350496033415acaff1bb1092e1bb87d100ba12e41b7867f07aa31020c2c433016e0e341c7805d18e606ec0de822106ca097c31e86410c1a)))) (q (q (ReplayFast.packedGroup 6 0xddc90f407780ae01da069c01d017702ec26183d9066627f41c940bb8176068c3c98863089e2f7205dc6710bf217d42fe8b610986131c05d83d715f102ee2fc83b8812b024404a8671017634f43df83b2817717e40d1866a815b05046b5409f8262045204ac091003a02546b585f901e502561bb82232026025458c836d0c2e01740eb40959a7a024600e83770c06040c1ed860f07260e5c00a8723145e35d42da80eb00ba2eb41818473152a179c1b5845102ba48aa039c23f070501be2fd8a8301f21a82032c3731ff5007600e80ad00ca0ad42eb809106e601bc0398bab00620dcc1ba8959131e26dc04a8ff306da2872039c06f015a019415a85d701220dcc0398031175603a4695837306ea027c4d4833d124a2ed48e8409f86ee0dd44e289b713761ad42d1811f11fe13ea039c06f00ca02b415a8d2b0bae02441b9837711ce06440c792fd0ba20c7c1a9833d175626a44e289bd13761ad43de8747138501be00e80ad00ae02ac02b801d015a11ec0578087003a02b403282b50bae024403780e903120d54291803106e60ddc1ba8bab136e26ec2d184f7110220e4223406f86e60dd448180311756263c4e289b713760cbc2d18447105a240497c811f0d5a1abc4d489c1067a0b34158401d815a019415a85d701220dcc1ba831300e6447c8eb801d00ae02ec23d889f013e01bc8ca82e901a60d644dd895901e2002c06a90d0817702ec00e8057010e02440568065056a175c1b9837500e6475c88f8dd71ba60c4c1118001232a034c17489b71376168c230844310ca02a40b484e710161f840a5854d0aa60b143c5878f0a4e26ca069c5d7006102ee04880ad00ca0ad42eb837306ea01cc8eb911f00620bac488401d812202b403282b506e60dd4039911f06263fcc06c801d08ee1e3c1fa82c50a92297405d890902d6434406a810e81770194056831301b202441b9807306ea3fcc15a801d0f1e0b1452e80d3223e175c8eb919505d211dc1fa854902e60d641b98375050e03bc08990d0803b0c4c06c809106ea0dcc0398ecb015a019415a85d723ae447c6eb8dd306ee02ec2e98565039e00c44db89bd137626cc48884610aa6007c00e868d12e224b4074884281770c4c06c8c3701760eb40ab40bb817602b461b831301b202441b9807306ea3fcc765854b036605cc00e89c7011e256a0b9c927011e24ba06cc47b11a502ee61b809106e601cc1ba8ff3062603644698065015a0ad4048837300e60dd47f98c3701b20d5429183131d96175c8eb911f01a606cc05d8173232a0ba4018895882e70dcc1bb837502e6023c0b584f7138e276c44086ab079e186c30e87ed13b106ce039837301220dd405691cf00ca3fcc06985db056a175c8eb911f1bae374c1bb8913122e242422e816b0d1a1cb4491819f86be1d1a0abc065015a02441b9807306ea3fcc06983131d960ad42eb91d7223e375c6e9822306ee3d7c0598913122e242422e816b0d1a154c0ab8ad1120e0d7c6d440d9862602441ba837300e63b2c03280ad223e0ddc22c847908f610bc0698f5f0166244c48b8909033e149c1e785a302d629144294073815a019406c82b500ca02b41b982d90aca161c203836d0626175c04888630a460ab404391770bf6183c1da930b0a8e152425080d5057a095c132832500e608dc5d58031063e250c4dc89b71376270449689bf12b215f422f876b03650ab603280ad05590b661b682d886270ad4056806506de11dc18980910d950dbe03280ad01220dcc1ba83b523a10d6611180010bde17221aac86302ee16341624325813e30da189c36d07ca218c16cc19d04710b565d58031137d0ad60488bf0855b0db411c40d988ee0ed2048c0ad00ca024406c83850769098e261886281b302440568065016203642b282c481b301940568433012202c41da83dd070e0e2415680d906da106c13142ad833a16cc15a426386ee0dbc03bc3770bde488c7bd90131dce460410c81df00ed092e5ba86dc833b29540a0c5f922ed04e617e8747062e21a2069c91b13ae023c4b040b1851a0ed2048c065015a02c4218843302c2034c2eb837706ea02440c282c500621d042618385156616640a081391882096c110835d039e26dc4dd8943138626cc125819d0ed2160c293845d0dfe1f64356883709e9092e1ba8943138626944e08683226e3dcc0a79088839f073c17282eb2359073e887816f85ce44ea0a0c375130624f44be898702761c3489d409180ca02b405884310866034c2eb842d080a101c2b288630986050400380790936035419983ed0bfe151c1f78afd02c202445438a8301f30c5c3a3409191ce03341ba858901f2092c4c081391882096c110835d03fe073c04887d5072904e660381388283101c24c413986260882069c215086621a4138860b002e32b404480ad00ca02c42eb8431085a05840b78ab310c606140188741180e0b14253838505b20d542fc85fd081219bc25280d505aa034c39483592066098a069c28506a6301c0188375155a0c9406980cf192a08dc15680af166e240c09c81410caa48221acc3750e5240cc0c0892286ab10cc05680650162175c10a886904e210b4218816f10c6061416284a705b20e143058017195a301c3a0803102c210640048057159a129406786ff0bf62c1c192c63904c60c9216cc3751ede3d4c7ba88791ee5) (ReplayFast.packedGroup 6 0xcb4517899920263b9c05987b51efe1abc4cf402180ca007417d860b013217e41b48b2900bd006e0328377003e000402e86eb11e625b44948ee7003600844878b29132101de30980770133026402fc05f013f019413e8377003e000400e8017107a02240658c4116d608e46b683d51c4e25b4487899d133e24a430f801b1dc5017e032806106e6000400e805d03320b240778993121e005c2338b6b03fe090412d883d10d225ec1a7805f2646268204cc065003a02544f782fa812b01943758065011e11a4044408f88922a4203bc613054e01dc0478efb1591023e02e89ef077101de3098065023a1bac15182ab054e1ab40308377003e000400e8077011e01740cc83b901de0db46fe89931332243c097844f187e06842338929032e05dc4d1852b12ae15bc2d280ed0ece295a047c01d06ee2b244ba890b06be08ec177825312e225ac02f82e71ea901de03281dd11b10186030801d107a01961bb8373003e4772030c01d01d6193403084150892113c532832d0472007c075801d0c9a018420a87ff0892113c0008a651322105c2d78543133e01dc37583e30a660194715407780020ddc1f1853300ca3ddc89e81611272423a032c0010c3a188c4ce824912d90186075837706e6007c000805500c216142b4840d06da0ed411c854102ee0f5c1f0847f1fea38c43fc8f6080c301540048005003a03ac382801f156e112422780610ade176c2c7859100ca30dc00e837306ee311c4fb81410d6e476c808913f01de05ac04f90e680cb000400e8377132626844cc899b127e166c2ad830b104a23ac39c865902822f5c4bd4061800200741b9837702ee14cc2a28617017e204c08782391fea44844ab816b21a5007e00e8099003e019403080eb01290196056845100ae12342094061803e01842c7819f003a026405d806480c3007404c80bb00c20196000837317561ac2030c061188e019408f8253003e007404c80bb0472050411d8617067635d40098c2b09da076424781eb1a5d01961b9801d013202ec8f54061803e007404c80bb06e608e41b6805d091a284c07f833b13ee08ec12c811f23d5007e00e809901760d6c00f854d0aca157c07c80610bf2102c99f816700ee019411c836d0fa2017427e8a1302ee0cec23e823b04a6047a032c099003a02ec1ad801f0abe159407c806100ee153420585f9267e059c0c88001132626544ab89a10cb2194c4bd899d17ae1204487808f00c901de0008373062234941af8bab131d018600e801f0abe02642b280f90a9a0d6c05d800100ee105402a87030a22059c03081411a4a0d7c18d899312f6195c4ce41418002007408f89f70281018604c801d06b6007c2af856501f201dc20a800900aa1c0c28887bb00c213f40bb80bb000233b423e87d1047201944ca808f121d059e000837323de449486a89cd1ff10186000801d12ae25741af89f702ce1d0c4aa8b9f127601847c34077803a02641ad80bb06e62eac00e835b003e159404c855f0892218c27e82d30eba03e405d84fd0a46000400e8377006226e44c789b5137627142bc8c37047216943b389591166222c196819b102227042a480770d5e24b423280ed14ad007e00e835b013202ec000837306ea2eac01889b9131e26d40c78d6b0822105c0ba844f199e00246828c37138a127c4888be10ece16ac02e83ab12e226cc00f817a831f007404c837301760d6c5d58031136a00044c789b906ea17f40b9849d08a2333c623805d075633644e2807712e226cc4ac87670b561194296862103360dea0b9c4a30012104a04cc01d013220f436541578cf620c450a407d802a01f20aac05500f902660aa86cb098e0264265874106ea00c40c089c282ab02641ba81ce823f007408f81550caa19644e74155803a274c32b89e68283264c4d08653133904c622584fe823f00744c3879112fd03c617d883d144a1c6405ec54107f5023619f80bd187d01de1b982d4800301dc00e837306ee0dd48e891dd01e215942af80f91ff6000445f403381aa4b4a000c37300ee0dd48e8837723ba03c400e85650abe03e4019844910c613f47fd91270ad647d42a6822300022b2460c832d050e27bc175919d0062305c04689108067088c1b98a1d159200cc1b640f99ad6114405685f9267e1bf2078c37300ee0dd48e8801d01e23fec02b896281e301dc1b98223117e467407880f385ca449a078c37306ee47741ba91d1159200cc8ce832d077a185c6fe8c19050e077400e826f10361e746388bbd1da20ff40138d75016612747b285fd02e9034e2e885d309a901de03b837706ea47f406984a7099648449048375210e0ddc8fe8099242a46a406cc27b10f1034e00e883c813300741938095885600245e240918abe0bda03bc07707b203c203bc0d300ee088c048809501e203e41eb83bd003a03bc06c800106ee45dc70b8ee7202603cc1b681d7087a113c37581dd007240cc0bb90931ef6089c116856f0e7a245448d891f004e2414232879f0f42046497d88a921d202643138d510b4e055417c8b7e81e70ddc069807701f245dc07940f9803a0ddc30b80ad01e72c6480940ef8fce17cc6ef40778122034c06c8095003a017403b87e707ba1cec30383070cfd01de111805d1592024406980d901de03c41d5801d0dd601dc20940ef81de03c600e82fa81df00741eb821a81b3)) (q (ReplayFast.packedGroup 6 0x13d62da8b1286df15fc5da434f8c1e0d3a03bc43300ed0d16262836e834b10b40d24133868a04ca09cc59302710c8e2a0832289cf174c44544e58cf6292a048c43101210f4633d83d0859f18145aa425584aa0b3a26cc615169513563028de28247180409142bb8c2a2aaa0ccc2bb03310c660288318848343c47768241213113467ab8c911d81133600680c5108113264358820898302d4297810489372b0c50b84af2369126658491b2891f183c79740e781ce1f14113448d8e3a29043924481874a2e62197c04f065e230223dc7fb0435043608684a0816b183405a4479850e296223ac67d0ad61934004800700f210ac20c8077086212740da839888e716d41d8845688df01e40b1446781660f240ef84659aaa08da128ca2900f2225433e805508a60f1c12842179e72283c88a4015802a085c592445f8c920c9a22ec6df0dad1166324822c84ff09fc11a44558c9245421f2c04b1e050d8610c8360847b0f9411e44538c263f5a07ec0fd18d6009c21e8223170d111e957884f09d21ee2221c3c514191106324821902d90ffe27883fe88770f1453685e90ee110be0288cc4885301543268429082a10642b483ac885301542298131075a1fca212d0eb101e43b2068c2931a920342206c1690225102614b82f6880f192484840c3895e030a1ffc87510a220a400282f3a4a628145df40778cfa10b42c6856b05e6002403b42f38ad62a845e282f307e716dc5c443f1a07e30243ed43ef887a106c56943ed8a0a049c00f43eb979a0072058c64d14aa15a45e784511ad614fc05843e3a4120f86324801c879f014472943398be6190c00a8433194a085c0ba42518ad61934128869d02ea174c19c43c78bf615ac1e3864d083237d41d8844f09810f1e27e8b428767155c0c243398ec60d4c19c877c857f0bd415f416394022f1433e856b0c9a058c28485630b1e1c945f2871c875f19248fd43aba2b6185488243a5832e202a192c29706490e5603c8a268727035c931438f85ce0e2c04a41ef846207ba1c6c4af05b90e2e3f182f08713443c54e90b0870f0f141c8437b85ce0bc21bbc28705ed0dd60cb882086e7011400e436f8cf60f4437a857a86c308b43c68cae86b7065c2e643598c8a00721aac78d04590d3e379867306e21464369433fa4e2086a197c1970fed000600084e4864f000433441c78002071a192c00121910c860008884863f0004443431980022c9a189c00109b10c460008756861700043d743078002329a17cc0010f6d0bde00088c485e3000492741c580020712177c0011cf50b660008b2e84eb000413a42d580021e12166c0011c5d0b260008318858b000432742c380021bb215ac00116ad0806000820082db00040b642ad80021dfa14dc00115b909f600090c684cb000461e42598002383212bc0011c31092600088548483000446a423f80021dea11bc0010eed08d60009272845f0004966422d80021d12113c0012509086e000889883ff000492a41e5800217c20e4c00125d1000e00080028367000444741a3800208ba0d0c0012505067e000927e8337000494a41998a6e0792008c0111bbe0f7436883b6832f00043c34191852e0a6c858418f8a2212d406a8a4882f711d417d4111822207743e9415b83da056a0b3c6150daa2cdc45681da82c313a45e8415d878a2a8a0adcac9020a1bcc30082591475050627488a0825b004430983dd025904be000815a825b0ee414f85150ccd047e02284f0823b005c3058a39002e182c0928235177d043e0008297118a1e1c13887f71726310a014c1dd005103e600087b081eb00042118cc281df00049a48b3a81db13cc13c8775207903ae30a86090e3607b438c8b0c819b18440f6863b0aba0f9a05fc0010749027e000868a8133046407a409580021d92047c4dd094e1cda040c561099101de33e843b0996130c32685c5171101962d68b3080c30004975405f8bc604b202ec295007b1a540e4402184563e5200fc813021d007600087888037181c26692b88003007c2ec801d000202b46b5845100ae01742fc8413076e16b429d801b097202ac1a08021007a05dc2c585670102284c3cc403d803a0004056801f08a235ac2fc83b700ae03ac45140218002114402b801d015a104c2a680eb003e1894010401b803a0004056805708a2104c2a68d6b0bf20edc02e80eb003e11fc00d802113ea387c044402186e60ddc8f191db22423d8410c8ba50fdd006e1bb8373003e1bac8ee4001803a0194161803d00021bac066400180ca0084030860b003617e41b48000803701741dd4001803a00841bb806100ba0db411c800100ca00f417d883d1332006c4c6890f0586007c2fc8613082215c44d186b50e7a3e32010c01d00ca0b0c227805f00ee0cb41ec8177007a1bac010801f107a0dac2c7815c80ef019402f80610dd6113c00e82c306e6000400b80bf05f620f41b0823908aa14cc1b5858f1336264c48789990ade00e41908b6d0282166c2338425125220ac3af40618036284c04f405f803a019416182f0807b019400e801113ea03bc05f805d012a09f2010c377003e0184915401b803a01940308377003e008400d922a804300443f389f507ba03bc03c8449017200f200dc0650042006c0e688d8803701940108617011e1bac066807700c215541bb801f00022ea400d89a3121e) (q (ReplayFast.packedGroup 6 0x3f641618fb28103007c7f5801f0922013407b902b0ade3eca026c671051a02ea00fc01f0ce202ec2018433051a15d4026910522ba445c85d91510c8e0c42034cf3703663a8a026c01f02ae19c405d84330aea0a342018069009a43348e3916d0c560bac09f404d809a0ba42ab82c50acd01a69219193239218ac1924033876a159411e401f80d200cc00f86130cf6063c85d401f8066007c0409117220a456c425915c8067007c03480810066184c33d818f219a184c33d818f233e431411583188067007c019804d22da08ac2b0803301024722019c08d0a220204018801f047201a4241839d05ca04d48c8822b1c822f2c143803306962f4c2d284fb1076240414d832a826b3c842b99192811b0204026801f00d2023486190cf0456467c299408da1ee3c84862401f80d2185c046801f2175023630b8069011a433400fc511140e0dbc6fe933f15761d4c276844f07fa152406a801e811b0204026861700d2023406a8134811b020430b8069011a013430b8135a33e0e3c87c408d8a22281c042c36f1bfa4cfc55d875309da0ff422784de80d3020403486ad01ee021404681350aba172c88a4135811a13942e58773197e440a046d0fd174244b2042c0e900d2184c287867b0276020407b823902d6051c27280e90c26143c33d813b0d5a00c424180790b9602141dd85ff159e0c0420587731682127465485910b1e02340bf83310f7a04d20a3c239006228745d58b1c827734ac12540f794a619ec287861309da17ac19681a9010a37f43a984e707f901a607b915b010201a407b91c72322156c92140f7810201a407b91170592154488540f780d201340cb87f701ee2a248b640f7809a152a034c081027647cc03491630af2446a034c13b23e601a42e5923a80d303a403480810a2a185c61580f7077234bc1b68541087a127c2a6817281ef03a428a8069027602048f98c2b009a08fc98f823525f6095c423816b0c2e13742a180f704a210f414387d11aca076c1de84770bba088c15980970bfa085c47c904b094615341668b5f038904ee074808100d228243ae85150c2e058c0b88147077234bc1b68dfd077a176c273843d04fa03a40348617161600c40b5854304ae068c423822318322ea41588353266e0b040b9854d02fe1abc5a2813b15510b060038009190e0a4a0a3c17100f203a403480810c2e058c50484dd09fa125c13e8543028e10f41d680fe84fb172c8ab8579222905c607480690102185c0b18515185605c41dc8d2f06da0ef42a0843d093e15340b9804f222e0c1c3b787830ee505ce0b582cd038a1dbc185814f109905c661584dd02e2051c027835901d2013c040861700d2058c28a843f168e05cc82291151e72090625d8a0e82e70a640748b4700060b4c120414789ba03a403480810c2e058c28a804d02d6150c12b827d046a10f4423828725f61f743e88d6503b60ef423b85dd0446025c10b88f9056617f40b9854d028e412a159c2c1092a104210bc35f0cee1d1c64e86e282e313f426e8c2b01d201a4040861702c6282428a85f50bee182412882b30892218c0bb84a3094e1ffc0228b47042e03a414c817104820f3475742b38c2e1f4427583bd008a2d1c0b890451d4a444c25d8b0082e303a414c823f02e20902128c5f50c2e01340b5854304ae09f411a843d108e0a1c97d87dd0fa235940ed83bd08ee088c1bf8411012e15340a3c2cd16be051a0b1cbab02c60134183919c82c744b42a8910c810319f4326856b096a0acc040825108de22540b18009082e35cc20d83b10706129c1e390d68567143c249845284a309442b5864d09220204237889502c6002420b8d73083610f41d88383094e0f1c50e81a32255094633e856b096a193424886ad056602042378895069209440b18009082e35cc20d83b10706129c1e3c04f207d094611c8a1d0d5a467429f9126810315ac128864d0cfa182442e83c7000a00245e28a010102123439f869f0e92091c0df4579809e0b9c3258daf05e220841118b7285a7234441a4069801e01a20abc671017610cc2ba843101960b4c1098ae1070a055a201c0bb0ce2032c06a84030bf612d413184a0880703541dd836f0806002a146c32d06da113c146457588ea2f121efc44907be1f422b9c04d0ae3192c00e456f853202548164567a1ee212c87c436f800e0014288818f1bfa2aec99f85fd089e0dbc26f88628ac3192c299455d89ca446a2adc04d05d20b122abd1910aa243122aac67b0bfd154e51f863a8aa30b9c02783068a970b9418344918ad6193433e8617058206a403c84931402123424881628a8709f43f181a28a7f2cd40b58b1a8a7b1ba410a830e8a6f08ac17382448a670bac1784531852e0f4e07c868f017d01a603483d2872b0a5c187411b8c120ab2034c6170ea607ac638839503b20cec1588d11023601a21e9c1eb07a6185c6388c1b03b114b614b80948a5706f485281be88131024609827114e9149e304852382da23b40e3451b837a31240df4519a442079226fc549003d0846410880b05ce0844136821509bd1456276801318c2183c0f681d706760ac41ae82c7266a0d8a282c7a5046d033619480cc89ff130c2cb44d588b615ca24dc67309a9119e1bc849a87db011c233415b8ba60fb2075c15b01d501be2f9806e811b16ec04642138c26084a27bc07915fd) (ReplayFast.packedGroup 6 0x89473240ad8296096c011c275080e3dec32283c500960bbc24b84db0876103c2d0924b108e001422d842116760e0425984650b46012c0cb8821025e2f1c27c8881106e20e422283ed015a21cc011842484eb193467e839d0146011427d425b84b60f1408f8d8e84b70f140ab825b10b6014478b414b829609d41bf433f867e233a1bfd1b70c9614b213ac14b06f209d4322864b025e3e04774804b078a102c26f8057202d09d60a58cfd1ef5052e0a582750c96120213ac14b0a6a09d467e8e5c8297052c325837f215209ec325864506f2047c1e183c507d23ad477e82d5101e3bfa0a5c53d10c209d467e8e6f1cb2052c72b453d90c233f478b8f2b1e2a052e028814b045d144667e8e5486ff192c1bf848189021444764437f8c960dfc2888e6f1d6a0b94025835a86ff4154795837f13f514de028835a8a6b33f478d452d99fa3d5228acf0105363caa288c3c5023d143e3e2928c8a130ad47de436d86da446a01dc1bb18e6090c01d439f80a20e7a27fc5130bda0f5436b44fd8676044a17cc54d05f10ff61fe814689f7398c0a38f6a89ef39e40a3900289d711f431d44e79f6a1bbc80e44e5856a0ab457744df8456013c435829b081e1fdc7c090ef0046072a26bd0db0a6e3eba147c22f046a0b9c147425b8096216a123c25b0c9a17fc11082470e9a1a8c35e871e89a319345c485b70ac513262688fe6888301e422085c7099111065918fe108822fb2264c1c117163aec04a9198898f192459144b58c9a2f9a258c04f00963c1a255c21f0375127e32482b4892f012c2784495892a3fca019c0331051125619291d4889b01541d9440d855a0ad485a424b8ba6092a1d9c64d11850e7e172853c86170ad48a042f59ad20d8408e8b5a853f0ad42918fbe853b469c803829b241d09de17381a4842f439415691ac82db1fdc410827680c308ac324816d11da0182066c6050199084e00f829e8413182417a41c38196084a0d2c649042d04b600f820881eb007c09640b3803e2bea038c01f00e1025e1ee844c80df135c24940478c8e03d2011c4dd050e08dc3cd823525f602cc011839f004e00940e18117081a025a011c287008e08dc3cd80b301360c2c0e18169156a008a032c6770c0e132c1d985ff034a0244431806f0a8e019414e428d8c960a32249c84710a223ea248c64b0c923e22245c6491f0d1206325907488f32d6c180446f898e15ac2ba83f309fd05ae001816a88cb19248d8444f8c92192c8ab43e580a20f92224c6490c9648fa21bc4550039104e73386471cdd05ae428816a88231bcc33b86a1169e1d0a205c64b23c610ec77444039d1a0cdc74943fd8c8a17f415943398bf20ce200ac0150a690fa677883c523d1052e3ef927d02950f7e30384cb25710f1e325818e8773489400e42e98a920fea0a5d2ab05d215646d6826f08f2052a1c7c047071d0ec60cb8b5b03c90e3e0598464802b01e40048ca50866005420b436f8c220dba1c5c051222d0e260258f4886ff49f44f843758a9a237a1b7c677157d0db6886838922250d86324923a849715a4125417d83ca054c4354149800e0024175805102fa18a40a443599aee4b5c0be4351899209ba1a5c05109010d26211804b0b410cc68d68f530657192c193400d818a003401d42f9844e49f4174826f0d9e0be2191c4af216d0c7e32591c88633192c91b427989e6153c13c41ef8c2207ba188d03720790c1e2a9863c86030c9c7ac42f585061aa20a2c7e102890bce22880110dd613da12bc0d504ad094606a825085b32a6c03c889485a7077c0e342cd895e14620bcc6170d2d0046008807902f1050e3e888a31ac900461ee80111572032c0a142c98c1e215a0a1c5f902850b1606a8dd8858310dc1f440678846019a04dc04701350aee1e1828c85670f14146c1c924ae0e9c6068aa2828f0f140a3427d8cf6144c15d41118556044426c4275878a055a12bc5131599094630a867b0556144c255409b8166026c11f41c58c920712125c057026235ca11eccb90951085e02587ac81a30a4c068874e83eb156495941c580960d82029c4332572133c02941b391460fea0d4c2e70341068e1ba837c831f48c4116417f89622ff20b9c2d90432202c0be4171809621aa047cbc5011e280208fc645095e1d541c0843d108e047c42f416b90ea0bca0b1c049045d055e2578aa2828f28340f2413f8792103a09dc4af1e4d04d62578f16815b09d434782f6806f2e344054033904623f200fc03701aa144400f803308a245dc05683b50bf60c8c2504033806e144400f8451033a00cc0564037806e143c00f861322ed03de32591f481772ecc116409583be0182042c2e705ca430201bc037222e0144042808d8ae2472201bc037011a431487b8297012a021487c408d806e02348c88295012a0214921408d962a04bc04280952325021600f805708a215ac6b9404d83ea29ca01bc04d010a185c00f805708a2229c8bb87d10c8a17d42fe84dd09fa142437e82bd0abe4614209803705ea23d42c981d90dc60a1c05d85cb23e6435c046919c817748ec917831f247102368f2832123e102164598617003e11448bb83df06a2142424540818716067a00fc01f0102035427280850a222f148158fd91fd614b481640858806281c06a85110c2e0212040c081003e3f1a040c081003e3faa040c01f0102))))) (q (q (q (ReplayFast.packedGroup 6 0x33f48fe4023811a3b1404680230162182c72f845f1d9d02c612d808d004602c47688017008502c612d808d00463b44734810f08a602c418c410f9d2e012c7738edb023a065c40588211d5e0b941be81a5032e005c16e809c820f37641798189020e38b40ce409b8c960842021c4750086080a046c08d0046182c1f5805100962bc2046c10f011a052c103809b009e012c782409b832e1fdc7ac8feb0456026c5c2843d0e4646ea103c0b1039718ac180414b840e043e046810f0046052c0e580ad0482114c0cb87f71042102492090a706fa456a120c1cb0c5609cc027804b1e260b9c19841cb816218ac139804b0481052e0e082af096228740cb87f703960a5c0a5845323e50abe00f845100ae052c12b84531ae6000c0cb854d10ea2084157848915da0b548f942afa3be41e415791e0811b023423c420780464672101c67d08ea11bc50040f3a2aa01847e540ad809e0f92046c023021e023405680170c9a03cc028804b04063d1c14b820707a5080e0258051044a122c1988203012a3d02079c0f31b1e005c0cb8d3920a103ce00b8197104202741be8436813b456404e8d38815b41f48f8827b04ae03cc1ad408d815a054c056808c86ff0c7c1a0c5231fd505fe323847b02fd02b608780ad009618ac3b783319f16068479240ad815a18ac13940ad821e008c056804b1ed23c747b3864b035102b601180ad01ee028a193d1ed1b8e47ba177d1e323be371c83c41c388a2070c6ec40ab88a212e405583410f31048e1ed812284830114065862b002e11446ec81c3048209141738f8e8483088c0558f8d1c3e0e520a5cf6500960e940a5410f821e054c1d8810f8482096c1618017021e0f8416ec67522a20b941ad827110d23104123923a859304e43c786a084b7090412d864904e60b0e028827580963d0a139c017032e084469c915c84b73e1c025862b002e065c1088d3922ad0906011825b0c92117c120425b9ec6012c1f5425780a2012c79d424194c200720a5d1f504ee47aa056d1cf1ebe18d40e24047802e010a011c0470046181430485f3015a007c0a58f871caa39ac73186490976215a0a5c047064e038e3248ef2815b02b47c38e611caa39ac732864909762a92056c04b015a028c2788649108e3a547758aaf1de902b67478edd04823b62023c023008e02b430286090be6038c7c3864908b207941248259108a052c16e8d3b0585052e34b8f0c81c7007c30485f306f2012c64480030c9235a43f58b9a815b008c30286090bea02b47c3864903ca0074422804508863c7c7b991d91ed902b630480790bee0de40258c89000619244288847015a0f14450838109ba129c25087ea815b170c84291d92415011e0118609015a038c7648e5d1d163b1c0238ec281c71824071801f0c1218ac113881f064e3e1c72a8e6f1cd62e7473140e381c6095a023c4bb008d038e0718e551cde39ac20981a8815b008c302860900f217dc056831f0296007c233851918463d5c21191b882970c7c1bc88711546119c1598330815b008c2fa85f3015a18ac00e804b04b6229c28a40ad8046182403c85f7015a052c15983c50c96192424884492146012c25d88f68297052c7ba8f1f1ee612440d440ad8c1217d405683c504e6124405181e5008a110a139c04b000632244238fe90bbe1122056c60923fa2c3c0568f871eea3c7c06c8f72815b1824587804b015a283c38b85c28243001400384848047008c090827504e604840118edb08a63a5c164864d05de0c6677c832f1cfd0bbe02b90608593007c77342759cba3a2c75e801f1d7e12bc5078ec284e7008c09082571cd2012c13985711d3109ce00f804b1dce12bc50785711ded095e770832b1cc108162b582568243008c09082051eb2012c00f800310ea211c83791b309321c5c1c0848723760ef426e8a70840b3d4c025800308b2469a090c20504e6114c13a81211f1a0a5c103819f0f9a08b2161c01f1e7d04860cb801d0fee20840908f8c84eb114c0258275032e000c00e87f71042048485387171e5e183c91a4275803e065c00e87f710420484914427380463dc4011826f80960f8a102c023040a3dc4792825b9f1e192c12d84af0a3215c402882c91e81096e00f8f7a840b008c10242298a2608a2102c04b0296007c1028003064e3fa438b848f063108169198326815b012c056414ba44a0c9a056c5712119008e01180ad040a052c72e856b1cb20b0c16a8e5704ae39b20a5c205015a008c025814b0e2a1164761406f897e0024037414b8ad604bc75782d502950816056802304b6291c102425b815a008c025820589b60fbc536414b9d3e095c77c40ad815a39a405680e399fa192c1d140ad804602b4248817d191204bc02280511e5a03541fe40ad804633f418f812f0c96191402583c50906125c0cb84db081e10ec53688470fee208426e85a3000a002420e842107022f1c2538525094213e433d887d1c9a39443c54023815a00fc77380ad007e008c056803f1ef600fc0048379009633f4322840a815b02b40718ee682430a5c94382050395038e056814b0c92191474b811f07820efc73384af0096125c0cb822f172a21d457b88210f8a10846a684871d8a13742718eaf16e20b940a7928d04de038c1398287022e04842c08c6719761f620a5c0ad029614442578cfd0c9a2a8c41983c31cda) (ReplayFast.packedGroup 6 0x15425f867d0d3a15ac2158d731bea106c21e85bb07e22c8422b8051160607f475840f781b2004403180f7089209ec0b7844e81ef004c07b809f0a460ad47e4814b8296450a07bc0130a46120c04f812f056a36f46ec8fc8813f09ec04f40d981b2093c00840d98022018c009823d01b2097407b822702aa49f40bf425d80aa004c21992b90516033c069862b032f065c2ee85910952098c00982b504b9098e22b82cb052509762289134847b004411e824f80c611345e6801302c70ad489341558a4605540b1423d8c56036400880630392089c92b927d03320bbc0bfc32723e205fc8fa419980aa004c2198b2505160ef40cb823c81b30044031801309060364514844d179a055615682b51b41036600880630c56004c29182ad056a03bc7fd92b9094e3f347e480d91f8903be00982c521ae03960aa92b88023004423c80e508ce0664077847900220c7c009852323523fac0e5c12d24c503be00880e508ce11e407781998c9a2d6c1168259034a4442072c47900aa004400f81990cfa193434e856b085635cc6fa841b087a16ec22b80e5235610bc88740e598ca0fc4590805101ca3a920ccc01f235203be18f84790026004410d822d24e209640778ec5068244640fe817d955e444a077c0ef223103960fe91128023072c00880e50dd646a2072c01100aa004c21980e50516065c254843d164a0ef45ad8a9e802303948ce802300222d6c0be91a881cb03940cc81cba336192411682592219066600992b916b605541a04103820603420aac4c3012210cc09884a904c6031c0aa40e5803e03948cd9195102e3d42072c023001e010c0e5409f8976086c132809f154603bc3e083c3033203920fec25d002607f45d18c73049e0032137c0d51019097603c880c84b705bc121424780e2498a121c5231f79090613d84bb10f108e65958bcd1b1e192408f83c51de5032e6b480ca846b12bc0fa422f8c9244fa112c013095502360fe8605099a0232105c6bf03e908166ce86c7073107d66008c230c6200720e2c4af034b308c3eb8c00800718ac11682590712000a0d1c0ad00390676028804b1e2d065e2028bd5019f0e5c998839a8197062400e4011801e182c06583dd00222ae436d8adf0a8a0974067418980a2012c79f41639bb23fd20adc8690e9a31020a8c0170c16146c18a8cc719a20e6a09dc50f02c503e600f913481e70f1414640ed878a03b204ec1c101f208b412c88e2809b01ac10f804c811b003c0fe8729174631cc01d824305a22b62037c1fd09821ca2031c02300c601bc2f985f5114e007c304860b011a19246b4882708aa2f343f58e20811b01e400785f30bea229c00f860b045a07943c688230492023404e82191e163c1c09d8f00813b2e64112408d9f8a3e7c1be8ae680df018c30286090c1601e4011800f1bb2002c022806f0c920234278884701e602747cf40f3846a201c11581c703ba1154172816f183e082a04ed0191ff22abc573408da10a44cc0d1920a80df08b4051882304923efc7cc837d2015018e011800f00c601bc07a8011011a0cbc04e8f0f093e3c0a04ec827052e012c7e382e50dd20864811408d81e60b940c48f11038a409a037c06f00c6008c007808d0c92010c0a8915100a205bc0cb827110d2310484e82f504f619e4123809c82a32cac046c2c30046028c0078151032e34e489a406f8c560b0c0518023001e15c415a913a80c7008c031808d08a61934037800f1eca41f489391f305ca06245bd8ffb10420dd452a408d8046018c037800f17563d9407b91271a721f8400f91f523ba07d483e406f8046018c0378453001e01c46ec808d02b6209c0c4c1c70d1e05ba0adc225065e456a046c00f0a460ad4112406f8046018c00780711bb200c40078071001601140e08239003e04bc037864b1fd248cc343919f1f1e4574257814f0456056c1728bc90d8a2b02037c523056a15c47e6406380c62f34011800f056a01bc0318cfd1e7501be0318b9700c6008c00782b5223d018e046819d00c601bc0d281c1025e3c947c18f350786047c7bd8189112906960318023174609c47a1816f85ca14da037c063033a0234011806f02de003c29180a3008a193419b8f7702963c320b7c01d008a014425f8f4080df008c3948ba3042a09c415b8f4280c7067404680230382125c09781a519fa1914031867d0bfe18640b7806f040a43c20b7c21109264522031ccfd009608d43d48497108e003c11782e506b609c40de81bf03ba08540e38063048200fc6ec816f040e406a120d21f2126385c62f83cb10fe135452d422f892e11648a091490786047c84e42259bb23f1a108c03f16ed081e1e1811e834b0674025822f24fa008c00781970fee2f1c5d1827104da0b9467e8645011a08948ad419d84de3dc20c4c2050c3102c601f8750811b023405888db000611647c440b18046003c523811c811b02c4046416f9bb23e82058c0b1092e1164011800f0096047491e40b18046003c097832b21ca03546ec862b053d02360468f65011a008c00780b1008a3dec01f800a829700fc6ec40b1801e04747c7408d811a012c011800f023a47d2046c08d0096008c00780b10772125c08e8847246e311485440b18096003c0588497023a116491e411d8c960a3a087c35b111202ea058cba304e21ca410a9225056e05bc2d4408d9fd2)) (q (ReplayFast.packedGroup 6 0x19cc02a8609019e053421486f5097a1a9c14180d715ae049c0d5800c82c72eac122414d80221824031862b019e008c0298c9103f21ab40a3803f025e384c9118e1723fa0f0c5108001107e2a8c2d1852508b6107c52b414780c6004c008860902c5033e008806303f209bc0fd809f80c6004431580130c1204bc15a90ba812b0044304806300a63244039cb5b045a09640cc40238022182403180130382008c04f845300e6033c138809520d63e7414d909a812b363c0a3814d02fe02520a3ce8b05a63e5204fc0630046363c02a809f0c9a11340c7907d00c6363c02a8147210d063e2018e8e829b063c74c409f8022018c0e08013019e1824011906f1b1e082c5dd81bb042a0d2c82840238022182403180130382008c3ca84530c8a033c1388073013e0534008860900c6004c291818f20410536008860900c6004c073c5231fcd027e008860900c6004c01181c100e6114c06782710f2a191404f80110c12018c009801f0a46039c0a682cd0022182403180130156096a0a6d0f50129039e0c78e84815701542bb800a813f004430484530117018c00981a880e7184c02a845116a2070c8bb83b70a0646141d680ab00fd008e0088063013e008c326844d004e01cc03180130022182404582390a4608d47fb408b80c6004c00886091ad2148c80740738022018c04f8023004e018c226864d00aa08bc0ef81c7104e3fec28c84af09ed009e326867300aa15ac215822b1bea35cc21a84f500e606bc39382170e39008e04f862b0046018c00980110c12148c80d402380460044031862b013e07040d981df01ce025400e81e5143a1e841e68519004e12bc045901281cf004c06782710c1218ac95c8b250036129c1fd847f0612053407341b38046070400880630026033c13881f90452045600881b300c5008e00881c100c6004c0678281050609c431581f9041601ac08a8022813f0044031821f085208ac04f8eed047a018c226864d047e2cac0e291f8847f018c02a823f0472051a11fcd69028d08f6031844d23c9027e008821f00c610a411581f9047e0904031844d0c9a08f48fe806300aa4504028809e84830044304824e847f004410f8063085208ac117c1f9045e018c226864d1dce08f611c81c4845f0044031844d0c12004c5e682b51d4d08ae2b583d0843f004403181c10026033c10f81b304e207e411580630c56063c406803f245508ae0b791268453004430480630c561ab40098ed1055a0794113884f0f8e211493e8c0f079609b41728ea9078620fc51088011546168c22d84af096e332c52b41b38c1206ca10fc0110382018c00980cf04e218ac0fc826f0047008c097818f21e5008e0e0801100c6004c067820b17760a0409483df07ee09c431581f9043e077c0118a5f0232063c87c402387920f34011421f80c6004c00886090382033c138862b03f20ab40c78ea0843b055c8d942178e7e1a4c98186d6822b144c06a82a909fe04cc08a420b85020a0c02a80130c120d5c10e822504c22b5a0fec063101a00fc8d941b380aa2c9400d81b283f715ac1e8842883f32d6c0fbc38b003906a6008860906fd018e03184788333444401f910c832f19cc37a84c50d4105fe1158fa082fb182414081fb037105d619d8a4c819f19cc30481bf019e14aa0a5c609098206ea092c013176e182410f8225037e07dc5b7409f847e492c04f411b8236004207ec527002103de13784cc81b312bc09240d381aa08a2067c6f71b9902c600886090729027e11f879d0792077c07e404383f22ec201ac0490a0a4ada010c60b008500460088079004230ac0314023825e4342010c0110c0a182c03c809f20da419483586490046008423385190b8e3a2a010c079002628a483a9045006a01441788dd90041027e00886050bea027c05880cf08ce2d6c1138c232556106c0ba854d196246ca067c079003e28a418f821b045a49c412c910f02fa4462058c0130c16131c30280791bb2110204fcb5b00470044011800f00f2376411682491fd50046008809f00c602c46c7801302aa30aa058c0d9013e018c0088d8f0162015400982b5208e10cc95c828b019e034c0cb40d9813e018c00880d91b1e0154009814b03ca0ad40aa817f0c9a110c07b417f82aa148c1e982870392492c113927d178e07fc978821b0ff637647cf86bf1f4e3e6c7d18fa50e56170417387110d1213743a5845c82ab00fc272414b80aa004c24182b509ca0ff407bc5c71d0d036604f80630022363c058801303920ad492b8199208d02c600982ad056a148c7c880e5058a40ea04fd06f0023004403180d9013e02c4324812f0c5603dc6158071007e0eba07bc01f1452035486f40b18026148c07b864d029604bc15a80b10d7e06947e040b1802602c20a5c013003e28a406a840c81ef004c29180f7025e086c11382b50f8249f40a586bf1f9209ec1328b3d04da0a1c14b811705ce40348b18fb700e2318a0a5c013056a04bc058c2470162376207bc523003e04bc07b82c5053a402c120900c81ef085c0d490e2813f03641bc801100c6015400980f70c9a027c324812f02961fac0aa816f04b209ec57b922682ab04bc324864d02aa08bc57b82491f89055657a8dd882970154514842b02aa2bd420d842e813f004406c809f00c6004c29180f70c9a055415a814b041640520aac64d073a) (q (ReplayFast.packedGroup 6 0x18bc2c884d28037007c1c940198032006c008800d16b619144078361104e3c8422a401b8022018c006801916b6191440780550026182400d83611ad200cc595401b80c62d6c137804c8033006c013801900c6004c01180110c1214c481540238046018a013c01900c6004c008860906810066013801b003200f4021806300ba03a4406803f00c6004c008860904220164914405d80c6004c008860900ba43dc82080d921d101760318013023500f601381fd0031009e00d801100c60034092835700260154304867704de009c214856b0856176c37d84c51ae62c1c1c186a7087a06d426e864103ba06ac01e80b12426017487b403da38e46a43ed803d00a20642013c0190036009c0379213039e066a037c01100c6004c0068bb704de023424180550c12070403781bf04e205bc03f8e9f16ee0ff2037c2150696231c8ad90bb20a203b47574027803600648d4801100c6004c0068bb704de02348e38ec5070e433200dc01100c60034092835706a60154009880f00de052c326849b0356006c45c82e31c0a18ba00dc027003501fe03180130022182409b404380c647f401f880c804f018c00980110c12003400c880f0c9a126c0a581ab04e205bc1878295042230aa00dc0110c12018c009800d024a00641bc806f101e193424d814b0356006c8d48011001a01bc24c815d1d89006e407864d0de618341a9805515ae031c5ae83f50bb61d1c0cb401980c60064315844d1799006600c80270086006c03f808b0c9a1254008806300aa004c30491f300660cbc7fa408b8086006400d807f00c3070450e808a8037009c021801100c6003400d80190022018c009860923e6449c02cc297073d006e0098bb7024a015430492b900360b042678cb31c4a0dac098818d119a016427e80ae80b3035c6154043804e0044304800d00c6004c0a5880f0c9a126c0d5860d00de19cc00c812506ae0154021806111720b8c02c862f0552288c36240438022182400680630026052c407864d093606ac09286f30ce618340ba806f00320d4c02a8043061e0a1c36c86d50266016428380af1532112c1fa40598022182400680630026052c407864d093606ac187829521ad009e031801107be4744013800d0022018c1ef86770032049402a80130c12070402c8a1d0116193456a856b1bea35cc239845707061d6c393871d05b61a7c1fc408b8022018c0098609048a0b9c8fb8325200101660088063002600345db826f011a0f7c3048ed101de05b43e791f3013241f2013c00d0022018c1ef8019002618240a580270936034c0d58059061e0a5426b40598022018c0098609061e0a5407740198032016203fc01100c6003402a80130c1210cc95c82c1099e040a02cc0590022018c006812506a6004c304807f232a468c5f192b9008646b4253821506b2443a03fd19d00c6004430492b9164a129c1de91c705be46ca030c05508662c944f7807e80b30044304800d00c6004c0a5880f0c9a126c0d5812506a64674021c05508664ae470280828033018c00883df2339003600c8063001a010c029c071185501360978b16808700440318609008619141b48bcc80870134031844d038200440218a1d0032004c304824505ca090a026c00d00c600640218011002618240e080ab143a058a006c00d002207040268043024e0062026c64d0c322172021c01900c6004c02181cb0dd62f340a34043801a00440e086191706006400880630026182431580431922013401f82ad056a2dda026c0190086018c008860900a618ac0a340438086018c008862b00260064304880d009a00fc185404d809a18ac0a38018809b0454021c019001a018c0088609038209bc30c8895013d008e00980fc803346ec0318011002618245ad83410046018c00c801303964672011c00d0022070430c80231706010a011c023001a070430c80110c122254045404380c6004c0118019001a0044304831f0a463e547f78fe51fc628cc7f040238046025403180230022004c021800d04de03dc0ee8b5b0139008e00c8859004601348ce821d20dd01363248465234e466c08f906c80470064031800d04de2d6c0e4822d24ae09641b6401980c6004c05580110c12018c95c84a707be00345ad91c7236620cc8d4400d80c60044011800d009a182407a85c7025a1e54322818f0031013602a8451018a2d441b882bc80330044304800d004603d403185c7025a4672006c00d2132018c0088609001a363c011801300b200640a6804d031e05542e3401980c60044304805300310166006906e8033363c067400d801a00640088063004601343048013245e018480d404d8c12009c00980430ce6324421486f5097a1a9c141804d0eb2035c15485070dad009e0fd8026803300340cc801901ce008c03191e5243e016401f8c9081cf004430480630046014c02cd2370536406a00cc0110c12018c31580230032004c02c91af01ce466401f817e81cf004430480630c56008c009805301cd06660068483033206a414d8023002218240318013203648bc648849f025e30820d4c00d246d066600691ba82ff148c264400d801a07e40088063029a1134013817f019d063e031801300221824291850882ff2cac6b482071799053600681f9024f18ac067c063002600443048523056a3f1a006c0630046031464880110026) (ReplayFast.packedGroup 6 0x55a07ac24900d903be021822c81db012402f40e7809e017a071cdaf01b3010c47040d3808a02ba067c3cd069103260218856818f178c37f83e6818b1cbc2b685b08173012c78640b183da184404581d703e231841af85e1060d02be0218c888157010c0d140a383d236c40dc40118086004204fc0430391027602188328137012c02f40998086086a046c04306e501d602181e480a7010c3194023869a1c6a00dc043066d0006006806d0cee008c00f8609011a001c276801b0002132c5b480b708ee0fec68082c8800302340038023003e1824000900d1fc602547df40018086007c0468007001a01b4276801b07ee008c06a88bd025219dc304805300ea344c68b8fcd1f7a3e447d48e731f862f0c41f8a210a32000408c84dd09c213bc25384b708b6089c24e85cf0a9a239c294887b0306294203ac609003e008c006806d011a035400384ed003622f4094805307ee00c403a809580a2047203ad0011f4e3a147db889d02320b9453d405387ee3eec7ca8fad1cea2f0408c8ff100620bac53d401b811a001c006806d117a0354004801f0c12324c0f5871b1082014c2fc80c900ea006a049c043056d023e2798299062102360218023001a01b40468ff11f76023c2768bbd0026088c0568532811f007c7f180471fc219dc0378fe6811b011c33b801f00b23ef47df808d00de3f0a046c04300463f34006806d09da2ef40098223015a0dea020c2990f9500760218ffd003a402c00f90150c2e179442b401d9ffa007480a8041001a3f6c02181e50f42010c04781e5109e0232047c04303d60ca426c84e6811b00fc74083c5074e2ba426e81111f690106021902f003a40547fe86bf10650076021801d1f6a3ff4020901d07860e44817800d1fb61854021867b0786008c8188a2115461374253849d1fda0be47e44041808600347ed83291d020f141c8902f0cf60acc00384ec803b010c06a839d1ffa00347ed822d0f1a00740f58329001e40740058a6f0786011455184a70942140402080b918ba075410a8896803b010c06a8e81003a01141fe408b834e185438d825080ff010c051406d9f720166028805e8047007c804856b0c9a016433e807f004601b45008bc5091a163c045860909a1022e02c80210c9a0184011806d145228042538bc509ba02b40458f071f7a3fdc7cb813b027e09c40318e76811701643268061004601b45148a01094e2f1426e80771f863c34134901880ef010c510406d80b21934030856b0042002406a842b1ae63ebc59f8fb08047016403f801f0c9a15ac01081210cfa03a463f807709e6008c44a808b001210ac6fa8d73083610f422b84730b760ea42e9849d0e3a1c9c42488d7063a0b6c93888bd0d3e024c5ec82d711ba3f847ca8e4700d9022e0218a290345008e03c8609004501fe010864d0cfa185421f86e7011501de03f843d00ed01fe02c80211ffe1934030901f0ad6175c6b984dd008a219a03bc04300b200847ff864d00c2000480f4059801a19f400f8fd300fe002403c80d51f563f3c326856b085637d444a8d73087a115c23985bb093a1c9c03b82db1fa2024c25f8fdd00b23f52045c67d003e15ac5008bc511d223e415f8aa680ff010c00e8045090901be02182ba80c707ac5c0405f80860072026c3c50792448a021c05f0c921914315800d2312010c030922f004201345e640438c9218ac006918900be19146b48043179a1134305848b1aba012c1ff83608087192400691890086017c1e2803f08aa01442078237111a1374274879b162e04441b0405f8c921914315800d1656462400f8d6904ce185c413885d00be013c91c87071799018633e8a2c80bf209c021864511b205ec00a81dd077a0e3c245402182421134010405d8026182445e8b790449010e006804280b318342aa40438c56010c02c864501c6003c0f58a6f16b601741a6800b0bfe357464d8c930ea606f41b08b2b00be075499a8253067208ec5e68343066a00fc393856b1ad1017e138800f0016191414382c704d620842238d690856035403a884080bb2d6c0f5804500aa01742f98c7103b20d7c99a828711ca09c417b405d96b607ac0078c93037a27dc138837703a9016602180e30c8a015c1a6871b1aba010c308836100b235a46c7805f00ba2f3202fc6450086099c59584e9007e22442578c2b1bb21e5c245800f08463baa02ec04300b2017458b84551b1e17cc6b4864504ce2cac1b084e916b6015c00b844d02a20a2c2458431029e092c102803d05ca2b8a01ec15b007a0c3457982ed03aa061c0f580a680bb11546b48b5b01d2056406b8bcd002e376202ccb5b0c8a099c59580570ad6048416c8419058a115430a843d162e0d8404987e9027a1e02029c8411b4e017c234404d897e002404740438c92462201ec7b301120954434403399063102013c86b0135008e2b5867d003e129450085390a4217441f9401b882e351420a40199a762faa008c355041d0036008800d003212d431581f70032018c029801100c6004c00c8023015607dc00684b500360182011c02703ee008c14b8019001a183c8bb84dd00c6004c3728697039647d43669126804f0064006806300261b940e5801f23b9008e00c800d00c6004c0e586e5002247cc00dc59f0c1e007c092835700aa004c304814b08a6048c518849b069e06ac00d88b905c6)))) (q (q (ReplayFast.packedGroup 6 0x1dc75880231d4d00ee03c800703a500e600a802d00f2185401c889522b900e600a8027005a00d4014800709da452403c86150e363abc17387050062000c07480790c2a1c6c0f1800709da007c08c83c914f6017c1fb8275009e03947e34035a0a2063c014402d8052063c8824029802a009c1c5807e804f009c00f91a8804f063c07c4015974e000a004c2190092019a001c01501aa003400480032202063c8b44009801a000c882818f001a000c00a80d500f2052c87d905722d600248b78559004e129c95c81851e95009e175855909122b2c4378f4b0fba201c219814880130034001801501aa052c8b590fb00a2415c00483b30c9a3d2c1458219029e106c13f40038006009c89a818f2351009e031801500f2001c00480b30c2e05ec46c821307b200e40f481e7006a00a430b8063002a29ac0168026806b005400380a501aa018c46c81e902f600e402c8079001200ec5bf80ab007a00d201dc8d903ce07a40bd803907b2001c30b821300f20d4c15280690442044c0df8517050a0dac559839a806b025c2e88763007618b401a403b80b2001c06a8079062e00d63908106805b01e428e80070012185c0bd88d9005a0f645bf8315010601ec21c80a111e1009e03c80150a3a018c0038009004e185c46c8c1916fe06ac08483150776020c21c8366804f018c00a80d5004d00a650882a500d2044c28b817714fa22ba013c009076600a2001c015006a0354031839d005211e400a80d500c60e7401a8029004e000c1738079000e09d408740278006009c00380790129009e00a80d500c600d41ce8029004e03b43b740278006005406a800709da018c01a839d0052009c02d8559007602f42168151006201e4042814702464aac40a84a71b5a044419984e30e5a2ee417483fb0ba634047168ae518a629fc62a866100e502167ab831320d5016e0b98d88804f018c00a80d5000e13b41ce80350052000c01d80bd085a1dcc0a8803100f2021410a808917be40cc02d833305d20fec2e98d010a7638b40138559189e2b946298a2b14fe315462684e30afa11b4039c0db0201009e00a80d500c600d41ce8029000646c40c4802680b7005406a8063006a0e7401480030076001c27680bd085a021410a808920662f7c03c81bf0ee605440188379070a01440398e2707aa174c716805b0ab2009c8d8405b95ca30cc6298a2b14fe315402d82e080e703541ce802900a2001c276803b017a0e143b9803100f21b6c55988bd1c4a0a0c348869916fe0a940c58167022646fc0398346810b00d43b98084817b035403c800700120e5c1cd88a30179021602880ba8007005406a8063006a0e74014800280e7088c09d4035806a018c00483b3010a01cc0628063000e01e413a816a818b026c7a34035831e00d2042c01501aa018c00483b3019500ee03c800703d6324c64d803b266a03ec0ea403580e6018c0038079001202140628035223605ac1d98152818b001c0318079029a41ca01ac03500f2001c8e1805102d500d6004864d05160ecc20d8079000e01440b580351eb50216031801501aa00248888dd1076619346fc8d89030e0a2a039c61500f23f5a031c01500c60354039406380c6063c10840718c2e114434b814280c7063c893405982f60f5c1ec8079000e2f54062403f86ca0d741108cac80530ce401f401581ae00a40118079002a120c00390cd010a04cc57781151b7900fe03c800908662c9445180f0805300a402c90b28053016403c8009007e379c03887510052035c860800d08562254857841b0c2204b4610402980b200fc6f380710ea22bbc003800d215e13b461083c301de04740aa87a3104612dc25d80df078e01e4003827101ba018c0de80291d35037e00690af1b7a129c6f3870515de01e433b82e704da04dc13880dd01be153403186a902560c740188a42831f001c03c8132831b1e7404f4187883600d610c8034830b053c10c87ee83070164880415f9c0e03ba0a5d169007e459209cc1e71589048625780c881270b3c380863a80d30d4c19e851e80cb13cc0a540158046048432680150405011e684863a8047132c41e80470e0a01941ef818309ba06c433b86070996007c20d84050802128c53b815f077a14ec559850b0b72008c00681390d521b8c0ca8271151e06ec3f28215015a01b40348093081e459a0c1c0470e0a19dc30384cb030a060c5b04127815a103a011c4770c0e1c6445e83fb0046324c30a82fd20c61a82023c127030e19dc30384cb01220194023800706662da423b8405093a14ec0bb850b02721c643714127801a061c00f917d07be46348858f4f0432049c8b74187899628041ef847483071014032417f80b2441a0bac78d01dd010e0218a3282df010c0d2416d808607d2087c043021d058e021833e82c3010c1fe415d808613ea05dc0430175056e021851882b3010c100415780860d2a040c043010105560218aa2829b010c0b0414b80860c820a3c04316b104fe02186ee827b010c399413b80860bc209bc04310f504ce02182b48263010c32d412f80860992096c043107d04a60218b98824f010c54b41258086308a05fc043017d048e0218c00823f010c637411d8086089a08dc04303fd045602181a08223010c38941038086083a07ec043041902de021819e8067129c05b83bd04e21a1401940f78086) (q (ReplayFast.packedGroup 6 0x1ae436f83e7019a00941de802b0a9215040178a3717222a2c230824d018100f600080631dcd00de0318ebc802f018c00b8ed0806700cc000805700b201ec02d800f006e3a4476a8e631d9a0f0c75580091dc900de0078edb006e39b47698039809602ba01bc075109e299c0b88e5e8067016c02c800f0136399200dc01b18c100b60f68ac90fa2311c1674029a2ee042c25c402784ee108c01b402383da13640828b4d016a11f415182a708d60a0c56385e10065007e02780590171000e1ae822100f1000600680230006023c000801f03e645b200fc01f001a008c001808f0002318475b401f801a000c0478001003e009c014803900dd00a60118044804f00340118003011e00040138c6122c9009e0018719004d008e006808f0046000c000916c804f000c047800100a9008e001801f0046006c33d8719004e0f9c06680250a820102013c67b060a1be4024402586520f9c01383f48047000c1b7802301d60d1403340238006023c0f686770c0a18440148023004a198c0be8363057234642f082cf0c760ef434c804109ba049a012c00313ee2ef2011c023000607b43028611003e017400983570cc606f404480250cde00b2014c0030cee07b4302805b007a2ef403582b90636085410484a70052000c0478bbd04460004011815300d2000c0478bbd044600040a981031016211401180610cbe202416740618006023c000815300d2025c05d404598c2000a019cd190cc500b60f683290c0a1844049402783da181430884eb07cd009633b801f05061a6404280650081006e0f686050c2201dc09c8363058e0c1c00d80730cdd00860ba811e80370c1c041863e8007007c0018025004646a49029211004200b40458027242648540c080990dc20f1c3f887fb00350096001801f2352000c00f92090006007c08d8807004a016c0138f7104ee4852016c00d22f1009e001801f2412046c4038061226a2bac7b840258006007c8e8815f2011005e00b8058800701d40b880030c16005c0128f5902663d0a012c025005a01f2001c003004e4672018cf6500b6039c7fd40278236201c8f580451ff6016c7b28aeb224d006e0198688800700d4001809b1f05000e013809b06f2007c1e1801b000617ec2fb86770cfa046c40380910e360fdc09680950062195c7ac81291e8500c63b7803118690256336825f027102460068f4c80ab00348b6401b80aa006a013c09b0122016c02c8027001e399a048c0ef049200d4787402780ae009a034cbab027501962ea8a4e808f01440258f4680030034000805f009e012c028806d00b63cda008c00d22e50006010801f03e218442768719177a3184302832903da09f40098223050e01a400088b700d60244050809504ae029433e804700ca00442a68169060e0ae410a80a910ee3cea054ca79023d029612b8bab06a1004601084ed00260ca403480010e32007c13e8611116e07c45de806b0122028404a8257044607b433785e308fa0f9c00886fe814313b40098005065231845de850d0a02042c0bb8a81059e0c0c62380a8812b008419484ed04fa00140f68605177a18440f88095008217f433b8307188e350420a409580d2000401081f1177a01ac30888b709da004c194827d03da181438c84a700be025415c821502aa0f1402581571cb1025e3b78773084604c204ac30711f219ba008c2b9042a0042048c3290e32176c2ee83f50cde0b3a000c0210c0a0004058406980423184152828709da004c0f68bbd010e08ec129836304e202b417b4045809e01fa010c035008a012c010404d878a0f0c73240218042011603f808e80430114003801704ae023c00780450042013400d8e64809b009c047402180a20114010804d1e910086010808f177a318414382230c0a1844007805105ce40e440e880701fa08540518c1b1cb219ec034408f803e023604d80351ee101f602a80130866024417d80d108fe11c403e84a880d708c4119806a8043003401a80211e9a012c17380bb04324622031c00f00b1008601d802100c6129c8b98f4d141e462200dc01b0bfa000a033c1ed0c1203ac033854101690206172808080a712bc029408987ce14bc31d408585420a94035403d8c2200f4051408388fa19ba03dc017000d01e60f48db1036d01de01e860503da1844183852f018e2f5a039c5e30dfd00f6302803d1a1214bc1f3406f9e9645ac8b381631d6d000e001806e80d3000c079406780061042032c0030219018e0018a0080c3000c514405b8006203202cc0031bb1013600184848093000c45a404780062d22020c003094100f60f48611008d002e00b800a8077017c028910a8073000c02a8160806b000c615402d8006171a014c64d00c1009e0018160804b000c949400b811a001e0058003801a01e400380290266000a00ad2570ffa226c1d34003806a0054013802d0052000c03c8007007201240de8271009a00ec01e81190792023c3e18d9701de01d405f87a30f92208c427828905222ffc01291bd01c209b4477880103c211842be82ff09de1384364403b809200ec0038079037a09c41d58003000e13cc53488930081013600384ed000645342798a6900820ef408b8119192a3ab2024c00709da000c0f580491d5a453408c84f3011e0104026827b0046452a024c1eb03ba000c01e818d182900f675984f300ca) (ReplayFast.packedGroup 5 0x1400980250c120a1c00f816902160024018803f019e00ea01fc001008244fa018d04d1d0e413c0678f1680130024018815920da3a2c067906a8063056478d40098002002404c8159007649c47ab838d1ea900260008031007e01140048041236101161de832d10b100fe00091b9235e086419140318096053c93682e5028a2082012c035001e00c4012803b800200ec75581591d7d00ee0208ead02b23b02018c001006e00c423384af095a056482940378002032a018c15501920122012ce8b02b23a1a002c013006a003c018833d004a06e40df81cd000a064c63485d5206500c60098035001e007c012c5f50c12003c01a809b006e01d200fc1b9037e073400280a6802708541438035001e00c418d8013055600cc04d801f00ea21140128179011900de422802504ce0232019c287006a182433285fd0cea099c00f804b0065007e3b780b702a602ea009c013011a085401a80370002185c0eb8223003e0624071401f8c2e075c11180211e86014472980d8802700c418d8215006a000c007801f04460d4c00982b0803f00c41a9803500063b5c0d6801e806f06b402c4013806e046c04c880724e2047c0098e65027e395a01bc001078a00840aa84a7003219cc10440318002000c0358035180a088445b85f3037a001472485f91592023402f8047033a030c0c4400380b6000a017c09924e2026c012c001003201341c0400386ca0d7411080030c2e028c2fa826680070d941ae822103d2003c001803f014606e400285f9050200040124003800217cc2fa860900060014012c05f009600640b6815c801f003c003c0d3000d007e000805f013e012c028801f0312495c5f98f2c802700047728a0b1dc5000e1b280028023026c018400d80220094006803b0c9a00dc03a8845008a0014007801300a6417c7448f19119e2ebc211808d02fe328c017404581de003402c80f4804b009401bc001001a060a012c00d00ea4abc0128d77006e410c03a92af109e03bc0068cb1024a05bc24382490a9a106c2fc84dd00da03fc8bb8063087a02345998ea2806f01d4957800d008a03dc1de805f0096013c0368063006e396c024c3c50119011678c8a0f20bd0096000800d095e2f6c022800d00490116304800d0026417c82b849f2085010625780f701920f0c046403d895e056a01bc45108c60ed42fc84dd14322952019c07f011900be25a905c804b3c6402583e120bd005e00b806300b6026c7364017802e00cc006803d006e009402c8013001e00bc72d84af141e3ae2017c00f1d11009604381ef00b20ca4630805b050e3a5c0f686110c0a13a41bc84af24a621b492b88c904f2))) (q (ReplayFast.packedGroup 4 0x7640ee80030ca202346308035001e004c30482830ce6001c1e280090002026404d92711e462ce47bb400781de027c3c687fd000e0f0c313910902a9004e007800518c200d40174009878a005404f40079cca109c7754005806a0a1c002827100120a0c00380131c922b6a009c08d0026005c05f800101363d5200bc3c5017e026c09e8f5a802702fc00b400780060014004828300d6185c68c8006801300240028271050e00d400780390002006405f8f5702b63972004c00500062ef40358283001e00d4143827103da088c000861b00361ab426c80090026008410c8e9d1d863a5477a83a11dc9002600480bf0002119c0a98164800b00140f683630c22000c5de8233042a00d411184ed03de003c00f82b1004a012c08f880b10d60234016802b005100963088025001239740ac8e58804b1844012800102b2055409a8f3e804b00047aa80f71e35007e00082150c360a1c35684c109b2008400c801300120552009c0011cae39ac72e8e6307423952004c3bd078a00b40464005802600142f981d103710016000800500260a1c01a800f004a182400f81690216002401880271e7e01047a040278002003c01a80050556004c45b8085004a1824143801f02d2042c00480310076451c89e9113043212bc01380330e7e453a01dc00f006a) (q (ReplayFast.packedGroup 3 0x4e000889d078a18440118e791ce2010c741400980020a1c00780e7003a1afc0aa8bc1078a04bc7384007800200340088003000e002430b90112362013c040913e800f00240078007077a00b40af80011cf20f34807400780120d240af8001000d002630b80e702423e82002c00d0022000c0024007806a3c2a002cc61001e039c000901b1cfe404c01e8fa0800700340088003000a3184007800100ae01c2001c035006e0044006800f006a00146308003011a001c1e1809901ee49c40048e5518723a52004c09f24ae026c0a08f28800f023403a8007095e2cb4435400782aa02741e28eee8007001430a81db0446) (ReplayFast.packedGroup 1 0x2c006801100060014003808d001e0024073808d000201d400980151f360f3c7c84015800203bc07b82591f81)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37093 : (runProg 6 (evenMask 217) (s37093,get4 s37093 0) p37093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h74 h77 h82 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s37093 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3515,Z7136,(R u1 Z14 1)⟩,⟨(R u21 Z1044 21),Z4760,Z7781,(R u21 Z1044 21)⟩,⟨(R u101 Z1900 101),Z5610,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R u113 Z2550 113),Z6594,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z297,Z3721,(R Z7258 u74 74),Z297⟩,⟨(R u82 Z1348 82),Z5014,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2076 112),Z5834,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,Z6745,Z2958,Z2958⟩⟩,⟨⟨Z545,Z3885,(R Z7416 u77 77),Z545⟩,⟨(R u32 Z1523 32),Z5184,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2219,(R Z6084 u118 118),Z2219,Z2219⟩,⟨Z3103,(R Z6884 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z747,Z4339,(R (R Z7614 u55 55) u119 119),Z747⟩,⟨(R (R Z1736 u2 2) u50 50),Z5368,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2363 48),(R Z6314 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,Z7021,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z161,Z3560,Z7162,Z161⟩,⟨(R (R Z1145 u85 85) u118 118),Z4820,Z7820,(R (R Z1145 u85 85) u118 118)⟩,⟨Z1942,Z5692,Z1942,Z1942⟩,⟨Z2647,(R Z6656 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z336,Z3773,(R (R Z7285 u74 74) u118 118),Z336⟩,⟨Z1394,Z5066,Z1394,Z1394⟩,⟨(R Z2133 u97 97),Z5870,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2993,Z6778,Z2993,Z2993⟩⟩,⟨⟨Z590,Z4039,(R Z7446 u77 77),Z590⟩,⟨(R u32 Z1573 32),Z5229,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨Z3154,(R Z6910 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4415,(R Z7696 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1786 u51 51),Z5422,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2405 48),(R Z6408 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,(R (R (R Z7049 u55 55) u74 74) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3635,(R (R (R Z7184 u55 55) u74 74) u119 119),(R Z191 u67 67)⟩,⟨Z1201,Z4909,(R (R Z7849 u55 55) u119 119),Z1201⟩,⟨(R (R Z1998 u37 37) u55 55),Z5723,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2679,(R (R Z6696 u55 55) u119 119),Z2679,Z2679⟩⟩,⟨⟨Z378,Z3832,(R Z7306 u77 77),Z378⟩,⟨(R u32 Z1430 32),Z5104,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z5990,Z2162,Z2162⟩,⟨Z3032,(R Z6833 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z634,Z4143,(R (R (R Z7470 u55 55) u77 77) u119 119),Z634⟩,⟨(R u96 Z1606 96),Z5263,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2279 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3205 u118 118),(R Z6940 u77 77),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z936,Z4543,(R (R Z7724 u89 89) u118 118),Z936⟩,⟨Z1820,Z5524,Z1820,Z1820⟩,⟨(R u48 Z2457 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R Z7075 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z267,Z3675,(R (R (R Z7223 u55 55) u74 74) u119 119),Z267⟩,⟨(R u96 Z1244 96),Z4955,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5750,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2852,Z6722,Z2852,Z2852⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3866,(R (R Z7366 u55 55) u119 119),(R (R Z480 u2 2) u9 9)⟩,⟨Z1478,Z5141,Z1478,Z1478⟩,⟨Z2198,Z6032,Z2198,Z2198⟩,⟨Z3054,Z6855,Z3054,Z3054⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4231,(R Z7487 u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1650 96),Z5306,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2327,(R Z6228 u74 74),Z2327,Z2327⟩,⟨(R Z3261 u119 119),Z6994,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1008,Z4699,Z7752,Z1008⟩,⟨Z1851,Z5564,Z1851,Z1851⟩,⟨(R u112 Z2480 112),(R Z6550 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3447,(R Z7118 u89 89),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R (R Z7141 u55 55) u119 119),(R u65 Z28 65)⟩,⟨(R u21 Z1062 21),Z4773,(R (R (R Z7787 u55 55) u118 118) u119 119),(R u21 Z1062 21)⟩,⟨(R u101 Z1907 101),Z5652,(R u101 Z1907 101),(R u101 Z1907 101)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6630,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z302,Z3756,(R Z7262 u74 74),Z302⟩,⟨Z1363,Z5028,Z1363,Z1363⟩,⟨(R (R Z2108 u9 9) u57 57),Z5850,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6751 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z554,Z3983,(R Z7421 u77 77),Z554⟩,⟨(R u32 Z1534 32),Z5192,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,Z6092,Z2226,Z2226⟩,⟨Z3108,Z6892,Z3108,Z3108⟩⟩,⟨⟨Z768,Z4367,(R (R (R Z7623 u55 55) u118 118) u119 119),Z768⟩,⟨Z1751,Z5372,Z1751,Z1751⟩,⟨(R u112 Z2377 112),(R Z6328 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,(R Z7030 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3572,(R Z7166 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1159 21),Z4852,(R (R Z7828 u55 55) u119 119),(R u21 Z1159 21)⟩,⟨(R Z1948 u37 37),Z5702,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2661,Z6666,Z2661,Z2661⟩⟩,⟨⟨(R Z348 u67 67),Z3799,(R (R (R Z7289 u55 55) u74 74) u119 119),(R Z348 u67 67)⟩,⟨Z1405,Z5070,Z1405,Z1405⟩,⟨Z2139,Z5930,Z2139,Z2139⟩,⟨Z2997,(R Z6784 u77 77),Z2997,Z2997⟩⟩,⟨⟨(R Z612 u74 74),Z4067,(R Z7450 u77 77),(R Z612 u74 74)⟩,⟨(R u32 Z1578 32),Z5240,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2248 48),(R (R Z6154 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R Z6915 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4471,(R (R (R Z7701 u55 55) u89 89) u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5462,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2410 48),(R Z6432 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,(R Z7053 u77 77),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3642,(R (R Z7193 u74 74) u77 77),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z4915,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2004 101),Z5730,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6704,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z392,Z3852,(R Z7347 u89 89),Z392⟩,⟨(R u96 Z1444 96),Z5115,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,Z6002,Z2168,Z2168⟩,⟨Z3041,(R Z6838 u89 89),Z3041,Z3041⟩⟩,⟨⟨(R Z643 u9 9),Z4167,(R (R (R Z7475 u55 55) u77 77) u119 119),(R Z643 u9 9)⟩,⟨(R u32 Z1628 32),Z5267,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2286 112),(R Z6200 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3210 u118 118),(R Z6945 u77 77),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4575,(R (R (R Z7729 u55 55) u89 89) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5535,Z1828,Z1828⟩,⟨(R u48 Z2465 48),(R Z6522 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,(R Z7079 u77 77),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z276,Z3686,(R (R Z7241 u74 74) u89 89),Z276⟩,⟨(R (R Z1275 u9 9) u17 17),Z4981,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2047 48),Z5772,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,(R (R Z6727 u55 55) u119 119),Z2866,Z2866⟩⟩,⟨⟨Z512,Z3871,(R (R Z7379 u55 55) u119 119),Z512⟩,⟨Z1485,Z5145,Z1485,Z1485⟩,⟨Z2203,Z6040,Z2203,Z2203⟩,⟨Z3073,Z6868,Z3073,Z3073⟩⟩,⟨⟨Z724,Z4247,(R Z7581 u89 89),Z724⟩,⟨(R u96 Z1654 96),Z5334,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u101 Z2335 101),Z6244,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7000,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u82 Z1017 82),Z4719,Z7758,(R u82 Z1017 82)⟩,⟨Z1856,Z5574,Z1856,Z1856⟩,⟨(R u112 Z2484 112),Z6558,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R (R Z7123 u89 89) u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3533,(R Z7153 u118 118),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4779,(R (R Z7791 u55 55) u119 119),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5659,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨(R u113 Z2605 113),(R Z6636 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z3761,(R (R Z7273 u74 74) u118 118),Z310⟩,⟨Z1372,Z5056,Z1372,Z1372⟩,⟨Z2116,Z5860,Z2116,Z2116⟩,⟨Z2982,(R Z6757 u74 74),Z2982,Z2982⟩⟩,⟨⟨(R Z562 u67 67),Z4007,(R (R Z7437 u77 77) u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1549 96),Z5211,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2230,(R Z6104 u74 74),Z2230,Z2230⟩,⟨(R Z3127 u57 57),Z6899,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z772 u77 77),Z4383,(R (R Z7628 u55 55) u119 119),(R Z772 u77 77)⟩,⟨Z1757,Z5397,Z1757,Z1757⟩,⟨(R u112 Z2387 112),(R Z6338 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,(R (R Z7038 u74 74) u77 77),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z183,Z3615,Z7171,Z183⟩,⟨Z1180,Z4861,(R Z7834 u118 118),Z1180⟩,⟨(R u101 Z1955 101),Z5707,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2671,(R (R (R Z6676 u55 55) u118 118) u119 119),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3817,(R (R Z7296 u77 77) u89 89),Z353⟩,⟨(R Z1409 u89 89),Z5077,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2146,Z5954,Z2146,Z2146⟩,⟨Z3006,(R Z6790 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R Z617 u74 74),Z4103,(R Z7455 u77 77),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),Z5253,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2255 48),Z6162,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,Z6922,Z3175,Z3175⟩⟩,⟨⟨(R u82 Z923 82),Z4511,(R (R Z7713 u89 89) u118 118),(R u82 Z923 82)⟩,⟨Z1808,Z5480,Z1808,Z1808⟩,⟨(R u112 Z2430 112),Z6444,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,Z7062,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3651,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1221 32),Z4927,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u101 Z2016 101),Z5742,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2742,Z6711,Z2742,Z2742⟩⟩,⟨⟨Z404,Z3857,Z7353,Z404⟩,⟨(R u96 Z1451 96),Z5122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,(R Z6012 u118 118),Z2183,Z2183⟩,⟨Z3045,(R (R Z6844 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨Z677,Z4183,(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),Z677⟩,⟨(R u32 Z1642 32),Z5280,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2302,(R Z6212 u74 74),Z2302,Z2302⟩,⟨(R Z3233 u55 55),(R Z6982 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z971,Z4611,(R (R Z7737 u55 55) u119 119),Z971⟩,⟨Z1840,Z5540,Z1840,Z1840⟩,⟨(R u112 Z2472 112),(R Z6532 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3430,Z7097,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z287,Z3703,(R (R Z7245 u74 74) u89 89),Z287⟩,⟨Z1307,Z4992,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z5787,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2892 u118 118),(R Z6731 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z531,Z3876,(R (R Z7384 u55 55) u119 119),Z531⟩,⟨(R (R Z1515 u77 77) u89 89),Z5152,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2208,(R Z6058 u89 89),Z2208,Z2208⟩,⟨Z3078,Z6873,Z3078,Z3078⟩⟩,⟨⟨Z738,Z4271,Z7590,Z738⟩,⟨(R u96 Z1658 96),Z5352,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),(R (R Z6278 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7005 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1024,Z4741,(R (R Z7763 u55 55) u119 119),Z1024⟩,⟨Z1860,Z5585,Z1860,Z1860⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6574,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3500,(R Z7127 u89 89),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3553,(R Z7158 u118 118),Z141⟩,⟨(R u21 Z1105 21),Z4812,Z7795,(R u21 Z1105 21)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5669,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R Z2626 u119 119),(R (R Z6640 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R Z322 u3 3),Z3765,(R (R (R Z7279 u55 55) u74 74) u119 119),(R Z322 u3 3)⟩,⟨Z1376,Z5062,Z1376,Z1376⟩,⟨Z2125,Z5866,Z2125,Z2125⟩,⟨Z2988,(R Z6763 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z567,Z4023,(R (R Z7441 u77 77) u89 89),Z567⟩,⟨(R u96 Z1559 96),Z5221,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2235,(R Z6112 u77 77),Z2235,Z2235⟩,⟨Z3139,(R Z6904 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z777,Z4399,(R Z7691 u89 89),Z777⟩,⟨(R Z1762 u97 97),Z5413,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2401,(R Z6344 u77 77),Z2401,Z2401⟩,⟨Z3341,(R Z7044 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z187,Z3619,(R (R Z7177 u74 74) u89 89),Z187⟩,⟨(R (R Z1197 u85 85) u119 119),Z4900,(R (R (R Z7843 u55 55) u118 118) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨Z2675,(R Z6686 u118 118),Z2675,Z2675⟩⟩,⟨⟨Z359,Z3828,(R (R Z7302 u77 77) u118 118),Z359⟩,⟨(R u32 Z1419 32),Z5091,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2155,(R Z5964 u74 74),Z2155,Z2155⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6813 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z627,Z4119,(R Z7459 u77 77),Z627⟩,⟨(R u96 Z1602 96),Z5258,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2269 112),(R (R Z6176 u74 74) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,(R (R Z6935 u77 77) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4527,(R (R Z7718 u89 89) u118 118),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5502,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),(R Z6498 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3394,(R Z7069 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z247,Z3656,(R Z7218 u74 74),Z247⟩,⟨(R u96 Z1236 96),Z4933,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,Z5746,Z2030,Z2030⟩,⟨Z2754,(R Z6716 u77 77),Z2754,Z2754⟩⟩,⟨⟨Z471,Z3861,Z7360,Z471⟩,⟨(R u96 Z1458 96),Z5128,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),Z6020,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3049,(R Z6851 u118 118),Z3049,Z3049⟩⟩,⟨⟨Z688,Z4211,(R (R (R Z7483 u55 55) u77 77) u119 119),Z688⟩,⟨(R u96 Z1646 96),Z5299,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2314,(R (R (R Z6220 u55 55) u74 74) u119 119),Z2314,Z2314⟩,⟨Z3250,(R (R (R Z6988 u55 55) u89 89) u119 119),Z3250,Z3250⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4635,Z7748,(R (R Z986 u67 67) u81 81)⟩,⟨Z1846,Z5547,Z1846,Z1846⟩,⟨(R u112 Z2476 112),Z6536,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,(R (R Z7103 u55 55) u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z293,Z3710,(R Z7250 u74 74),Z293⟩,⟨Z1314,Z5001,Z1314,Z1314⟩,⟨(R u112 Z2070 112),Z5815,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),Z6741,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z539,Z3880,(R (R Z7394 u55 55) u119 119),Z539⟩,⟨Z1519,Z5173,Z1519,Z1519⟩,⟨Z2212,Z6076,Z2212,Z2212⟩,⟨Z3086,(R (R Z6879 u55 55) u119 119),Z3086,Z3086⟩⟩,⟨⟨Z742,Z4303,(R (R Z7601 u55 55) u119 119),Z742⟩,⟨Z1712,Z5360,Z1712,Z1712⟩,⟨(R u48 Z2359 48),(R Z6298 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,(R Z7017 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u82 Z1029 82),Z4754,Z7776,(R u82 Z1029 82)⟩,⟨Z1868,Z5597,Z1868,Z1868⟩,⟨(R u113 Z2511 113),(R Z6584 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R Z7132 u118 118),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3517,Z7138,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1056 21),Z4763,(R Z7782 u118 118),(R u21 Z1056 21)⟩,⟨(R u101 Z1901 101),Z5618,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u113 Z2551 113),Z6598,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3722,(R Z7259 u74 74),Z298⟩,⟨(R u82 Z1351 82),Z5015,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨Z2959,Z6746,Z2959,Z2959⟩⟩,⟨⟨Z548,Z3886,(R (R Z7418 u77 77) u118 118),Z548⟩,⟨(R u32 Z1531 32),Z5185,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2223,(R (R Z6086 u55 55) u119 119),Z2223,Z2223⟩,⟨Z3104,(R Z6886 u77 77),Z3104,Z3104⟩⟩,⟨⟨Z748,Z4351,Z7615,Z748⟩,⟨(R (R Z1737 u2 2) u50 50),Z5369,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2364 48),(R Z6322 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,(R (R Z7023 u55 55) u119 119),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3561,(R (R (R Z7163 u55 55) u118 118) u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨Z1148,Z4831,(R (R (R Z7823 u55 55) u118 118) u119 119),Z1148⟩,⟨Z1943,Z5694,Z1943,Z1943⟩,⟨Z2648,(R (R Z6658 u55 55) u119 119),Z2648,Z2648⟩⟩,⟨⟨Z340,Z3774,(R (R Z7286 u74 74) u118 118),Z340⟩,⟨Z1395,Z5067,Z1395,Z1395⟩,⟨(R Z2134 u97 97),Z5871,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2994,(R Z6780 u77 77),Z2994,Z2994⟩⟩,⟨⟨Z591,Z4043,(R Z7447 u77 77),Z591⟩,⟨(R u32 Z1575 32),Z5235,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3155,(R Z6911 u74 74),Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4419,(R Z7698 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1787 u3 3),Z5453,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2406 48),Z6410,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3359,(R Z7050 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3637,(R (R Z7189 u74 74) u77 77),(R Z192 u67 67)⟩,⟨(R u32 Z1203 32),Z4910,(R (R Z7851 u55 55) u119 119),(R u32 Z1203 32)⟩,⟨(R Z1999 u37 37),Z5724,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2680,(R (R Z6698 u55 55) u119 119),Z2680,Z2680⟩⟩,⟨⟨Z379,Z3842,(R Z7321 u89 89),Z379⟩,⟨(R u32 Z1431 32),Z5105,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z5992,Z2164,Z2164⟩,⟨Z3033,(R (R Z6834 u89 89) u118 118),Z3033,Z3033⟩⟩,⟨⟨Z638,Z4147,(R Z7471 u77 77),Z638⟩,⟨(R u96 Z1607 96),Z5264,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2280 112),(R Z6194 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3206 u118 118),(R (R (R Z6942 u55 55) u77 77) u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z941,Z4547,(R (R Z7725 u89 89) u118 118),Z941⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨(R u48 Z2458 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3413,(R Z7076 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3677,(R Z7224 u74 74),(R Z268 u2 2)⟩,⟨(R u96 Z1245 96),Z4969,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5751,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2853,Z6724,Z2853,Z2853⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3868,Z7367,(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1480 21),Z5142,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2200,(R Z6034 u74 74),Z2200,Z2200⟩,⟨Z3060,Z6863,Z3060,Z3060⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4235,(R Z7488 u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1651 96),Z5309,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u101 Z2329 101),(R Z6230 u74 74),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3262 u119 119),(R Z6996 u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z1010 u18 18),Z4703,Z7753,(R Z1010 u18 18)⟩,⟨Z1852,Z5565,Z1852,Z1852⟩,⟨(R u112 Z2481 112),(R Z6552 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,(R Z7119 u89 89),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3524,Z7142,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4774,(R Z7788 u118 118),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z1911 101),Z5653,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6631,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z303,Z3758,(R Z7263 u74 74),Z303⟩,⟨Z1364,Z5036,Z1364,Z1364⟩,⟨(R (R Z2109 u9 9) u57 57),Z5852,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6753 u74 74) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z3987,(R Z7422 u77 77),Z557⟩,⟨(R u32 Z1535 32),Z5197,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,Z6094,Z2227,Z2227⟩,⟨Z3109,Z6894,Z3109,Z3109⟩⟩,⟨⟨Z769,Z4371,(R Z7625 u118 118),Z769⟩,⟨Z1753,Z5375,Z1753,Z1753⟩,⟨(R u112 Z2378 112),(R (R Z6330 u77 77) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,(R (R Z7031 u55 55) u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z180,Z3579,(R (R Z7168 u55 55) u119 119),Z180⟩,⟨(R u21 Z1160 21),Z4854,(R (R Z7829 u55 55) u119 119),(R u21 Z1160 21)⟩,⟨Z1950,Z5704,Z1950,Z1950⟩,⟨Z2664,Z6668,Z2664,Z2664⟩⟩,⟨⟨(R Z349 u67 67),Z3800,(R Z7290 u74 74),(R Z349 u67 67)⟩,⟨Z1406,Z5071,Z1406,Z1406⟩,⟨Z2142,(R Z5934 u118 118),Z2142,Z2142⟩,⟨Z2998,(R Z6786 u77 77),Z2998,Z2998⟩⟩,⟨⟨(R Z613 u74 74),Z4075,(R Z7451 u77 77),(R Z613 u74 74)⟩,⟨(R u32 Z1579 32),Z5241,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2249 48),(R (R Z6156 u55 55) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R Z6916 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R u82 Z920 82),Z4479,(R Z7702 u89 89),(R u82 Z920 82)⟩,⟨Z1796,Z5463,Z1796,Z1796⟩,⟨(R u48 Z2411 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3378,Z7055,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3644,(R (R Z7195 u74 74) u77 77),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1216 32),Z4916,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u101 Z2007 101),Z5731,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6706,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z400,Z3853,(R (R Z7348 u89 89) u118 118),Z400⟩,⟨(R u96 Z1445 96),Z5116,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z6003,Z2170,Z2170⟩,⟨Z3042,Z6839,Z3042,Z3042⟩⟩,⟨⟨(R Z644 u9 9),Z4171,(R Z7476 u77 77),(R Z644 u9 9)⟩,⟨(R u32 Z1629 32),Z5269,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2287 112),(R Z6206 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,(R Z6960 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4579,Z7734,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨(R u48 Z2466 48),(R Z6526 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R Z7080 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z277,Z3697,(R (R Z7242 u74 74) u89 89),Z277⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4984,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5775,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6728,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z518,Z3873,Z7380,Z518⟩,⟨(R u21 Z1486 21),Z5146,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2204,(R Z6042 u77 77),Z2204,Z2204⟩,⟨Z3074,(R Z6869 u118 118),Z3074,Z3074⟩⟩,⟨⟨Z735,Z4255,(R (R Z7583 u89 89) u118 118),Z735⟩,⟨(R u96 Z1655 96),Z5336,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u101 Z2338 101),(R Z6252 u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7002,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 Z1018 82),Z4723,(R (R (R Z7759 u55 55) u118 118) u119 119),(R u82 Z1018 82)⟩,⟨Z1857,Z5576,Z1857,Z1857⟩,⟨(R u112 Z2485 112),Z6560,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3462,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3536,(R (R Z7154 u55 55) u119 119),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4799,(R (R Z7792 u55 55) u119 119),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5660,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R u113 Z2615 113),(R (R Z6637 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z315,Z3762,(R (R (R Z7274 u55 55) u74 74) u119 119),Z315⟩,⟨Z1373,Z5058,Z1373,Z1373⟩,⟨Z2119,Z5862,Z2119,Z2119⟩,⟨Z2984,(R Z6758 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R Z563 u67 67),Z4011,(R (R Z7438 u77 77) u89 89),(R Z563 u67 67)⟩,⟨(R u96 Z1556 96),Z5213,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2231,(R Z6109 u77 77),Z2231,Z2231⟩,⟨(R Z3130 u57 57),Z6900,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4387,(R (R Z7629 u55 55) u119 119),(R Z773 u77 77)⟩,⟨(R Z1759 u97 97),Z5401,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2388 112),(R Z6340 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,(R Z7040 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z184,Z3616,Z7172,Z184⟩,⟨Z1191,Z4868,(R (R Z7837 u55 55) u119 119),Z1191⟩,⟨(R u101 Z1957 101),Z5712,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2672,(R Z6680 u118 118),Z2672,Z2672⟩⟩,⟨⟨Z354,Z3823,(R Z7297 u77 77),Z354⟩,⟨(R Z1410 u89 89),Z5078,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨Z3009,(R Z6791 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z621,Z4107,(R (R Z7456 u77 77) u118 118),Z621⟩,⟨(R u96 Z1599 96),Z5254,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),Z6166,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3176,Z6923,Z3176,Z3176⟩⟩,⟨⟨(R u82 Z926 82),Z4515,(R (R (R Z7714 u55 55) u89 89) u119 119),(R u82 Z926 82)⟩,⟨(R Z1812 u97 97),Z5495,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2431 112),Z6446,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3388,(R (R Z7064 u55 55) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3652,(R (R Z7199 u74 74) u77 77),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z4930,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u101 Z2018 101),Z5743,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2748,Z6712,Z2748,Z2748⟩⟩,⟨⟨Z405,Z3858,Z7355,Z405⟩,⟨(R u96 Z1452 96),Z5124,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),(R (R Z6014 u55 55) u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3046,Z6846,Z3046,Z3046⟩⟩,⟨⟨Z678,Z4187,(R (R Z7480 u77 77) u118 118),Z678⟩,⟨(R u96 Z1643 96),Z5284,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2305,(R (R Z6214 u74 74) u118 118),Z2305,Z2305⟩,⟨Z3234,(R Z6983 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z980,Z4615,Z7738,Z980⟩,⟨Z1843,Z5541,Z1843,Z1843⟩,⟨(R u112 Z2473 112),Z6533,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,Z7098,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z288,Z3704,(R (R Z7246 u74 74) u89 89),Z288⟩,⟨Z1310,Z4996,Z1310,Z1310⟩,⟨(R u112 Z2064 112),Z5788,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),(R Z6733 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3877,Z7387,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5158,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2209,Z6062,Z2209,Z2209⟩,⟨Z3080,(R (R (R Z6874 u55 55) u118 118) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z739,Z4275,(R (R Z7593 u55 55) u119 119),Z739⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2350 48),(R (R Z6280 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7006,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1025,Z4745,(R (R Z7764 u55 55) u119 119),Z1025⟩,⟨Z1865,Z5586,Z1865,Z1865⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,Z7128,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3555,(R (R Z7159 u55 55) u119 119),Z158⟩,⟨(R Z1121 u18 18),Z4814,Z7796,(R Z1121 u18 18)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨Z2628,Z6642,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u3 3),Z3767,(R Z7282 u74 74),(R Z323 u3 3)⟩,⟨Z1380,Z5063,Z1380,Z1380⟩,⟨Z2128,Z5867,Z2128,Z2128⟩,⟨Z2989,Z6772,Z2989,Z2989⟩⟩,⟨⟨Z568,Z4027,(R (R Z7442 u77 77) u89 89),Z568⟩,⟨(R u96 Z1560 96),Z5223,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2236,(R Z6126 u89 89),Z2236,Z2236⟩,⟨Z3141,(R (R Z6906 u74 74) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4403,(R (R Z7692 u89 89) u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u97 97),Z5414,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2402 48),(R Z6346 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3351,(R Z7046 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3620,(R Z7178 u74 74),(R Z188 u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4903,(R (R (R Z7844 u55 55) u118 118) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z1976 u118 118),Z5716,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2676,(R (R Z6690 u55 55) u119 119),Z2676,Z2676⟩⟩,⟨⟨Z360,Z3829,(R (R (R Z7303 u55 55) u77 77) u119 119),Z360⟩,⟨(R u32 Z1420 32),Z5097,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2156,Z5967,Z2156,Z2156⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6829 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4123,(R Z7460 u77 77),Z628⟩,⟨(R u96 Z1603 96),Z5259,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2273 112),(R Z6182 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,(R Z6936 u77 77),Z3184,Z3184⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4531,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u82 (R Z932 u81 81) 82)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5505,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),(R Z6506 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3395,(R (R Z7071 u77 77) u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z261,Z3658,(R Z7220 u74 74),Z261⟩,⟨(R u96 Z1238 96),Z4939,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z5747,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2757 u50 50),Z6718,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z472,Z3862,Z7361,Z472⟩,⟨Z1466,Z5132,Z1466,Z1466⟩,⟨(R Z2188 u74 74),Z6026,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3050,(R (R Z6852 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z694,Z4215,(R (R (R Z7484 u55 55) u77 77) u119 119),Z694⟩,⟨(R u96 Z1647 96),Z5303,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2316 u37 37),(R Z6222 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3253,(R Z6990 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4639,(R Z7749 u118 118),(R (R Z988 u67 67) u81 81)⟩,⟨Z1847,Z5548,Z1847,Z1847⟩,⟨(R u112 Z2477 112),Z6542,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,Z7104,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z294,Z3715,(R (R Z7252 u74 74) u118 118),Z294⟩,⟨Z1317,Z5002,Z1317,Z1317⟩,⟨(R u112 Z2071 112),Z5816,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z6742,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,Z3881,(R (R Z7412 u77 77) u89 89),Z541⟩,⟨(R u32 Z1520 32),Z5181,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨Z3092,Z6881,Z3092,Z3092⟩⟩,⟨⟨Z743,Z4315,Z7602,Z743⟩,⟨Z1723,Z5362,Z1723,Z1723⟩,⟨(R u48 Z2360 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,(R (R Z7018 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u82 Z1030 82),Z4755,(R Z7777 u118 118),(R u82 Z1030 82)⟩,⟨Z1869,Z5601,Z1869,Z1869⟩,⟨(R u113 Z2512 113),(R (R Z6586 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3510,(R (R Z7133 u55 55) u119 119),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7139,(R u65 Z20 65)⟩,⟨(R u21 Z1057 21),Z4767,(R (R Z7783 u55 55) u119 119),(R u21 Z1057 21)⟩,⟨(R u101 Z1905 101),Z5624,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6600,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z299,Z3733,(R (R Z7260 u74 74) u118 118),Z299⟩,⟨(R (R Z1356 u74 74) u89 89),Z5016,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2105 u9 9),Z5848,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2962,Z6747,Z2962,Z2962⟩⟩,⟨⟨Z550,Z3975,(R (R (R Z7419 u55 55) u77 77) u119 119),Z550⟩,⟨(R u32 Z1532 32),Z5186,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2224,(R (R Z6088 u55 55) u119 119),Z2224,Z2224⟩,⟨Z3105,(R Z6890 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z749,Z4355,Z7617,Z749⟩,⟨Z1749,Z5370,Z1749,Z1749⟩,⟨(R u112 Z2375 112),(R Z6324 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3324,Z7024,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3564,(R Z7164 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1149 21),Z4839,(R Z7824 u118 118),(R u21 Z1149 21)⟩,⟨(R Z1945 u37 37),Z5695,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6660 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3793,(R (R (R Z7287 u55 55) u74 74) u119 119),Z346⟩,⟨Z1403,Z5068,Z1403,Z1403⟩,⟨(R Z2135 u97 97),Z5872,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2995,(R (R Z6782 u77 77) u89 89),Z2995,Z2995⟩⟩,⟨⟨Z599,Z4051,(R (R Z7448 u77 77) u118 118),Z599⟩,⟨(R u32 Z1576 32),Z5236,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2243 48),Z6148,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3156,(R (R (R Z6913 u55 55) u74 74) u119 119),Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4427,(R Z7699 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5455,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2407 48),Z6422,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3372,(R Z7051 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z194,Z3639,(R (R (R Z7191 u74 74) u77 77) u89 89),Z194⟩,⟨(R u32 Z1209 32),Z4911,Z7852,(R u32 Z1209 32)⟩,⟨(R (R Z2001 u37 37) u55 55),Z5727,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2681,(R (R Z6699 u55 55) u119 119),Z2681,Z2681⟩⟩,⟨⟨Z380,Z3847,(R (R Z7328 u55 55) u119 119),Z380⟩,⟨(R u32 Z1432 32),Z5106,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z5994,Z2165,Z2165⟩,⟨Z3035,(R (R (R Z6835 u55 55) u89 89) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z639 u9 9),Z4155,(R Z7473 u77 77),(R Z639 u9 9)⟩,⟨(R u96 Z1608 96),Z5265,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2281 112),(R Z6196 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3207,(R Z6943 u77 77),Z3207,Z3207⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4551,(R (R Z7726 u89 89) u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨Z1822,Z5529,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R (R Z7077 u77 77) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3680,(R (R Z7238 u74 74) u89 89),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),Z4979,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5752,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u55 55),Z6725,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3869,Z7369,(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1483 21),Z5143,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2201,(R Z6036 u74 74),Z2201,Z2201⟩,⟨Z3061,(R Z6864 u118 118),Z3061,Z3061⟩⟩,⟨⟨(R Z721 u77 77),Z4239,(R Z7578 u89 89),(R Z721 u77 77)⟩,⟨(R u96 Z1652 96),Z5312,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u101 Z2332 101),(R Z6232 u74 74),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3264,(R (R Z6997 u55 55) u119 119),Z3264,Z3264⟩⟩,⟨⟨(R Z1015 u18 18),Z4711,(R (R Z7755 u55 55) u119 119),(R Z1015 u18 18)⟩,⟨Z1853,Z5569,Z1853,Z1853⟩,⟨(R u112 Z2482 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,(R Z7121 u89 89),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3525,Z7144,(R u65 Z62 65)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4775,(R Z7789 u118 118),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z1912 101),Z5657,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R u113 Z2603 113),Z6632,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z3759,(R Z7264 u74 74),Z308⟩,⟨Z1370,Z5043,Z1370,Z1370⟩,⟨Z2110,Z5857,Z2110,Z2110⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6754 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z3991,(R (R Z7434 u77 77) u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1546 96),Z5198,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2228,Z6098,Z2228,Z2228⟩,⟨Z3115,Z6895,Z3115,Z3115⟩⟩,⟨⟨Z770,Z4375,(R Z7626 u118 118),Z770⟩,⟨Z1755,Z5381,Z1755,Z1755⟩,⟨(R u112 Z2385 112),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3328,(R (R Z7032 u55 55) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z181,Z3613,(R (R Z7169 u55 55) u119 119),Z181⟩,⟨(R u21 Z1162 21),Z4858,Z7831,(R u21 Z1162 21)⟩,⟨(R u101 Z1951 101),Z5705,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2669,Z6670,Z2669,Z2669⟩⟩,⟨⟨(R Z351 u67 67),Z3810,(R Z7292 u74 74),(R Z351 u67 67)⟩,⟨(R Z1407 u89 89),Z5072,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2144,(R (R Z5938 u55 55) u119 119),Z2144,Z2144⟩,⟨Z2999,(R Z6787 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R Z614 u74 74),Z4079,(R Z7452 u77 77),(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),Z5242,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2253 48),Z6158,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,(R Z6917 u77 77),Z3166,Z3166⟩⟩,⟨⟨(R u82 Z921 82),Z4487,(R Z7704 u89 89),(R u82 Z921 82)⟩,⟨Z1797,Z5467,Z1797,Z1797⟩,⟨(R u112 Z2428 112),(R (R Z6436 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,(R Z7057 u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3647,(R (R Z7196 u74 74) u77 77),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z4924,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,Z5733,Z2010,Z2010⟩,⟨(R u113 (R u101 Z2724 101) 113),Z6709,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩⟩,⟨⟨Z401,Z3854,(R (R (R Z7349 u55 55) u89 89) u119 119),Z401⟩,⟨(R u96 Z1446 96),Z5117,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z6006,Z2176,Z2176⟩,⟨Z3043,Z6841,Z3043,Z3043⟩⟩,⟨⟨Z671,Z4175,(R Z7477 u77 77),Z671⟩,⟨(R u32 Z1633 32),Z5272,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2295,(R Z6208 u74 74),Z2295,Z2295⟩,⟨Z3223,(R (R Z6967 u55 55) u119 119),Z3223,Z3223⟩⟩,⟨⟨Z967,Z4603,Z7735,Z967⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u48 Z2467 48),(R Z6528 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3427,(R Z7081 u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z283,Z3699,(R (R (R Z7243 u74 74) u89 89) u118 118),Z283⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4985,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z5784,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6729,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z519,Z3874,Z7381,Z519⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5147,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2205,(R Z6044 u77 77),Z2205,Z2205⟩,⟨Z3075,(R (R Z6870 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z736,Z4259,(R (R (R Z7584 u55 55) u89 89) u119 119),Z736⟩,⟨(R u96 Z1656 96),Z5337,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2344 u77 77),Z6272,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7003,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z1019 82),Z4731,(R Z7760 u118 118),(R u82 Z1019 82)⟩,⟨Z1858,Z5581,Z1858,Z1858⟩,⟨(R u112 Z2487 112),Z6562,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3467,(R Z7125 u89 89),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3540,Z7155,(R u65 Z68 65)⟩,⟨Z1095,Z4802,(R (R Z7793 u55 55) u119 119),Z1095⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5661,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨(R u113 Z2616 113),(R (R Z6638 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z3763,(R Z7277 u74 74),Z320⟩,⟨Z1374,Z5060,Z1374,Z1374⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨Z2985,(R (R Z6759 u74 74) u118 118),Z2985,Z2985⟩⟩,⟨⟨(R Z564 u67 67),Z4015,(R (R (R Z7439 u77 77) u89 89) u118 118),(R Z564 u67 67)⟩,⟨(R u96 Z1557 96),Z5216,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2232,(R Z6110 u77 77),Z2232,Z2232⟩,⟨(R Z3131 u57 57),(R Z6901 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4391,(R Z7688 u89 89),(R Z774 u77 77)⟩,⟨(R Z1760 u97 97),Z5410,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2389 112),(R Z6342 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,(R (R Z7042 u74 74) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z185,Z3617,(R (R Z7173 u74 74) u77 77),Z185⟩,⟨(R Z1195 u85 85),Z4875,(R (R Z7838 u55 55) u119 119),(R Z1195 u85 85)⟩,⟨(R u101 Z1959 101),Z5713,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2673,(R Z6682 u118 118),Z2673,Z2673⟩⟩,⟨⟨Z356,Z3826,(R Z7298 u77 77),Z356⟩,⟨Z1411,Z5083,Z1411,Z1411⟩,⟨Z2153,Z5958,Z2153,Z2153⟩,⟨Z3018,(R Z6792 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z622,Z4111,(R (R (R Z7457 u55 55) u77 77) u119 119),Z622⟩,⟨(R u96 Z1600 96),Z5255,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),(R Z6170 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3180,(R (R Z6928 u55 55) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R u82 Z927 82),Z4519,(R Z7715 u89 89),(R u82 Z927 82)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5496,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2432 112),Z6448,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3392,Z7065,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3653,(R (R Z7201 u74 74) u77 77),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1232 96),Z4931,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,Z5744,Z2021,Z2021⟩,⟨Z2749,(R Z6714 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z447 65),Z3859,(R Z7357 u118 118),(R u65 Z447 65)⟩,⟨(R u96 Z1456 96),Z5126,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),(R (R Z6016 u55 55) u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3047,Z6849,Z3047,Z3047⟩⟩,⟨⟨Z679,Z4195,(R (R Z7481 u77 77) u118 118),Z679⟩,⟨(R u96 Z1644 96),Z5293,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2307,(R (R Z6216 u74 74) u118 118),Z2307,Z2307⟩,⟨(R Z3235 u55 55),(R Z6985 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4619,Z7739,(R (R Z983 u67 67) u81 81)⟩,⟨Z1844,Z5543,Z1844,Z1844⟩,⟨(R u112 Z2474 112),Z6534,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,Z7101,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z289,Z3706,(R (R Z7247 u74 74) u89 89),Z289⟩,⟨Z1311,Z4998,Z1311,Z1311⟩,⟨(R u112 Z2065 112),Z5801,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),(R Z6737 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3878,(R (R (R Z7388 u55 55) u118 118) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5160,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2210,Z6066,Z2210,Z2210⟩,⟨Z3081,(R Z6875 u118 118),Z3081,Z3081⟩⟩,⟨⟨Z740,Z4279,Z7595,Z740⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5357,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2351 48),Z6288,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7008,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u82 Z1027 82),Z4751,(R (R Z7765 u55 55) u119 119),(R u82 Z1027 82)⟩,⟨Z1866,Z5591,Z1866,Z1866⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,Z7130,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3557,Z7160,Z159⟩,⟨(R u82 Z1133 82),Z4816,(R Z7818 u118 118),(R u82 Z1133 82)⟩,⟨Z1937,Z5679,Z1937,Z1937⟩,⟨Z2645,Z6646,Z2645,Z2645⟩⟩,⟨⟨(R Z326 u3 3),Z3769,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),(R Z326 u3 3)⟩,⟨Z1383,Z5064,Z1383,Z1383⟩,⟨(R Z2130 u97 97),Z5868,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2990,(R Z6774 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z569,Z4031,(R (R Z7443 u77 77) u89 89),Z569⟩,⟨(R u96 Z1561 96),Z5224,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2237,Z6130,Z2237,Z2237⟩,⟨Z3152,(R Z6907 u74 74),Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4407,(R (R (R Z7693 u55 55) u89 89) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨(R u48 Z2403 48),(R Z6348 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3352,(R Z7047 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3632,(R Z7179 u74 74),(R Z189 u67 67)⟩,⟨(R Z1199 u119 119),Z4904,(R (R (R Z7845 u55 55) u118 118) u119 119),(R Z1199 u119 119)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨Z2677,(R (R Z6692 u55 55) u119 119),Z2677,Z2677⟩⟩,⟨⟨Z375,Z3830,(R Z7304 u77 77),Z375⟩,⟨(R u32 Z1425 32),Z5100,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2158,Z5978,Z2158,Z2158⟩,⟨Z3030,(R Z6830 u89 89),Z3030,Z3030⟩⟩,⟨⟨Z632,Z4131,(R Z7468 u77 77),Z632⟩,⟨(R u96 Z1604 96),Z5261,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2274 112),(R Z6184 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3190,(R Z6937 u77 77),Z3190,Z3190⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4535,(R Z7720 u89 89),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R Z6510 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3397,(R Z7072 u77 77),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z262,Z3660,(R Z7221 u74 74),Z262⟩,⟨(R u96 Z1241 96),Z4940,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5748,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2759 u50 50),(R Z6720 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z475,Z3863,Z7364,Z475⟩,⟨Z1472,Z5133,Z1472,Z1472⟩,⟨Z2189,Z6028,Z2189,Z2189⟩,⟨Z3051,Z6853,Z3051,Z3051⟩⟩,⟨⟨Z695,Z4219,(R (R (R Z7485 u55 55) u77 77) u119 119),Z695⟩,⟨(R u96 Z1648 96),Z5304,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2319 u37 37),(R Z6224 u74 74),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3258 u119 119),(R Z6991 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z989,Z4663,(R (R Z7750 u55 55) u119 119),Z989⟩,⟨Z1848,Z5558,Z1848,Z1848⟩,⟨(R u112 Z2478 112),Z6546,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3445,Z7105,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z295,Z3716,(R (R (R Z7253 u55 55) u74 74) u119 119),Z295⟩,⟨(R Z1329 u18 18),Z5005,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2073 112),Z5830,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z6743 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z542,Z3882,(R Z7413 u77 77),Z542⟩,⟨(R u32 Z1521 32),Z5182,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2217,Z6080,Z2217,Z2217⟩,⟨Z3099,Z6882,Z3099,Z3099⟩⟩,⟨⟨Z745,Z4327,Z7604,Z745⟩,⟨(R Z1734 u2 2),Z5363,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2361 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,Z7019,Z3320,Z3320⟩⟩,⟨⟨(R u82 Z1031 82),Z4757,(R (R Z7778 u55 55) u119 119),(R u82 Z1031 82)⟩,⟨Z1870,Z5603,Z1870,Z1870⟩,⟨(R u113 Z2515 113),(R (R Z6588 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,Z7134,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R Z7140 u118 118),(R u65 Z21 65)⟩,⟨(R u21 Z1058 21),Z4769,Z7786,(R u21 Z1058 21)⟩,⟨(R u101 Z1906 101),Z5649,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R u113 Z2556 113),Z6629,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3739,(R (R (R Z7261 u55 55) u74 74) u119 119),Z300⟩,⟨Z1360,Z5022,Z1360,Z1360⟩,⟨(R (R Z2107 u9 9) u57 57),Z5849,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2965,(R (R Z6749 u74 74) u77 77),Z2965,Z2965⟩⟩,⟨⟨Z551,Z3979,(R Z7420 u77 77),Z551⟩,⟨(R u32 Z1533 32),Z5189,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2225,Z6090,Z2225,Z2225⟩,⟨Z3107,Z6891,Z3107,Z3107⟩⟩,⟨⟨Z767,Z4363,(R (R Z7619 u55 55) u119 119),Z767⟩,⟨Z1750,Z5371,Z1750,Z1750⟩,⟨(R u112 Z2376 112),(R Z6326 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,(R (R (R Z7027 u55 55) u118 118) u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3566,(R Z7165 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1151 21),Z4848,(R (R Z7827 u55 55) u119 119),(R u21 Z1151 21)⟩,⟨(R Z1946 u37 37),Z5697,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6664,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3794,(R (R (R Z7288 u55 55) u74 74) u119 119),(R Z347 u67 67)⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨Z2136,(R Z5887 u74 74),Z2136,Z2136⟩,⟨Z2996,(R Z6783 u77 77),Z2996,Z2996⟩⟩,⟨⟨Z600,Z4055,(R (R (R Z7449 u55 55) u77 77) u119 119),Z600⟩,⟨(R u32 Z1577 32),Z5237,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2247 48),(R Z6150 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3157,(R Z6914 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4455,(R (R Z7700 u89 89) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5459,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2408 48),Z6428,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3373,(R Z7052 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,(R (R Z7192 u74 74) u77 77),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z4913,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2003 u37 37) u55 55),Z5729,(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,⟨(R u49 Z2686 49),(R (R Z6700 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z383,Z3848,(R Z7344 u89 89),Z383⟩,⟨(R u96 Z1440 96),Z5107,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,Z5996,Z2167,Z2167⟩,⟨Z3037,(R Z6836 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z640 u9 9),Z4163,(R (R Z7474 u77 77) u118 118),(R Z640 u9 9)⟩,⟨Z1624,Z5266,Z1624,Z1624⟩,⟨(R u112 Z2285 112),(R Z6198 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3208 u118 118),(R Z6944 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4559,(R (R (R Z7728 u55 55) u89 89) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1824,Z5534,Z1824,Z1824⟩,⟨(R u48 Z2462 48),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3684,(R (R Z7239 u74 74) u89 89),(R Z272 u2 2)⟩,⟨Z1255,Z4980,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z5760,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2865 u55 55),(R Z6726 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3870,(R Z7378 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5144,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2202,Z6038,Z2202,Z2202⟩,⟨Z3066,(R (R Z6865 u55 55) u119 119),Z3066,Z3066⟩⟩,⟨⟨(R Z723 u74 74),Z4243,(R Z7579 u89 89),(R Z723 u74 74)⟩,⟨(R u96 Z1653 96),Z5330,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2333,(R Z6234 u77 77),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6998,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u82 Z1016 82),Z4715,Z7757,(R u82 Z1016 82)⟩,⟨Z1854,Z5573,Z1854,Z1854⟩,⟨(R u112 Z2483 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3456,(R Z7122 u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3528,Z7152,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4778,(R Z7790 u118 118),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z1917 101),Z5658,(R u101 Z1917 101),(R u101 Z1917 101)⟩,⟨(R u113 Z2604 113),(R Z6634 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3760,(R Z7272 u74 74),Z309⟩,⟨Z1371,Z5053,Z1371,Z1371⟩,⟨Z2113,Z5859,Z2113,Z2113⟩,⟨Z2978,(R Z6755 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R Z560 u67 67),Z3995,(R (R Z7435 u77 77) u89 89),(R Z560 u67 67)⟩,⟨(R u96 Z1547 96),Z5203,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2229,(R Z6102 u74 74),Z2229,Z2229⟩,⟨Z3121,(R Z6896 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z771 u77 77),Z4379,(R (R Z7627 u55 55) u119 119),(R Z771 u77 77)⟩,⟨Z1756,Z5389,Z1756,Z1756⟩,⟨(R u112 Z2386 112),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3331,(R (R Z7033 u55 55) u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z182,Z3614,Z7170,Z182⟩,⟨(R Z1173 u55 55),Z4860,(R (R (R Z7833 u55 55) u118 118) u119 119),(R Z1173 u55 55)⟩,⟨(R u101 Z1954 101),Z5706,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2670,Z6672,Z2670,Z2670⟩⟩,⟨⟨(R Z352 u67 67),Z3813,(R Z7294 u77 77),(R Z352 u67 67)⟩,⟨(R Z1408 u89 89),Z5075,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2145,Z5951,Z2145,Z2145⟩,⟨Z3005,(R (R (R Z6789 u55 55) u77 77) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z616,Z4091,(R Z7454 u77 77),Z616⟩,⟨(R u32 Z1581 32),Z5247,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2254 48),Z6160,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,(R Z6921 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u82 Z922 82),Z4499,(R Z7712 u89 89),(R u82 Z922 82)⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨(R u112 Z2429 112),Z6440,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,Z7058,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3649,(R (R (R Z7197 u74 74) u77 77) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1219 32),Z4926,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u101 Z2014 101),Z5738,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2736,Z6710,Z2736,Z2736⟩⟩,⟨⟨Z403,Z3856,(R Z7352 u89 89),Z403⟩,⟨(R u96 Z1450 96),Z5120,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨Z3044,(R Z6843 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z676,Z4179,(R Z7478 u77 77),Z676⟩,⟨(R u32 Z1636 32),Z5277,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2301,(R Z6210 u74 74),Z2301,Z2301⟩,⟨Z3224,Z6970,Z3224,Z3224⟩⟩,⟨⟨Z969,Z4607,(R Z7736 u118 118),Z969⟩,⟨Z1839,Z5539,Z1839,Z1839⟩,⟨(R u48 Z2471 48),(R Z6530 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3428,(R Z7096 u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z286,Z3701,(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),Z286⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4988,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z5785,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6730,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z522,Z3875,Z7382,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),Z5150,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2207,Z6050,Z2207,Z2207⟩,⟨Z3077,Z6872,Z3077,Z3077⟩⟩,⟨⟨Z737,Z4267,(R Z7587 u89 89),Z737⟩,⟨(R u96 Z1657 96),Z5345,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2348,(R Z6276 u118 118),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7004 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1022,Z4733,(R Z7762 u118 118),Z1022⟩,⟨Z1859,Z5583,Z1859,Z1859⟩,⟨(R u49 Z2500 49),Z6566,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3498,(R Z7126 u89 89),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3543,Z7157,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1099 21),Z4805,Z7794,(R u21 Z1099 21)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z5668,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨(R u113 Z2617 113),(R (R Z6639 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3764,(R (R Z7278 u74 74) u118 118),(R Z321 u3 3)⟩,⟨Z1375,Z5061,Z1375,Z1375⟩,⟨Z2122,Z5865,Z2122,Z2122⟩,⟨Z2986,(R (R (R Z6760 u55 55) u74 74) u119 119),Z2986,Z2986⟩⟩,⟨⟨Z565,Z4019,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z565⟩,⟨(R u96 Z1558 96),Z5217,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2233,(R Z6111 u77 77),Z2233,Z2233⟩,⟨Z3133,(R (R Z6902 u74 74) u77 77),Z3133,Z3133⟩⟩,⟨⟨Z775,Z4395,(R Z7690 u89 89),Z775⟩,⟨(R Z1761 u97 97),Z5411,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2390 112),(R Z6343 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,(R Z7043 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z186,Z3618,(R Z7175 u74 74),Z186⟩,⟨(R (R Z1196 u85 85) u119 119),Z4883,(R (R Z7839 u55 55) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1963,Z5714,Z1963,Z1963⟩,⟨Z2674,(R Z6684 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z357,Z3827,(R Z7301 u77 77),Z357⟩,⟨(R Z1412 u89 89),Z5088,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2154,(R Z5962 u74 74),Z2154,Z2154⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6807 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z626,Z4115,(R Z7458 u77 77),Z626⟩,⟨(R u96 Z1601 96),Z5257,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),(R (R Z6174 u74 74) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R Z6933 u77 77),Z3181,Z3181⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4523,(R Z7717 u89 89),(R u82 (R Z930 u81 81) 82)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5501,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2433 112),(R Z6494 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3393,Z7067,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3654,(R (R Z7216 u74 74) u89 89),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1235 96),Z4932,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u119 119),Z5745,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2750,Z6715,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z3860,(R (R Z7358 u55 55) u119 119),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1457 96),Z5127,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),Z6018,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3048,Z6850,Z3048,Z3048⟩⟩,⟨⟨Z680,Z4199,(R (R Z7482 u77 77) u118 118),Z680⟩,⟨(R u96 Z1645 96),Z5298,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2308,(R (R (R Z6218 u55 55) u74 74) u119 119),Z2308,Z2308⟩,⟨(R Z3236 u55 55),(R Z6986 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4627,Z7740,(R (R Z985 u67 67) u81 81)⟩,⟨Z1845,Z5545,Z1845,Z1845⟩,⟨(R u112 Z2475 112),Z6535,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,(R Z7102 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z292,Z3708,(R Z7248 u74 74),Z292⟩,⟨Z1313,Z4999,Z1313,Z1313⟩,⟨(R u112 Z2067 112),Z5813,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),Z6738,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3879,(R (R Z7393 u55 55) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5164,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2211,Z6074,Z2211,Z2211⟩,⟨Z3082,(R Z6877 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z741,Z4299,(R Z7600 u118 118),Z741⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5359,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2352 48),Z6292,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨(R u82 Z1028 82),Z4753,Z7768,(R u82 Z1028 82)⟩,⟨Z1867,Z5592,Z1867,Z1867⟩,⟨(R u113 Z2508 113),(R Z6582 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,Z7131,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3559,Z7161,Z160⟩,⟨(R u82 Z1138 82),Z4817,(R (R Z7819 u55 55) u119 119),(R u82 Z1138 82)⟩,⟨Z1941,Z5686,Z1941,Z1941⟩,⟨Z2646,Z6648,Z2646,Z2646⟩⟩,⟨⟨Z334,Z3771,(R (R Z7284 u74 74) u118 118),Z334⟩,⟨Z1385,Z5065,Z1385,Z1385⟩,⟨(R Z2131 u97 97),Z5869,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2991,(R (R Z6775 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z588,Z4035,(R Z7444 u77 77),Z588⟩,⟨Z1572,Z5225,Z1572,Z1572⟩,⟨Z2238,Z6134,Z2238,Z2238⟩,⟨Z3153,(R Z6908 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4411,(R Z7694 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5417,Z1770,Z1770⟩,⟨(R u48 Z2404 48),(R Z6406 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3353,(R (R Z7048 u74 74) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3633,(R Z7182 u74 74),(R Z190 u67 67)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4908,(R Z7847 u118 118),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1995,Z5721,Z1995,Z1995⟩,⟨Z2678,(R (R Z6694 u55 55) u119 119),Z2678,Z2678⟩⟩,⟨⟨Z377,Z3831,(R Z7305 u77 77),Z377⟩,⟨(R u32 Z1426 32),Z5101,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z5980,Z2159,Z2159⟩,⟨Z3031,(R Z6832 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z633,Z4135,(R (R Z7469 u77 77) u118 118),Z633⟩,⟨(R u96 Z1605 96),Z5262,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2275 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,(R Z6939 u77 77),Z3191,Z3191⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4539,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1819,Z5521,Z1819,Z1819⟩,⟨(R u112 Z2437 112),(R Z6512 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3399,(R Z7073 u77 77),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z263,Z3672,(R (R Z7222 u74 74) u118 118),Z263⟩,⟨(R u96 Z1242 96),Z4942,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5749,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,Z6721,Z2840,Z2840⟩⟩,⟨⟨Z478,Z3864,(R Z7365 u118 118),Z478⟩,⟨(R u21 Z1474 21),Z5137,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2193,Z6030,Z2193,Z2193⟩,⟨Z3052,Z6854,Z3052,Z3052⟩⟩,⟨⟨Z697,Z4223,(R Z7486 u77 77),Z697⟩,⟨(R u96 Z1649 96),Z5305,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u101 Z2326 101),(R Z6226 u74 74),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3260,Z6992,Z3260,Z3260⟩⟩,⟨⟨Z999,Z4695,Z7751,Z999⟩,⟨Z1850,Z5560,Z1850,Z1850⟩,⟨(R u112 Z2479 112),Z6548,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3446,Z7106,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z296,Z3719,(R Z7256 u74 74),Z296⟩,⟨(R Z1333 u18 18),Z5007,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2074 112),Z5831,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,(R (R Z6744 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z544,Z3883,(R Z7414 u77 77),Z544⟩,⟨(R u32 Z1522 32),Z5183,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2218,(R Z6082 u118 118),Z2218,Z2218⟩,⟨Z3101,Z6883,Z3101,Z3101⟩⟩,⟨⟨Z746,Z4335,(R Z7613 u118 118),Z746⟩,⟨(R (R Z1735 u2 2) u50 50),Z5365,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2362 48),(R Z6310 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,Z7020,Z3321,Z3321⟩⟩,⟨⟨Z1040,Z4758,Z7779,Z1040⟩,⟨(R u101 Z1899 101),Z5606,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6590,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3514,Z7135,Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37093 ok37093)
