import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s13650 : Store4 := (node (node (node (node (node (lf 286731) (lf 14027448525) (lf 3162371) (lf 9150548925446248644652)) (node (lf 2080595983) (lf 8389369941) (lf 3260743) (lf 17248239642)) (node (lf 16174686353) (lf 136905372803241) (lf 3441023) (lf 1126027458379579400)) (node (lf 1548465) (lf 1684415537855774774) (lf 8043555121041219354652) (lf 137447141638180))) (node (node (lf 42334217707533) (lf 48933972369477) (lf 3547567) (lf 9372026953419035902006)) (node (lf 1315075283132653602) (lf 6375989279) (lf 3318163) (lf 17248632906)) (node (lf 12416639145) (lf 62129722466349) (lf 963865983540641827) (lf 84671925010446)) (node (lf 179226167328840) (lf 113643749955257345633878072) (lf 8043681221830785957916) (lf 9076843010646034153510))) (node (node (lf 936845490254913678) (lf 122060287959250) (lf 3195163) (lf 9150666042126304673878)) (node (lf 31338833174565) (lf 1810593) (lf 3309929) (lf 111061479817290)) (node (lf 4094009373) (lf 1974385) (lf 5829873772398985314328) (lf 91269800181786)) (node (lf 43435877294091) (lf 1144052860663316666) (lf 6862999530218191224862) (lf 127557442535506))) (node (node (lf 32437539397643) (lf 67626072694859) (lf 3350935) (lf 141301337702412)) (node (lf 1433647) (lf 15638257831) (lf 3424633) (lf 294920)) (node (lf 8523341871) (lf 139104664576181) (lf 6346391615862070296604) (lf 16509747236)) (node (lf 42336231399437) (lf 14093889002893577470046) (lf 8043681222930297585694) (lf 9076743951245441122378)))) (node (node (node (lf 1188989886728896521) (lf 16174948553) (lf 3227907) (lf 9371783754641110941742)) (node (lf 999903581619609742) (lf 8389369885) (lf 3195211) (lf 91270269943844)) (node (lf 7986405415) (lf 9150666052579048063144) (lf 711647908310794256) (lf 10334978060)) (node (lf 1515681) (lf 140204310192311) (lf 8043591149838238384156) (lf 111061815083046))) (node (node (lf 43432789811215) (lf 14564368595) (lf 3211535) (lf 8043681238323460374586)) (node (lf 30239724216359) (lf 14967038159) (lf 3473761) (lf 17248878696)) (node (lf 16711622825) (lf 17114734823) (lf 5829873768000938803216) (lf 9530015758)) (node (lf 1646665) (lf 9445854496202495295672) (lf 8855419025868775440412) (lf 14093533252))) (node (node (lf 14295670941) (lf 5973401625) (lf 3178789) (lf 137449759055994)) (node (lf 57727112224777) (lf 2105553) (lf 3285391) (lf 1157560359734657128)) (node (lf 12685058221) (lf 16175145169) (lf 6862900447727854010392) (lf 115459056353306)) (node (lf 50033081278475) (lf 68727732084845) (lf 8043600158137004769310) (lf 137454523727976))) (node (node (lf 50031738740763) (lf 122610245066907) (lf 3473729) (lf 1157516373229092878)) (node (lf 11745419407) (lf 1908841) (lf 3539321) (lf 11140382728)) (node (lf 12819325087) (lf 139104664461525) (lf 7379409283991684235292) (lf 111057922768932)) (node (lf 1695823) (lf 14093889002893308837950) (lf 8855419026968287068190) (lf 9003056058540317540434)))) (node (node (node (lf 5033271307) (lf 185823505580115) (lf 3293443) (lf 7896107283534492270646)) (node (lf 270361) (lf 14832804045) (lf 3342667) (lf 127554154201124)) (node (lf 1107989974287311014) (lf 8255283307) (lf 927825091356811288) (lf 1107976775717404684)) (node (lf 2105505) (lf 9372063017957162926262) (lf 7379535384781250838556) (lf 135251071254566))) (node (node (lf 95668115996815) (lf 6376054867) (lf 3490065) (lf 8855419042361449857082)) (node (lf 100617059377319) (lf 778329) (lf 3162467) (lf 16510099574)) (node (lf 12685107355) (lf 17114652879) (lf 6862900443329807499280) (lf 9530343438)) (node (lf 7047028745) (lf 69827377979451) (lf 6862945487022662680606) (lf 16509747268))) (node (node (lf 5838921753) (lf 8120901657) (lf 3326245) (lf 10805411848)) (node (lf 127555698294953) (lf 23757406242) (lf 3482023) (lf 141303753916524)) (node (lf 1564735) (lf 16443662547) (lf 7379454317788934766616) (lf 135250265948186)) (node (lf 12175328519691929477130) (lf 68727329366109) (lf 7822257243650597011486) (lf 135256305746036))) (node (node (lf 102265185861787) (lf 138003407790235) (lf 3178821) (lf 945844441963970574)) (node (lf 3288702993) (lf 66527500509225) (lf 3391869) (lf 13556596744)) (node (lf 516153) (lf 9298276040563618513076) (lf 7895918118056491204636) (lf 1044950569250865188)) (node (lf 13893197967) (lf 1056895) (lf 7379517376979811090472) (lf 1099005860212736104)))) (node (node (node (lf 24740152582155) (lf 133055269994707) (lf 3416479) (lf 9371864823832450269238)) (node (lf 1319065) (lf 8523604059) (lf 3293523) (lf 1044926383820439590)) (node (lf 8120639541) (lf 62129722712109) (lf 918821190502735902) (lf 16509747212)) (node (lf 178125984563269) (lf 66528440393817) (lf 8855274910680699322396) (lf 1125991174495567910))) (node (node (lf 9346855575561) (lf 7986733143) (lf 3326231) (lf 7600977402648716738632)) (node (lf 126455515512999) (lf 106390194915959185433296928) (lf 3309923) (lf 17249026170)) (node (lf 4094124061) (lf 139654084739246) (lf 7896026197850478526480) (lf 7748542316153569624078)) (node (lf 127557846040777) (lf 13946306040904549089338) (lf 7527046288075924013086) (lf 13556875338))) (node (node (lf 10330573028833030774792) (lf 14564368537) (lf 3309863) (lf 1318924)) (node (lf 1523886) (lf 16242229476) (lf 3211639) (lf 9529573384)) (node (lf 8523341883) (lf 2007157) (lf 9371765728147973521432) (lf 14093533220)) (node (lf 14631403723) (lf 114852675792886373586534460) (lf 9150422816960100646942) (lf 1126015363751493700))) (node (node (lf 33537051025421) (lf 6241869909) (lf 3342661) (lf 1107974028549603342)) (node (lf 11879702701) (lf 136905372803301) (lf 3539325) (lf 16375513096)) (node (lf 96718788214909369626001440) (lf 66528440148023) (lf 9297870667660967264284) (lf 1126015363751493668)) (node (lf 5436448841) (lf 2105599) (lf 9371765739143089799212) (lf 9224480049914646020200))))) (node (node (node (node (lf 17314365450) (lf 16174948559) (lf 3187075) (lf 9372080991117006307372)) (node (lf 4228112411) (lf 6241820701) (lf 3293511) (lf 909815645750247450)) (node (lf 1482805) (lf 132506789159081) (lf 3473791) (lf 1108019656671526920)) (node (lf 1548449) (lf 140204444672215) (lf 6862972507520915324956) (lf 1108019656671526948))) (node (node (lf 42334217805837) (lf 51132995625029) (lf 3211529) (lf 9298276005921082507318)) (node (lf 1315079681179164706) (lf 8523603999) (lf 3375457) (lf 14094180434)) (node (lf 16711622839) (lf 13429788193594314407980) (lf 1080981565829988387) (lf 9529753614)) (node (lf 21878128712) (lf 136905775554793) (lf 8043708243428550230044) (lf 1098969576329019430))) (node (node (lf 114361021759633) (lf 135254830153943) (lf 3277083) (lf 9298276023513268551766)) (node (lf 22542605918217) (lf 1777873) (lf 3342697) (lf 1126010968322555978)) (node (lf 8389107757) (lf 13577380161132188794928) (lf 6862891440528599253016) (lf 747682205102555162)) (node (lf 58829979623499) (lf 1135045111048782010) (lf 8043591150937750011934) (lf 14093746258))) (node (node (lf 50029725442059) (lf 50033349713947) (lf 3375425) (lf 17247862796)) (node (lf 1360121175547961358) (lf 2023655) (lf 3449251) (lf 4563697672)) (node (lf 8523341855) (lf 139104933028053) (lf 6420178592157042720796) (lf 16778215460)) (node (lf 59928551661581) (lf 14093889002893577470014) (lf 8043708244528061857822) (lf 9003056054142271029322)))) (node (node (node (lf 1188989886728962057) (lf 16174948497) (lf 3252619) (lf 9371765743541136310324)) (node (lf 1318945) (lf 14832853205) (lf 3244363) (lf 1318948)) (node (lf 135802102669479) (lf 9150634525732254580904) (lf 783705503086960656) (lf 294924)) (node (lf 2105529) (lf 9372063017957968363734) (lf 6863008536317934354460) (lf 115459861659686))) (node (node (lf 43433863553039) (lf 1098999269854716114) (lf 3244303) (lf 8043708259921224646714)) (node (lf 1324083581899038754) (lf 17114587351) (lf 3490145) (lf 2105452)) (node (lf 1531963) (lf 17114734799) (lf 6862891436130552741904) (lf 111060204470286)) (node (lf 5436416069) (lf 2056315) (lf 9150566931048665137180) (lf 15570108484))) (node (node (lf 116560313417880) (lf 5973385241) (lf 3195173) (lf 88521021014024)) (node (lf 101166882300070) (lf 1712289) (lf 3408241) (lf 1126027460996972648)) (node (lf 12684992669) (lf 1153054011328954544) (lf 7379409281792660979736) (lf 127553684439066)) (node (lf 58829979607051) (lf 68727732084829) (lf 7379535385880762466334) (lf 16375513196))) (node (node (lf 10404368998033204142090) (lf 138003407855819) (lf 3506497) (lf 10805690382)) (node (lf 1433767) (lf 66528037642313) (lf 3187075) (lf 909818389160312840)) (node (lf 17114325179) (lf 139104664461493) (lf 7526983236581629083676) (lf 1098989367538040868)) (node (lf 5302214671) (lf 17114816759) (lf 9150566932148176764958) (lf 9076897078030818508882)))) (node (node (node (lf 1812062219) (lf 185823505596499) (lf 3318163) (lf 8855337975369133785142)) (node (lf 270353) (lf 16980353181) (lf 3162451) (lf 10805411876)) (node (lf 1107989974287311014) (lf 7315742795) (lf 711654505380560924) (lf 13556596748)) (node (lf 9445588753034933305504) (lf 9372058511608756486326) (lf 7600896313666168111132) (lf 137450094542886))) (node (node (lf 113260302041231) (lf 7986667603) (lf 3522833) (lf 9150566947541339553850)) (node (lf 127005338443943) (lf 778321) (lf 3195235) (lf 17248993398)) (node (lf 16845856923) (lf 17114652847) (lf 7526983229984559317008) (lf 135249460641806)) (node (lf 99135754527527676485861384) (lf 68727731871803) (lf 7379454321087469649950) (lf 16778215492))) (node (node (lf 5838921759) (lf 14564384981) (lf 3162407) (lf 141303753916424)) (node (lf 12550791341) (lf 1892581) (lf 3506545) (lf 137449758998636)) (node (lf 4228341815) (lf 16846348531) (lf 7527046284777389129752) (lf 11140382756)) (node (lf 12175328519692063694858) (lf 68727329366077) (lf 7896044219945569435678) (lf 137455463252086))) (node (node (lf 119857371906203) (lf 9224371956933029675210) (lf 3195205) (lf 1044923633766301710)) (node (lf 7583703085) (lf 1621361843598065704) (lf 3416479) (lf 14093533192)) (node (lf 516145) (lf 9150688575524852891828) (lf 8043492070646436053020) (lf 115455969345572)) (node (lf 999913480378728590) (lf 1056893) (lf 8855256902879259574312) (lf 1108013059601694824)))) (node (node (node (lf 42332338626571) (lf 133055538430163) (lf 3449251) (lf 9371900852629469298742)) (node (lf 1319057) (lf 6376087583) (lf 3342675) (lf 1318980)) (node (lf 3825541145) (lf 68726792478797) (lf 927828389891694622) (lf 7248314380)) (node (lf 178126521434181) (lf 66528440393785) (lf 9150422815860589019164) (lf 8560199068592405823526))) (node (node (lf 82209907429036952849072140) (lf 974935) (lf 3424537) (lf 9372081008709192351820)) (node (lf 126456052433063) (lf 2105567) (lf 3342691) (lf 8657928260)) (node (lf 8389107771) (lf 131956832059566) (lf 9371765723749927010320) (lf 8560199055398266290190)) (node (lf 127557846040777) (lf 140204578660539) (lf 8043555122140730982430) (lf 134153975529546))) (node (node (lf 118759605141657) (lf 1794139) (lf 3326247) (lf 111061479538700)) (node (lf 1417261) (lf 16443580645) (lf 3252619) (lf 945833992576417800)) (node (lf 4228309023) (lf 68727597867061) (lf 8043618169236979400728) (lf 15570108452)) (node (lf 14631420107) (lf 1153060609606779068) (lf 9297996769550045495326) (lf 127550597431364))) (node (node (lf 51129237069837) (lf 8389369947) (lf 3162439) (lf 1125988427059118094)) (node (lf 11879686313) (lf 132506789388489) (lf 3359103) (lf 16778215432)) (node (lf 1564833) (lf 69826975031351) (lf 9371657643955939688476) (lf 1099005860212703268)) (node (lf 7583965257) (lf 2105597) (lf 8043618180232095678508) (lf 9224480056511715786868))))) (node (node (node (node (lf 22541666230281) (lf 16174948557) (lf 3195139) (lf 8043618181331607306286)) (node (lf 6375596059) (lf 8389369933) (lf 3342663) (lf 945844442769276954)) (node (lf 134153036562613) (lf 136904835670185) (lf 3506559) (lf 747675606019325964)) (node (lf 2105533) (lf 140204444672183) (lf 8043564128240474112028) (lf 1126034055449444388))) (node (node (lf 9887797121270329483274) (lf 64327135158341) (lf 3293449) (lf 9372062982216054931510)) (node (lf 1315079681447600162) (lf 14967070927) (lf 3408225) (lf 17248698450)) (node (lf 12416622761) (lf 13429734148749316948012) (lf 1144031961552699427) (lf 91268994875406)) (node (lf 21878194248) (lf 9445854497302812229816) (lf 8043735265026314502172) (lf 9076897053841562697766))) (node (node (lf 14295670937) (lf 5973401685) (lf 3391773) (lf 9372081028500401651824)) (node (lf 57727112241189) (lf 2105561) (lf 3178861) (lf 1157560358258262098)) (node (lf 8389107741) (lf 13577380161131920359472) (lf 7526974227183351070744) (lf 10335322138)) (node (lf 50032947060747) (lf 1144052310303523002) (lf 6863008537417445982238) (lf 15570141288))) (node (node (lf 50031738724379) (lf 121510733439179) (lf 3408193) (lf 725164211931660302)) (node (lf 11142112670088899641358) (lf 1892519) (lf 3473785) (lf 115454224138248)) (node (lf 12819325111) (lf 139104933028021) (lf 6641539521041959993372) (lf 115454224400420)) (node (lf 120960239378634) (lf 115457138711704186634616894) (lf 8043735266125826129950) (lf 9076843030437243453514)))) (node (node (node (lf 1006739467) (lf 1728595) (lf 3260675) (lf 8043618184630142189620)) (node (lf 270367) (lf 14832853197) (lf 3260747) (lf 111061479538724)) (node (lf 135802505322663) (lf 9150666052579047833768) (lf 963849490866135056) (lf 11140382732)) (node (lf 1450145) (lf 9372063017957968363702) (lf 8043600157037493141532) (lf 127554489745446))) (node (node (lf 43433863667727) (lf 1761367) (lf 3440913) (lf 8043735281518988918842)) (node (lf 1324087979945549858) (lf 14966972575) (lf 3514795) (lf 16375513121)) (node (lf 67624059232283) (lf 17114734767) (lf 8043483056850111528976) (lf 115458251046926)) (node (lf 7047028805) (lf 69827377979499) (lf 9298140883638609985564) (lf 884804))) (node (node (lf 3691241497) (lf 8120901705) (lf 3227941) (lf 1318920)) (node (lf 1044936280432255142) (lf 9445732885817342951584) (lf 3441009) (lf 134151224066156)) (node (lf 16980091053) (lf 16577896691) (lf 7526983234382605828120) (lf 10335649818)) (node (lf 12175256455500821782538) (lf 68727732084797) (lf 7527109338470707314718) (lf 16509747308))) (node (node (lf 10404369013426501148682) (lf 120410684874907) (lf 3522881) (lf 17248141326)) (node (lf 1433743) (lf 66528037642281) (lf 3219847) (lf 91266713174024)) (node (lf 17114325175) (lf 139104664330421) (lf 7600770212876601507868) (lf 1107996566926999588)) (node (lf 14027448523) (lf 9445881521099733975230) (lf 9298140884738121613342) (lf 9224471030620763357266)))) (node (node (node (lf 5033287691) (lf 1089990970954121427) (lf 3326211) (lf 9150485880549023481910)) (node (lf 1319071) (lf 6376087639) (lf 3195219) (lf 11141390374)) (node (lf 3825655833) (lf 8255266891) (lf 837756396002107422) (lf 14093533196)) (node (lf 46734412161093) (lf 2039929) (lf 7822257242551085383708) (lf 91266713419814))) (node (node (lf 927837191354318991) (lf 712787) (lf 3211543) (lf 9298140900131284402234)) (node (lf 127005875314855) (lf 761945) (lf 3228003) (lf 16778215457)) (node (lf 1126004373065261210) (lf 17114456239) (lf 8043492064049366286352) (lf 78072573886478)) (node (lf 127557846040777) (lf 69827243499579) (lf 8043537107742221467678) (lf 115462277578826))) (node (node (lf 152837888065560) (lf 16711885015) (lf 3211559) (lf 137449758998536)) (node (lf 1425580) (lf 1990885) (lf 3539313) (lf 78066265194504)) (node (lf 4228341807) (lf 16577880275) (lf 7379517368183718068248) (lf 557092)) (node (lf 120410416455883) (lf 114852675792889672658288700) (lf 8043618172535514284062) (lf 115455969345604))) (node (node (lf 981886983952629915) (lf 8191345281055680184474) (lf 3227973) (lf 88520216379406)) (node (lf 3288670225) (lf 132506789404873) (lf 3473789) (lf 15570108424)) (node (lf 1056831) (lf 2023543) (lf 8855148809891132719132) (lf 1098993765584617508)) (node (lf 5436465229) (lf 1056889) (lf 9150404808059149271080) (lf 9076897090125446414440)))) (node (node (node (lf 24740957921293) (lf 133055538446547) (lf 3482023) (lf 9150566945342316298294)) (node (lf 303139) (lf 8523604055) (lf 3391829) (lf 2105412)) (node (lf 8120639513) (lf 68727060930637) (lf 963857187447529502) (lf 137447141310476)) (node (lf 178126521466949) (lf 113643749955258445950812216) (lf 9297996768450533867548) (lf 9002920926362240368678))) (node (node (lf 82209907429036952849072136) (lf 135804250415315) (lf 3490073) (lf 9150666037728258162766)) (node (lf 1384489) (lf 1826977) (lf 3178857) (lf 17247862852)) (node (lf 4094074909) (lf 139654084542638) (lf 8043618164838932889616) (lf 10335059994)) (node (lf 1663051) (lf 1144052860663513306) (lf 6862972508620426952734) (lf 135253487173706))) (node (node (lf 32437673631771) (lf 67626206978075) (lf 3359023) (lf 111059332055052)) (node (lf 59926403915789) (lf 1908967) (lf 3277175) (lf 10334978056)) (node (lf 8523341879) (lf 1675407239156768852) (lf 7896107267041817853976) (lf 884772)) (node (lf 1679437) (lf 1153060609204125884) (lf 9371783745845017919518) (lf 135247849947204))) (node (node (lf 10478164998020239958028) (lf 6241869853) (lf 3211591) (lf 1157516374034399258)) (node (lf 11879686289) (lf 128108474212521) (lf 3383707) (lf 1044946171204288520)) (node (lf 2105535) (lf 1684415537923153974) (lf 6862945485923151052828) (lf 1108013059601661988)) (node (lf 5436416017) (lf 2105593) (lf 9150512896649229615148) (lf 5436416017))))) (node (node (node (node (lf 40133852274697) (lf 14027432081) (lf 3219847) (lf 9297996778346138517550)) (node (lf 999903581619609754) (lf 6241755165) (lf 3457353) (lf 1157540563290570778)) (node (lf 1499191) (lf 9150666052579048063176) (lf 3539327) (lf 747682203089190924)) (node (lf 1515697) (lf 136905775308983) (lf 6862999529118679597084) (lf 11140628518))) (node (node (lf 25840603766799) (lf 12544308438262711230532) (lf 3244301) (lf 9372080996614564446262)) (node (lf 1368103) (lf 14967070879) (lf 3440993) (lf 15570575464)) (node (lf 16711622837) (lf 13429788191944845393964) (lf 7526956208386795044880) (lf 9076545759876487626766)) (node (lf 21878194254) (lf 9445854497302006923448) (lf 8043744272225569259548) (lf 13556596804))) (node (node (lf 1745053) (lf 5973401673) (lf 3490077) (lf 88520216551438)) (node (lf 57727112241161) (lf 1777825) (lf 3244397) (lf 141302814310504)) (node (lf 12685107373) (lf 111225898279994892218925104) (lf 8043483061248158040088) (lf 111061009776666)) (node (lf 58829040082955) (lf 2072701) (lf 7379517371482252951582) (lf 135255500439656))) (node (node (lf 50029859659787) (lf 122610245066955) (lf 3440961) (lf 747686058359308302)) (node (lf 11879702695) (lf 16577781927) (lf 3506553) (lf 127550328438792)) (node (lf 12819325103) (lf 136905641074869) (lf 6862900449926877265948) (lf 945866977925742628)) (node (lf 14765654221) (lf 14093889002893577273406) (lf 8043744273325080887326) (lf 9076897073632771997770)))) (node (node (node (lf 1812045835) (lf 185823237144659) (lf 3285391) (lf 8043618185729653817398)) (node (lf 270365) (lf 16980353243) (lf 3293515) (lf 115459526115364)) (node (lf 104465954168998) (lf 9150666052578913616040) (lf 783709901133471768) (lf 1044926379994693644)) (node (lf 2105521) (lf 9372063017957968232630) (lf 9371765730346996776988) (lf 11140956198))) (node (node (lf 9961593105864873598986) (lf 5973401683) (lf 3457297) (lf 8043744288718243676218)) (node (lf 1324087980348203042) (lf 17114587295) (lf 3539297) (lf 17248977012)) (node (lf 67624193450011) (lf 16174932143) (lf 6346391609265000529936) (lf 127552879132686)) (node (lf 4899512329) (lf 69827377979483) (lf 9371927859933582409756) (lf 16375513156))) (node (node (lf 5838725145) (lf 5973286937) (lf 3309861) (lf 111061479538696)) (node (lf 1044936280432255142) (lf 876579) (lf 3457393) (lf 141303619682412)) (node (lf 16980091037) (lf 16846332147) (lf 8043492068447412797464) (lf 134150754304026)) (node (lf 12175328513094859710474) (lf 68727732019293) (lf 7600896314765679738910) (lf 16778215532))) (node (node (lf 120409073901723) (lf 138003407855771) (lf 3547567) (lf 909815644944941070)) (node (lf 3288719377) (lf 62129453998121) (lf 3277179) (lf 557064)) (node (lf 516157) (lf 9298276040563618513108) (lf 7822131141761518780444) (lf 1126010965704917028)) (node (lf 14966972619) (lf 2105473) (lf 9371927861033094037534) (lf 9224480037820018114642)))) (node (node (node (lf 5033385995) (lf 119861130461395) (lf 3350935) (lf 9371846809433940754486)) (node (lf 1319069) (lf 6376087631) (lf 3277139) (lf 17248337958)) (node (lf 3825639449) (lf 68727060930667) (lf 900806791724818462) (lf 15570108428)) (node (lf 1459212463857270853) (lf 66528440393833) (lf 8043618171436002656284) (lf 1107976775717650470))) (node (node (lf 113261375897743) (lf 7986667603) (lf 3277079) (lf 9371927876426256826426)) (node (lf 100067236446375) (lf 1056857) (lf 3260771) (lf 16778535034)) (node (lf 4094124085) (lf 139654084739278) (lf 7379517363785671557136) (lf 1125977980356034574)) (node (lf 14497218761) (lf 13946297033705294348346) (lf 6862963501421172195358) (lf 127556905664586))) (node (node (lf 152837888065566) (lf 16711885013) (lf 3260711) (lf 88521021014028)) (node (lf 1523884) (lf 1990887) (lf 3309941) (lf 98312)) (node (lf 4228341791) (lf 16846315731) (lf 7896026202248525037592) (lf 13556596772)) (node (lf 13826097355) (lf 114852675792889672121417788) (lf 8855274911780210950174) (lf 1108000964973576260))) (node (node (lf 119859250954395) (lf 9224371956933029609626) (lf 3293509) (lf 1098966829294845966)) (node (lf 7583703057) (lf 128108608430249) (lf 3506557) (lf 884744)) (node (lf 466993) (lf 69827109511255) (lf 9150296715071022415900) (lf 1108000964973576228)) (node (lf 5436465169) (lf 1056881) (lf 8043618178033072422952) (lf 9224471042715391262824)))) (node (node (node (lf 42333143965709) (lf 1744981) (lf 3514795) (lf 9150666024534118629430)) (node (lf 319523) (lf 8523604047) (lf 3539285) (lf 13557309514)) (node (lf 12416639157) (lf 68727060930605) (lf 981871586225446942) (lf 6125012664882062114830)) (node (lf 5839118409) (lf 113643749955258445145505848) (lf 9371783744745506291740) (lf 9003056034351061729318))) (node (node (lf 82209907429036952849055752) (lf 1108007568621101266) (lf 3522841) (lf 8855401042256591503444)) (node (lf 26940786663461) (lf 2105565) (lf 3211625) (lf 137449758998596)) (node (lf 8389107765) (lf 139653413453998) (lf 9372080975723843518480) (lf 945840589646364698)) (node (lf 58829174317131) (lf 1144052860663513274) (lf 8043564129339985739806) (lf 137452510462026))) (node (node (lf 50029859676187) (lf 67626341195803) (lf 3506479) (lf 115459526115340)) (node (lf 12617908397) (lf 16577798375) (lf 3375481) (lf 1044919782924828680)) (node (lf 4228243487) (lf 139104664576213) (lf 6198817663272125448220) (lf 16375513124)) (node (lf 59928551710789) (lf 2089087) (lf 7896107270340352737310) (lf 9002956974950468698186))) (node (node (lf 12684861595) (lf 6241820749) (lf 3227975) (lf 10805788698)) (node (lf 16174686381) (lf 136905372803273) (lf 3408255) (lf 1108013059601661960)) (node (lf 1548473) (lf 1684412239320891446) (lf 8043537106642709839900) (lf 135247849947172)) (node (lf 7583965201) (lf 2105585) (lf 7896161321232462676012) (lf 7583965201))))))
set_option maxRecDepth 524288 in
private def p13650 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcdc0f4833901c211fc15d87ff082e0ff41628309020e0e4612083908967041c116830888ff01243ff83f907fe0cdc0f4833901c203b423f447d813e11f427684b305a20c44355447f887a11fc11d86b288ff0c24334867d034e004c040847e890f090c10e42f185e2121c36844cf872e0dfa266c26d03b512ee0d3837f090212c626484dc814b027405244ad899213ba053c271014d121e0558311102d06161e4818480930b94024446789da11f40d1444784b6084a184c3090ff901261718048815f027c05743bd80060ef422c441b85a2000c1de84b880930b7402441e58476111a024c17d03160444024841b087a0794354443d887a1a5a223c2350d891106136821c8877069c001847d09da10120f2c3ff07fa10ec0f2861305da185221ec1090d6510ee1ff83fd0be617d417585f08867205c056443189760b42215c22d034d0da604f844086bf00a401585be805f02040178003101e10aa105c08f02360162080c35f06d20b62020c20b020201020eac20103a90d161fb834487af0fec093836507490a1e0a283d680fb024c00f828700f9034e06980ac857f03a406c418585920fec1fc82bf03ce061431d442f895a10c2216c0f703fe00ea210c34d05b60b7c16c441f895a111a20ec41d0b5e167c034857a883b10742ee805f0c6d1076032805d0bdd106e16482c503751066271843a881b119c0bc43ef812210b21ecc4ad08790d1e20f8091087a0162190c2b9007612a4187c41d085d064627684d8831f1034001418587f60fe41ff8645059206440c781850086037c29f860300420c84331430d884210ca0d0c1a1060f2014168424d89620b420e7c2d11006073a0fdc41d099d050e18782d3061903ce26884868093063c0c580cc808b0ffc1fe83fb07f20fbc31386210c4a209430b81fb049a0bac02285590122047440a85f901e60c7c1a384cd083610ec02c83f9008a15644128617000e1a8429d4045831e061406f80490c360fe41ff862107fa18941fd86270bf20c7c367835b0089012630d83f907fe18841fe8625104a185c17581fb07f6189c1f783590c160b6c18382d706e218642fc80f3063e050c1a384cb083213c41ec82890092163a30cc60b05b60ff41ff8825060e0b84187818b0195182e1fc83ff0c420ff431288250c2e0bac1fd862705920afc363831d0c310116022860a8c370fec1fc86270c360ffc31088250c2e0b2415f86bd0c33079c30c46bd863a065435e482585920b140db482181d602ea216c03f085a106c21d8058902b063c0c280de8d4b202423d44f389e613c2350c2c90322063c021469d889e11de2508476887f108421f447185a211c427584b08d0300540e744978006125c264840c88b70b8c19b40af902e02ba069c45b01a60692065c0fb019519b615c83e509f6128a1a5c3ff06951196232817883ab07540f946418c8205e21c7c38f05ae0e42329c421095d138620d84e0893b13cc24e44ab883e12ac15c464188c613ee27e84fa886b13b421a463d860a0ea231cc16501b105260a481048c3f0b8416c448b891610d202dc09900b51156245845488ff00bc23f84db08550e4e1f582e307250fa61f883e88c030fcc144817900fa1194222c4f3088917f61fb834502f2133c2688468898b0fcc1fb8322890713ac2624441902e02aa21bc4b305a110a62648436882f0d5440a44138942120a204c409000510462248452880f000c1dec41308210c6620b845a8613116c0d380d3882e1212053c0a701a60d4c171881481a70ffc1fd83f901a60b4c16a833706720ef41df81e901c2096c09580ed0d0219b4009808100da00bc22084ed08510bc6063865285df08d40d3423f813e0ffc1fe8307061206a405e81a30156120c250845883cb0ffc1fe82ef05e2187a069c3fb07f21acc34080d3069e0ef412d81e5047e1a8400b8600847f07a412d826b10421a920f2c3fb07f2034c1a783bd04b60ff4359809f07fe0b1415d8337067a0b7407080ed0d5219b40f2826b0d4a08fc1198213092a101c22a847d0156069417782f10c81079635586a905920b1415f86a103d61a740da81e5035a077c31c40d38d661a0404f83ff07fa0fec1fc86af06321a941ab83bd077e096c13586a1002e0b6416e86a9072e180419e80d301da19b435581eb102217f4190863c8c031a840f486010912101c23e88238476069a300c1d306261aaa18cc6af0d66180418c864384b6208a300c20d0d660ffc1fe83fb07f20b1415d8337067a0b5c16e83bf047e1aa40698233072e19043008643063e1aaa411c1e9104308cc31fc1a70bff084c25bc47d091713b424a4319813e0ffc1fd83f907820ef416b833901a60c64355440f89b6122a18cc6af07fe083435982c5057e0aec115869d044a103c168823f046618fc18c85fe88070674200c47108061004001440f896e103c24b881f846e083a228c41708a120764048492900f000c40380a48933128424c481b85a2084425b88198992125a40bc2d108aa13b4259481587fa0fe40c5817d021e0e32409c4b705a11126275844890230c4c40548039006122a407c4db0811102e20581d2891f1284247480d83be0742405c1d10817102c245480989d611c2403c44909d61002402c4b3096b13b423e440b881612d4168480389b612d2400c4ed08a91ffe1ff83f901d60ce23fec09f015d) (ReplayFast.packedGroup 6 0x27404f875300aa1cf4020814700b703ac06a40418112027428a80d702961d74385851300ca147c0ea851903c61d52000c0410002027439180810e7a0156098808900fe01c2020c09d0e46027c3a981e9005200b407582e5067601042854001813a1c8c040873d0556041c04f87530c260004167816d00aa08d411d87590ec20d5410c810d05ce042c10e828b0326096c134826d04de1d5c3b181d3091a12b409580e70a1e096402d412b8c260b3c07080d902560ee41ef838b04ae0114156820306710ab602d851080ab069c202805482db027439182ab020e027c3a98613009e069c24084b1055a0384013850d0082148c1578525070205b43b0810b032603f406a42af87be038404e809f0ea60d041728338855b0274155809f0ea603ac29042ab813a027c3a980eb013a08b415581a7090212c4156809f0ea6184c172833901b203540b2814701fe064c09080b8855b08b4083809d07be0e241c0876085570274391809f0ea607a40f5875701d60b940ed80d9067e0eec15541698172029e31180d88113027404f8753014e03ac17282ad0c1605a404442ad855a0abc19f40a7813a184c04f8753014e1882311c0d501f703ec0a381928c43027404f875301d2187617280b8814f03a417282bf01aa029c0a3816901f604840c940b78c7202da30cc619033900c607480308c2b185430dc66b001a196230cc81d0421185e007865888db08d431f403383d200ca229c0c3015611b422946158d16185407080e90d2a186422588010c2e02aa30cc0db0d2a028430bc0c30c99185604d80950061184e04e868a8c1703ac06c4405880a1212154c253054f0aa4022408785c60fac1c5406f82d20a9c037808686f3200425a81a506f202b21f3c2dd08c104a609483e6823304641ad80a285570aac0b6838905890bee17d834a85eb0d2c15d82f50c13118419b436186c20b62166c26b03b1059e06a816701ad0a3614682910435011602282cc832701140c9460783ba180e0f481d68c0304ac06c45f98b1e17b22fac05f0b3917ce00684068bdf181c30483af0c09177615181630cd911c6238819c8b7709bc03945b78ac216ec03285b68b5f04cc06b4471813a11c2219c09f0865034e04f823b0212034a2cfc4770335163e31a805d0b5915ee00b81d28ab313841d2453f81c2035229dc3f9064913f613681d889e3174c2e280510a91119e1e9823e884707ac233868086ef108c24a41a186ee0682277c35705b111be237832689db031405544db813a136a275c439034d111e22381da89c71a7405244dd8026101a26dc471033513662798390891309841094025801a0092233c46709110d1e1a3817889a306b40cc86a5034505de04983a7074a0c3c20c803d02ee0162264c35704de086a263c1df033a074425fc21f04b6086a25ec109015912e611684b7843e086210ac22d043e0852257c1e9067d12a6330865f0325129e3438685032512961cb82f288af12c422b445d846e1172251c2330349128632083e2890f077c0ce447f82460b2223ec25b045a11aa237c483049911b6224844288d70d5c10e440188020662234c1eb0826069a231c413034911861a782db05b1117608480568887030c050444182121ff2183c3070349073e0ef81ce84ab0954164443d834a10e625b820e87db06bc0d24025807210241f68024885b11d41fc832686ff06441bf4427844a083a212c4ab0a09108e25a81a4882f098c109441583d6069a1fec08f0c01082e125820a850f0fcc14343e787fa18f21d0c3f507410e7e1fa839e87cb0fc41f243e387e20f9a1f0c3f107c10e761f883e281470fd41ce40a1813a0282048c09d014500fe049803e8077024c01d4059812201621eac3f307a90d0e1fb834280071184001440588c210e21ffc4a108490fee264844287f3136c26343ed89b6109a1eec4ed097d0f6e2768422875313ac25e42d189720b4215cc4af05710e9e25482b8874b129c15c4391894a0ae21c7c4a3057105e6235817886f711a40bc4003882a000a152c405000500f6049803c815b027c05640ab813e02aa0eac2a503a90496049842c819704940654149824a0522021c09b0085022604a8088810f0254043433787f60f72184c3fd07510bc61fe83a685930ff41d242c587f20fb215dc3fb07b5010604d8040847f05e415c865308d907ce231817883cb05e4237846c805f004c017418b802e077c408418589fa11720bec12b01b6035a053c0e90175012609980d8808b01243ff8045014e012420b40a780921ffc022804907fa0fe416282bb031605f40878390808b01243ff8697071e0b241fc804907fe0cdc15d833901da07cc07081e90ffe011402482c5057608fc16a81e504da121a022c2c907f201241ff833705760ce407681f3071e029c02282d5030a08b4220843c830b01241fc83ff066e07a40d3847d0d71011616483f900920ffc19b82bb067203b40f9838f014e10f413682d906a21ae41ff8049013e0fe419c80e10ffe0c2402282f10d9101160be818b02220ff41fd8185008a0ddc30e83af0c450616355837b030a1aba053c3fb07f204cc05383c0887b01243ff83f907fe0cdc0f4833901c20792184c04907f20ffc19b81e908fa069a0f2c43d03ca0c221c7c0490ffe1a5c02483f90ffe11fc1fe818b02fa1344116810f071d13461fc804907fe)) (q (ReplayFast.packedGroup 6 0x26c296808b07c61404282850709c207941d080ef07a21614255832f03ee168a051c3f3012e026c296812d012a022c1ba80a305d20e7c26f84e909f6079407780f70b0a16a4196839d0839028e1ba812d0da60fcc04b809b0a5a022c165818d06961b2c2d480f705da0c7c0f2857f0b0213a4051811906b205242c4412f82760fcc1e38095012e15cc0ab809b0a5a095c09682c70312022c165818d025e0f0420e824506960bc418485a906ea0d6407b839d09fe141c27981e507aa045c140858906ce1692122c12d012e026c2968655000e00142d083050afd05de0028654825f0f1c16382bd031205ec09782c505920d3c1e1412f812a025c2b98257070a01342c6412d857a025c0bd83ab02ee0b140968385070604bc122825704ba01742d380530b19097604a85c900a2179a122c0950baa18bc029860e825f0eac16081830576025404c812f02e6091402f84f0848b025404b856702eb01342c5412f812a025c0ba412d82ee0b040c183ab0576025404b812d025e05d60348065076615e2097c3ab057a05ec16283750136025c13a812f048a05d402f852b03fe07dc2cc832b0b2509160b98251023a0b040c183ab057608341f9825f04ba026c04580970596063412284ab05d2139c1a580a3079a08fc0d0805f0a5603dc2cc41a18136025429880f70bad04be160818307560aec1068173057a05ec1628375034204ba13ac095012e176402f859a841b025404b820c8343026c04b817500be057c295858303fe0cb42cc41758136025429881ff03ee175c19585ce82e7025404b80990a86017c2a4412f82e605c40ba825f04ba0254045809705960634128824509560ba427384d30696028c1e483430bae017c2cc412d87560af40bd8177058a0dd416081830576026c04a808b0596063404c81a106960aac09685d50a7a18d42ad86330c620fcc0a2811d04a203dc0ff827501060792096c09b012a022c096812f04ae01742f585ed0a6a0aa42f442ab8136022c04b80990b2e16b42d5852d0a8e16a4096812f05530fcc08e825101ee07fc0f2827589d2135405183c9068506861d582bd02f605dc16283750582060c15d8095012e0ba40d0812d025e09d415485ab00ba17aa154c25706ea022c1fa811d04a20e7c27284e903f607941548245010a026c04a8535017203bc2f4832d0b7d0aa604d8095051a017429a80b903ee17a419585e2851b026c04b852d017207dc2d4832b0b4509d6160818307560aec04a809704b216b41e583cf08421b3212cc05d051217b212bc095012e02642a7805d0a8d09161fa811d04a215641cf41a18136025404580970132175429e86350b2e156c31983f305120474128839f09ca139c0fd80b90c620cac31582a103ee12aa0bbc2c103060eac15d809b012a025c165818d013210741f8825904ae175429e86350b2e156c1518289034203dc07a80ef0c6217dc2f7834b06020c0c19786330c5218ac128800703fa00a40bb41a1812e165c160818307560aec31a8289028a02542ea82a302c602642ad809b0a7a0fc404582cb031a09140bc81e50a0e0fa41ba82750c620d2c0d0863305fe18a40fe824f047d068604b85970582060c1d582bb0c6a0a241d680950baa0a8c04c855b013614f41f886130116094425581fd03ee068213ac08b03ca135404c855b013614f4163818903fe02e411f82e904a20bc43194245812a175415181630132156c04d853d07e20b1c0c4808b0236045408e81170bee183c319860d04d218c40ff827505e203f41ba83870c5a0fa43178245084909d61748305068a18a4269824f095509a6165818d06020d2a01ec03d061e0dea12cc095012e0ed41d885f884af025404b83af041b17d42ed4209866a0f12101c1d3090a068a07cc0f901bd08060d68306824f0f9c16240fd824e0d9c184404381fa010a0eac0130005074e04f8002837f076410081da833f12440e9419384020d5c146835708d60aa410d416b833206fc0d1413182d60b0415e8131041a09d41398097012a04cc038418181c218020b6c24d101202d2082c189012e060c04c8105009505ae0b5861a82d306a405e830a828f0b2c16081e6826304c430b8147001a05a40b5c09b012a03b40f8803482d319c413686648297104405041478312060c0c6817b095209b432b413182621a7c00a866a826303b430a80d4825703b406c412387460dc208fc3c908dd04360a283d48217087c02540e9812a02642d9804d0aa1039e04d80990be215540028536817707ac21d40b981ee07fc1a240b783e2075a05ac1ad0331029e1e08089878a0d3c19b407f82d60b1202ac133066a0f02020c4d907a900de0d781988003027404f875301d6027404f875305ca027404f87530176184c04e809f0ea600040748037021a0b9c0858168806f0274309809f0ea6000404480e900621d8401b80410172029c0b282be808302d406a8039016e03f40c940378112027404f8753000203a401b81e9020e048408f812301720b4c16b82e1104608ec3ad847b09760e5c404875f06e6087c3aa81ad033500e606c814701a90006155809d0e46022404f87530c26000428e823b0ec2043408580410326039c06a80fd0a121c2c01c86e08083027404f87530112147411d876105ce08d43ac8355030201040f4819f0a2e03ac19d820905f60b62020c0890a36) (q (ReplayFast.packedGroup 6 0x9440204079812e060c160827b04f216742ca805d82020cda020c09b012e14ac0ff80f707ee0b1c04582cb0956134c1a282e9007b0bac0dc85908053025404b80290baa0104318803d02c6057c20e832d0c0900f604b80290b2e02542ea82cb031a0104318834b00c2163c0a282890132156c01e863304a2047402e809b0a7a04b40458079083a0a8c1f185050a0e12ac0f281f701de18ac197860480f3026c29e80950baa022c196832b0c0a18ac07782a103ee08fa030c18305820aec1f3833680830264014855b007a18cc128811d00ba025c2cb809b0a7a02542ea81890116060c160818d01ee07fc020858f05760cdc1a7807b00c204f40a080790c1a17ec1f7836b000a17dc065861f01a101ee04a80830ba9018604281ff01ee08fc0bc807b085e02040924041810a051414481ff01ee094408e8083047d00f602e80290132156c04b8597013614f404a85d5025a0b1c0c4808b03060b04059803d0236045408b85f70c1e183413480a30c6210740ff82a300820cdc16481290b1e0dd43148289049e1772020c0990ab6025c2cb80950baa022c1ac836706ca18b42c782830496010202ec029012a1754096809703060b2c160818d07ee0fc41f986490c6210742c7834b0652182201ec02901ea02cc01e80990ab6025c2cb809b0a7a02542ea812d058e06240458183058206340bc846507b201842798629016217dc002820b0c5a017419b83090b1e0bfc14482870c620c7c06f85fa816300a407a80b3007a026c29e812d04d202c40ff863081eb02542ea809702c6056c20e80a30c1d02ce04b80290b2e02542ea8183058204f40a2860d0216163a058c0990ab6025c2cb809b0a7a02542ea82c7011605e423284f300c218a4094805d0c5a0a0c1258085047d01861ec824f019901761ac83630b1e0a241ea403d813614f407a80f70bee09a43184029825a026c04a808b012e095c014805d027214d401e82b1056e0ad41258249049e09442f285e70bc217ac0308089083a02c405981e501ea03dc2da80e30bd102ce16380950236045c2da85c306ce04a2058c2c70312025428384f907ca0dd4164835906c6055a044c2c7057a06240bd838305e2049c1644061812a025c0a981590b92028c20e403d812a00a402e809b0a6a04e412b809700c216d400280f50236022420e803d0bd207fc1f78095012e060c0c6801d01be16da01ec09b012a14d4045832b065a178c01a85bf03ee0d7c0aa86470079022612b811b0136025402e85350272022c1f881590111018604a802900ba026c29a8257025a022c04b8183058202cc0308171022a047408b85c90bd6170c13485e903fe028c20e80b106ea0e1c2f3829d07ca1414255825902170d9419b40b1812a017404d853502720b1c0c483d705e211fc12c85ed05d20d641ea84f503f602e2051c2c7057a06240bd838505e2049c23f40618052017404a8061025a025c051815502a605642df85c9083a02c419685e9021617b419a8185031205ec08841858c260fac3698317063a076c40586c28217060c1608337025e097a051c02900ba02cc04d80950a6a04b4045809703060b0405180ef01ee16fc2f480e3065e0cb42f085e3083a029c0fe829f05760f8c12c8424814700a402e80b30136025429a813904ae04b4163808b03ca103427c8419019a178405185c3021617ac094835906ca09640abc3d50bd9042e014805d012a028c2e18257013614d404580b30272103420c8179019a178407185e9083e079424f84f900c2184c0c182c102160cdc1ac836d0bca0a0c03e40a3811600a402e80b30272103420c82570146016203ec07d0802089a085c029027201740968095012e09642f6828707aa0d6c18f83590b8605242db40e385960634181834a819b001c02c40b3812a0fdc1fa85e904d217aa051c0950052017404d853504ae060c16582c1031a001c2f080a307ee0fcc2f482f50bd9028e014809500ba184c12b809b0a6a01840018479000e17840818139025a0b1c04582cb058205e420f807d014617940cb86bf03760bf417b82d908c20d5c11540a3812e02640854029812e060c1608099014616b419b802906ca0d8c0254089800a03d41a340298582060c04b80a30b5a0aec19b834f012a15cc0ab8257059606342d58245069616a40448029026e16241b582d9016615fc17686a6816706240c680cd01660362014c097013614b407b8251023a0fd41ac80950ae6022c0f281f309d206141d082ed0afe038c01380290b0a0cd42d140e3812a025c2b9804d01c616342c2825f8312063405880cc8113025c05185ad0582060c04482ba848b0b040c182bb066e0d3c1e2812f857a05ec21081268147025404b857302ae026c2968257078e04ec09785ab023a094405183c1048a0ba412f80ef01ee161419685a884bf0f1c1e0811d07e6025c04d852d012a15cc04581e503e613540c2828d0bfa16a4195832d0b46161401480e2848b047404b809b0a5a022c165818d069616a407b81ff048a17f212ec3530785091604b818d05960d2c2d482eb0b4206d616382cb0369028e1f98097013614b404a8573025a0af404582cb031a05ec36980a3058a1074151824505d20d2c2d480f70941091604a80970ae60a8c1f9809b0a5a022c12285a901ee07fc0f2823f09d20f441d04245812a025c2b982a307e6) (ReplayFast.packedGroup 6 0x64c0ed408788aa083a042c1c50421020e0e9843080cf070c0e3806680fb098418a881a80f7035c0b3813480f3096c0ee81d880d308940344075844a08d4034c20f092a124c25a8809033a181c0d34067892e0842032c0150175018e18981ce80c30d4c1c9405f86a6021a02ec37905e5016611284a3046610e201fc25b045a087201ec23b034900ee0f881da80530c4408f4027804e025404b80750cfd009e163818901360254045809703060b0404c812d0052009c03480650a8214a401d857507ee03dc0ff803d007e1074033815905760f8c2bc84ff0a0613ec13d813b09e607ec1c783d5068a09441ac82e9061215da01fc03d012e00a40138069013602540328529007615d40ff83f70116060c160803f00b2017c05c84d300ba12aa02fc029004e01a4032803f007a025c04d80950a5200ec2ba81ff07ee04b416381890116060c16082e900be0dd41f582bb0da615e413d813b063e0e441d285b709e613841ea8359061215dc17681190abe05242b2405f85d2025c04a82c703120bc42bb82eb036a15a202ec27b04f215e402e856e80b3025c04d80950a520b1c0c482dd05ca0b8c199833105e2158c01a856d0aee00ac33c86730cce0bac17680d2807f025c04a80990a8209241288571011215da01ec0970052009c0328069012a0a5c2b68299083a060c1608331007a04ec09b85790aca0cdc1b58360807b009c014806900ca025404b8299083a0a5c2b683350ac6055404c8541052a15c40448577023a026c294803b0aea07fc07b82c701160b2c2fe82e905d606e42b4403b8052009c0328069012a025c01d8299052e1074195856c807700a4013806900ca00f401d8095012e0b2c0c6834b00c215e409d827b07e6026c29480990a8204b41638189011612ac15c84f7087e0f541ac803f0ad2001c02c85770592097432a4059812a026404b8541023a016201fc03d012a025c04d85290132150403180e30aee157c08e800500b100f604a8099012e150412782510ad2018c2bb403b804e0254014806900ca025c165818d069601842bc813b07e6026c29480990a8204b404582b303ee07f42b6856906560cbc031841d0ac615dc0ac80ef023a1282013c029025a026c04a808b012e060c16582c1031a05cc01385670a6201ec01e8275023a00ec15981ff03ee07f42eb85cf0b960cac19782f5083a16f4106816101de0514250403b805205cc01e827504a2047403d8095012e009c2b3827d013614c4045803b083a0a6415c843f007e033403e85cb000a038c2d8403f805205cc01e827504a2022c04a8097004e159c13e807b0076107414c84ab09a613dc282809b0a6204b40c182c10bae02e403383e307c20aec0b7839707aa083201dc07b005205cc01e827504a2025404b80270ace09f4045807905720c3404d85310106173c01f832d0b7a03bc015805f007500fe04a802700f600a40b9803d04ea094404b856704fa022c03c82b9087e047404d8531058e0b2c01f408380f600a40b9803d04ea094404a8097004e159c13e808b00f20ae421f811d013614c416382cb065600fe01f80cd0372172a03ec43f00b101e60148095004e0a5c2e7833501b100fe1748027012a175c01480970ace09f404d8531025a018405c820d099613cc143831f008216da01ec07b012a009c014809700f200fc01e82950532174c044841c80f70254013809703060b2c160818d07ee0fc41f985d7083a176c1a5812f066d00fe04a8027012e159c0148173058e06241258249049e17442e985cb0112107403181a100be00fc178830901fa0e1c1b185c10b8a083409f811702ba0ff201fc063034202542eb8079013614c417483050b62001401f842f09a60d1202fc095013614c404b856705960b0400f805e80c70b2c0c6806280f3025404d8531059606340ff81fd0bae172c031c2ff069500f60148095012e009c2b3827d013614c40b9808b059606342558391057213dc222849d087e00f42eb834b04d20bfc2d885cb0236033201ec029012a025c013856700c609f40b9812d03060b2c160803d06b20cdc1068287063a017e0f385cc8083060c0c680de807b025404d8531012e159c3098183058204342ed833706c60d942e885c1022e04f4066807c804f026c04b802900be14ac01e859903fe03dc04a8027083a0fc4041829b02e604b416381890116060c16083e30a0614140fd834505d2019c15d820d04f612ac128827500820c22033c1830582029a020c35909fe13cc282808b012e09ec1ea84ab027e092c2c383670b2900f604a8097004e10741f88083013600a402f852b053605cc09682cb031a0d2c174806107c608341e085010a0a141c13d86d309c200f413a826902ee15f201ec09b012e14ac045811d04a20e8425583d303ee07942c980ef065e160a013c0830136025c014805f0a560a6c09682c70312025404582cb031a00f42cc834b065a0ca419580610b06164c01a8079041a03bc01381f70cea19ec1f983eb07ce19e4164867704ea0e641cd8466807b020c04b802900be05cc020807b0136025c02f852b0b06009c0ff80f707ee019c14d81730c26022c128803d0956117c26980e5068a0bb402683bd015900f604b82c701360254165827b0b3a018403c8331006a00f433940418052025c02f829b02e60ccc03c804100f709d405181748083)))) (q (q (ReplayFast.packedGroup 6 0x6b425140c985be04b204dc31103e612b4077409986aa086c10c8265047a00ba04bc1e3006d00ae01580aa812b16bc09e8048808f13241378133008e01da044c31303be05b2041c1df08450206062809080e7104c23b818b034501c616a826d043a0b541368005043500ae0158008806305940184043840e010a036c38304a90156097804904e20152027c24b0945013608b86e28097079425a80830382068a022c353028101061308208800b001406b4033800a0222018c00501f500be0028044804f0674012c80901e9008e0f5868080430c4c105401f8626052200ec24b05dd00160a38004800f06b40e240058d36009c003815903b2075c002825b026209ac0f4866b0312060c0c6817b003a0134253401d80da06040174007800e007432b8027012a025c00f401d804e025404b801d003f16ec038401d800e009c00286650d06078400e80db004a192a00ec027000a19940f0801f003a013c032401f8042007a00ec0970132151404d80990aa600742934007804e19640078007004607840e1821f0209008e0138659000a19bc040802100620922010c09b012a025c010856b003a14ca010c09b012a025c01180210a51001e00280070cde0204020801f0d8203743464007800a07841a7813b08f2124400780970132070c0e2821f0096040c003869302a6067c3474007801e026c04a8099041e037433a80810ca2153400385328063078c360401f8136025404b85b90ac2007c2974027804e00c403980330d3d01ce01382270262096c351804d846a014a018c027012a025c018813100e500c632c80270d3607840fd840f0d6e0c540e88095012e096c03940278d3605ec0c18135057a0b04013827701b203840eb81e90262026c04a867f005e19ac0188695040606bc326403384da089a002c64d0066193404d809500620014089818902f6043c0c4818d019e039c06480e8800b001408982c7057a0b7c0db804d048213bc07683eb01a20be419c41b781360254018818902f6043a089c2c7059606da019c1af0d350016326809b012a00c416382bd048600cc22c8005048a1a52002c09b012a00c40c4817b02261ac404d8099047614e42ab8695000a02b2019c09b012a104c1298033034d094e11d86b084a308d408d424f81da0122064c24f01921a62127c0c3018e1a42126c81903e5092e25a81e480a7014c10941b983ba0712073c2c703120b2c0c681b9019e039a029c0030935013604a8099009a15542a580530ab901360268611009e171a026c051009a177a124c66f0c9e009432d424582121ac2115c4b103e5089e04a809700e508460d18003090901c615e8095012e0b040398071026609ca000c0010be50216000808481070004041407d800201f20bac00102e90556000815480af000402b414b8002052a0b6c00102d9083e0008806841b000426e41d58002075205dc0010175080600082008053000401440678002019a105c0010835019600080648413000420541ff8002202a031c00100c507f600082a483f70004204418f8002063a0fbc001086107ce000881283cf000416841e5800210da0e7c001080d000e0008002805f000401741c9800210ea036c00100d9071e0d781c4819303240638688804b000401241c5800210020e1c001080506fe149833680d7098c03540d78196035a0ddc33f067a0b741a540d784a6035a0dac1ad02d501e6112807882330464097410183e20402091c2db024505de16d817683430b94410419f8626131a0cbc0eb0c39064e0f781da8317181c0cc4079893611e403c4123869a048a094c4130251049e0d6811d082611dc093414980020522042c2d1010a106a09dc001027503de07b8413023906161ca830a82f306b42cf811c82ef0d341d1836e81df0c440774175802e106a045c319011505ce04587c682e32004224808a82df0054006871282cf098c2bd41638916083a0afc767062a1de20aec01700261ce2092c103024a0dca09ec0db01c204f2045c0c50115015e009808100ae063a036c013010201b40c740e582060392043c441046e021a02bc42900ad056e1a683a306e504b61d1838a813f027c096408588ee1264042819c82b309c40ec4157829a0efa0aac263031501b61fd806c80f301e40ce4153802e098c189880c8297005c0f581d5033d027604e841a829308d420d82d10826126417781c9042503de0d680f6826f020409b414583d210aa0a0c3eb078904f6062814b09d904ee007800281fb06b407e4139844a10f209bc23b00ad04be13881da825b004c20d40e5878e0392094c1dd0c06068a093c1a30c0e02d208cc271023104961ca82f2823f07c409580ed03b60eec19f411d818a113c22c808b8142022c276411b890a126c0584119809204cc1044117835a1b9a08ac25b03d211b205dc235017503f611280fc822306bc0d1410d8a7611d2085c0ed01a904060ed81d704b6077430c40fd83361a9407bc235034903d6000824c81df0f241db40e5814a0c9c1fc844c81a30b5416980d081c7138c0ce40d783b606fc153407980f20842068c3eb0719033604e843108a2030c221808b06d1032e145829103b102ce06280b2817702ec24d84168177005c00140b9818a1292059c109015a115c26740b1834e029e0f484468147030c22180ab0117036c29f4059835a0162044c26b059a) (ReplayFast.packedGroup 6 0x8c019803e808f1d5c189875c807f1d5c0118047002607ac03140238176008c01f835505c60b640fb807103aa1cf201fc0230eae0d5401f402381761d54079803101d61d8416a82d7004600f611d80950079008e05981e7091e008c0b2823b0efd03ce01880eb007e03cc16e82d90ec2079421a875700e204dc39e40f3807e02ca075c0310ea5018e031875480430054010875c819308440f481b903ad019e03380c880b71cdc1888734807f07ac00a8165007e0822018c0eb00b606840cb803101b10276006809c808f011c019803681d308ac1c040e7835e06040e340e584da001204dc1d501f1018e031875c8053026c0be802881c706bc0f284b5034a12e403540b381661d5a064c76f06221da2059c7530166015405dc76306221d72059c0b30ead029e0d78072803b079c24c8235014e0072059c75501d21d6a04cc2290131028e008820a80ef01dc3df4095835207dc18c8109097a058c08340798116050203bc3110f7101ae012819a80cf0c4c18a878080cb0c4c18a87ce80bf0c4c3d1405781ce0df2022c0030eb1010e0ef8772802f012401b40038006093c02a803700861e9c00b81cf00de1bba021c05f00aa00dc02b801706ae011402186f680af0d5c378804580de011423b805680bf017c02a80370f6a005c0e7806f0de5017e02a80370176017c007871280bf073c03786f0808b028c1f6400380aa000c01b804500be01540018037012a011402a87b7028a1f1202fc0950e5d011602a8003006e019409980490b5e038406d806700be1cc4035804501c61ca2035c3130e6607dc18c844080bf036c0f5805f00d6114c379406b828a01aa02fc35307d6017c022406b82ce1f32033c13306ae09bc1f383c3025a01da022c35307d6055c022406580aa000c01b80490b5e038406d84530de1017e16f805e80af08b425b81528007000c02b80550e56005c394835700861cc2030c23b0165000e02b8055002607f440083db0006121403081110f4e07ac090813880c3004c37881eb02720c4c37b405f87460324259838c808b0fac1a9804502260efa02bc05500ae1ed40ae81d3020a1f0a011c3130045015e02a805701761caa02bc013041a07540fe84850922015c02f81eb029a04c4131807902520734033819500ca0b8c03080c50fb5019608e87f280bf0154106811d0f6d015e02a8013031e0fec0ea8491090a07f4174805700ca07ac0a6813104c601ac03c8231045e04a40e6806703f2065413f87dd05be1aec1d3806101e6030c0d940578026075424d820d00ae045c26b87b90f761e9c1128427013a070c116831b01ca017a08bc1d50936047a02bc01303fa0d3c16d805705be0e8c1f5805f071a08b408b405780ae1ef208fc7bd0f7605643d3407984c6052a02ac03300aa01e401d817f0e7d01e601d803302da1d2402ac03b02761cf401d80550276047c3a28177024e1b7a02ac03b02761c2401d813b0e8a1c84093800d0e96000c03c874f084203e43a8403b809216bc01d80548303181c108417f82da1d6409dc16d0e161d54007813b0eb606b40bf80068163079c24c8413046602c209dc13b01f21d84210875f027601e20bfc607040505ee32181d882e30754128411f85ba047a0b6c03502da1ca40b6817100661ea20b8c01303a609420b6c12702ee1bd40bb817102f61b6c36a800f02d905ee0bb801302da1bca0bbc1af00e601ba0b8c6d903aa01e407c817108421be20b8c3e70e0504460618111035e00aa0b6c26b06ae0b340ed81dd03d2070c10a81c880af08ec02b4137821204da02bc10900ad05a6125811082cf08cc032416588d2079a0a2c015004104e60e4847d0411041e1bf81e4815704e40f34061900212d41f580ad0156041c0708061028a0cfa097c3150291048e0f2817101e903961ca835c81c7077c18980e5043e04bc07183c70206048a08bc107022d028e23d80a30909058e05e818481bf0c5411980de8047077c0114161818a049206ec1e101ba12fc238415b844a02120acc225103d021604280670386072c30c40378e8a1d1c01b83130e9900de07a88090e9a077c01b86dc824b0424219409183ee03d426d84510752087c0928090823708cc08d4153835e066a08bc4b5100206940b480ac81df0b6c1a882d8800b0d5410d800501dd028e2248319014502661aa809904ce086a078c1ed01e1032e0eb81d903da045a017c02f019602620a7c6fb06221bda029c00d00a504360868198822f099c08b410f804a0662072c10f01ca05da0a6c2330829051e009870482830c540fb413d847208fa09cc015039d04c60f58015042104be189848703be10b208dc1af027103e6119811a80df113c22c80a2808707ec001840f08f2067a01dc14d01f100d601d80b703e204ac076806f01aa010c01a40f183de00ba00cc01901e20c82096c14f037d04a6189816682430c4c3d6408b88a2022a082c31303ed037e130810480f7061c0bf80df00f5045e132802e818f06c406383dd00b9044e147833680d7005c03540c9869a0322087c2db02b500c60908030820b093410940fb88c6079a077c355043903a60d6816d0252079a01ec24b0079039e1f88161053a08fa06ec01103fd035e00681c8811f0b4c16b8372811b087c10b406b811e02340354041862a0102068c23702c6117203ec22500f9020e1898082819f)) (q (ReplayFast.packedGroup 6 0x1d9c07680070216013c0f4833b008600141a080db00c61dca004c03b035e009406184b507b620040d2800b00a202b2001c1af00ce009400180c3044608840d7804b005a013401f804f04620ffc0e78451063207740f481f50056070400480a103ae006c32e80188007005401a81af001e011401b801501da08d400b8002801f005401a8756800b00441aa800f000a008403480650dad008600780210ddd00460078005001a004438c823b004a0424037803b00d6011c25a83df01c21c5c41182dd095d003e3aa80050dc2008c38540058062004c012804d000a009c04587aa800b00b423b803100e2009402a82dd01de003c1aa80e5000a09940148073035200cc01780cb01e20d2403d81dd08b60cec0ce80e1043e012410c80bd00da050a019c03100ea003a014c00504b6009402a87b30f5e1eb401481dd00ea032a007c03b10020094007802708821ec2013c031004200d401280270dba018436c400f804a00c4038804d08a200cc24182dd01de01dc06080bf007612d401a805501c202a406a80d90072036c03f800f067207a41a081a70346091c01e80270356029409a815100ae1d340ea873080af00cc241803b0322017402c805b027e0a1402b86ad027a1f4202bc13f07920d6c35a80570fa500f63d987af007a1eb203bc0250092038406a80db014100f61e48058804f00ec25a84cd09fa09b40f481dd034e009c116808c80631d5c02680250062022c3db40318f4e009401882d705aa0d5401e87bc806301a437840218042009601887870e1a1e3c01286e880eb0b0c04c40018002028a037c001024500960008024807b000401e406b800203a2034c00101c5019e000806a80cb000406e406380020432013c001004d0186000809e80bf00040a4405d8002131202dc001064901660008322803b000400e405380020272027c00102d1013600081f68097000407d404980020da2023c001015d0116000817480830004055403f8002043a01dc00103c900ce00080f4805b00040f3402180020332006c0010415000e0248762800300c400180010f0d000e010802d000200ec0018035001a039a016c001006200ca000c021000600d4016806f014e015402d8001008100b60098021806200fc010802c80671e4c188878e8007053c01880030066015401d80350e821e2c0b88724807f00fc1898788807f00c43c740038062000c37583130dd9000e00186e08043000c023401786ee1222003c03f002e001c01082e30eca000c3ec87d70faa0c440b0403f802e0b8c3d88017000e00fc3aa80030f6500fe00b803f01be1e9a01fc3ab0042005c0038035002a03140318124804300fc00bc2dd00421f041718017000e008402280c505ae0b4c0d68091024e06b406281790116087c2428479098605ac179804d0fc20de4225404585c60084003877705ba1dc400a86e5018e11cc05a81dd016e01140af81e48043008417182dd009600543be80350eda02243bf404b800e000c01082e305ba012c07b87f9025e1f92025c00700420b8c16e825108a20c640b94021800e005c119804b035a033c21e847b043e11241d48021009b0204062810305e60e5404740218096033c2408819004208cc16e82e5002a00d40768067009200dc20b80b28097001c16e804b00061d6a025c2dd00421f2418887c4804308cc00382dd0402008400180b10f6e037c3e44021809e06bc0264013806a0052003c05905c60b9416b80210026001c3cb874302321e6405883110f29001e17280350e4a0b8c16e82e50096096c08a81d703ba001c3d0870f0466014a003c05d000e1c4202ec2330bfe033a025c2e305ba0b940ec81db03ba07a426887a10e1e08cc06b40138042012c02c82e305ba0b9401a805d0f421c9c0d680130191017604d87248043016417182e50f0e1e443c480df0f2600843a081550f1d008617282dd0f1a06b4099812b0e4a020c3c74017802e008402cc2e50f15008600b802100970b943c3402185c60b741728021009608cc02c815b00d21e6a025c0fd0f41008617182e50f4a0b743cf81ad019e013c23d880903320774010805f0f39008617182e50f4a05ec0eb4017802e1ebc00b8021007f0b743d54021802e1d5400b806105c61ec200bc2dd05c6008400b87eb0fd21dd40d68003018a1fb409387df062a03d40f283a900b9005e01082e305ba00fc0258065002a1e0c3c28233019e0154240876b103203b420b801680cb012c0d68003018a034c3fd404b8ef6000c3fb403f807e1fd406f87e3003a0c443f8403f835a012c01f804e80971e0c09380790fcd008601080fd05ba008417182e5009602cc09387b4809701140d68065082611dc0d68199036a012a032c1bd0982079c18a815f01721fba010c02105ba1f02010c2dd05c600843be800300c9008616e82e302361b9c00180770dfa021c1128233010a13ac03480210e7501963fc807d00ea1f92007c0d5067a03fc032400d801e1c7c0068706801f003c0a34087844a040203bc6ff01be1c02011c1e1035e008a038c26703250096012809680cb075c0dd82050679018e3d983110f59010638e83110e3500fe18887ca805b019403b402380220712003c00d000d0086068802d010d00660498018802b1c8c01887530042005402a8756802b008c3ac80150176007200ac757002a07ac02087628047) (q (ReplayFast.packedGroup 1 0x1e00380350de1001e003800900160074395400b801a002400e816e8013001439680530e29001e002805f00821cb2001c005035e000c0048013002a) (ReplayFast.packedGroup 0 0x500021ea400087ad003e00743d3400180061b8400380010dad)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13650 : (runProg 6 (evenMask 217) (s13650,get4 s13650 0) p13650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h25 h35 h50 h51 h57 h66 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s13650 := ⟨⟨⟨⟨⟨(R u1 Z13 1),(R u112 Z2058 112),Z3317,Z5496⟩,⟨(R u11 Z735 11),(R u48 Z2360 48),Z3647,(R (R Z6308 u25 25) u89 89)⟩,⟨(R u96 Z1247 96),Z2672,Z3883,(R Z6873 u68 68)⟩,⟨(R u96 Z1649 96),(R (R Z3025 u51 51) u57 57),Z5097,(R (R Z7560 u82 82) u118 118)⟩⟩,⟨⟨Z263,Z2138,Z3339,Z5704⟩,⟨(R (R Z906 u2 2) u50 50),(R u48 Z2410 48),Z3756,(R (R Z6504 u25 25) u89 89)⟩,⟨(R u96 Z1444 96),Z2750,Z4397,(R (R Z7071 u25 25) u89 89)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z3078,Z5152,Z7621⟩⟩,⟨⟨(R Z404 u68 68),(R (R Z2237 u75 75) u99 99),Z3443,Z5857⟩,⟨Z991,(R u112 Z2480 112),Z3799,(R Z6610 u118 118)⟩,⟨(R u32 Z1533 32),Z2840,Z4904,(R (R Z7412 u25 25) u89 89)⟩,⟨Z1875,(R Z3155 u117 117),Z5236,(R (R Z7712 u25 25) u89 89)⟩⟩,⟨⟨Z626,Z2312,Z3613,(R Z6076 u70 70)⟩,⟨Z1148,(R u113 Z2605 113),Z3860,(R (R (R (R Z6795 u25 25) u68 68) u82 82) u89 89)⟩,⟨(R u32 Z1581 32),Z2979,Z5058,(R (R (R Z7520 u25 25) u82 82) u89 89)⟩,⟨Z1931,(R Z3232 u55 55),Z5272,Z7801⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u112 Z2073 112),Z3321,Z5541⟩,⟨(R Z775 u75 75),(R u48 Z2364 48),Z3663,(R Z6350 u82 82)⟩,⟨(R u11 Z1380 11),Z2676,Z3981,(R (R (R Z6935 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1653 96),Z3044,Z5122,(R (R Z7580 u25 25) u89 89)⟩⟩,⟨⟨Z309,(R u74 Z2166 74),Z3384,Z5712⟩,⟨Z941,(R u112 Z2432 112),Z3761,(R (R Z6512 u25 25) u89 89)⟩,⟨(R u96 Z1457 96),(R u119 Z2818 119),Z4751,(R (R (R Z7118 u25 25) u89 89) u98 98)⟩,⟨Z1818,Z3104,Z5183,(R (R (R Z7690 u25 25) u89 89) u98 98)⟩⟩,⟨⟨(R u74 Z504 74),(R u48 Z2249 48),Z3488,Z5951⟩,⟨Z1005,(R u112 Z2484 112),Z3823,Z6668⟩,⟨(R u96 Z1556 96),(R u119 Z2872 119),Z4926,(R (R Z7437 u25 25) u89 89)⟩,⟨Z1886,Z3163,Z5253,(R (R Z7722 u25 25) u89 89)⟩⟩,⟨⟨Z634,Z2334,Z3617,Z6120⟩,⟨(R u85 Z1186 85),Z2628,Z3864,(R (R (R Z6807 u25 25) u68 68) u89 89)⟩,⟨(R u96 Z1601 96),Z2989,Z5063,(R (R Z7541 u82 82) u118 118)⟩,⟨Z1977,(R Z3236 u55 55),Z5303,Z7820⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3325,Z5666⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2385 112),Z3670,(R Z6378 u82 82)⟩,⟨(R Z1408 u89 89),(R u49 Z2686 49),Z4089,(R Z6969 u70 70)⟩,⟨(R u96 Z1657 96),Z3050,Z5138,(R (R Z7586 u25 25) u89 89)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u35 Z2200 35),Z3397,Z5743⟩,⟨Z967,(R u48 Z2457 48),Z3765,(R (R Z6526 u25 25) u89 89)⟩,⟨(R u85 Z1500 85),(R u119 Z2830 119),Z4773,(R (R (R Z7123 u25 25) u89 89) u118 118)⟩,⟨(R u35 Z1828 35),Z3109,Z5197,(R (R (R Z7695 u25 25) u89 89) u98 98)⟩⟩,⟨⟨(R u11 Z522 11),(R u48 Z2261 48),Z3496,(R (R Z6010 u68 68) u118 118)⟩,⟨(R (R Z1041 u68 68) u82 82),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3830,(R Z6684 u118 118)⟩,⟨Z1572,(R u113 Z2927 113),Z4942,(R (R Z7442 u25 25) u89 89)⟩,⟨(R Z1896 u33 33),Z3175,Z5261,(R (R Z7730 u25 25) u89 89)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2341,Z3632,Z6142⟩,⟨(R u32 Z1215 32),Z2648,Z3874,(R (R (R Z6831 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1628 32),Z2994,Z5067,(R Z7546 u82 82)⟩,⟨(R u119 Z2019 119),(R u48 (R u32 Z3274 32) 48),Z5353,(R Z7834 u118 118)⟩⟩⟩,⟨⟨⟨Z250,(R (R Z2133 u73 73) u97 97),Z3331,Z5679⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2404 48),Z3704,Z6426⟩,⟨(R u32 Z1426 32),Z2738,Z4217,(R (R (R Z6990 u25 25) u70 70) u89 89)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3055,Z5144,(R Z7596 u98 98)⟩⟩,⟨⟨Z354,(R u35 Z2206 35),Z3430,Z5753⟩,⟨(R (R Z985 u67 67) u81 81),(R u48 Z2471 48),Z3773,(R (R Z6532 u25 25) u89 89)⟩,⟨(R u32 Z1522 32),(R u119 (R Z2835 u117 117) 119),Z4843,Z7145⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z3131 u57 57),Z5213,(R (R (R Z7707 u25 25) u89 89) u118 118)⟩⟩,⟨⟨(R Z591 u10 10),(R u112 Z2281 112),Z3505,(R (R (R Z6058 u25 25) u70 70) u89 89)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3852,(R (R (R Z6737 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1576 32),Z2946,Z5001,(R (R (R Z7515 u25 25) u82 82) u89 89)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z3184,Z5265,(R Z7753 u98 98)⟩⟩,⟨⟨Z679,(R u48 Z2349 48),Z3641,Z6162⟩,⟨(R u96 Z1229 96),Z2665,Z3879,(R (R (R Z6836 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1642 32),Z3009,Z5071,(R Z7551 u82 82)⟩,⟨(R u48 Z2041 48),(R u112 (R u96 Z3300 96) 112),Z5453,Z7842⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R u112 Z2064 112),Z3318,Z5508⟩,⟨(R u11 Z736 11),(R u48 Z2361 48),Z3649,Z6318⟩,⟨Z1307,Z2673,Z3884,(R Z6881 u68 68)⟩,⟨(R u96 Z1650 96),Z3031,Z5104,(R Z7564 u82 82)⟩⟩,⟨⟨Z267,Z2141,Z3352,Z5705⟩,⟨(R (R Z907 u2 2) u50 50),(R u48 Z2411 48),Z3758,(R (R Z6506 u25 25) u89 89)⟩,⟨(R u96 Z1446 96),(R Z2756 u50 50),Z4677,(R (R (R Z7084 u25 25) u82 82) u89 89)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z3080,Z5167,(R Z7624 u118 118)⟩⟩,⟨⟨(R (R Z405 u68 68) u70 70),(R (R Z2240 u75 75) u99 99),Z3446,Z5860⟩,⟨Z992,(R u112 Z2481 112),Z3800,Z6626⟩,⟨(R u32 Z1534 32),(R Z2864 u55 55),Z4910,(R Z7413 u98 98)⟩,⟨Z1879,(R Z3156 u117 117),Z5242,(R (R (R Z7713 u25 25) u89 89) u118 118)⟩⟩,⟨⟨Z627,Z2313,Z3614,(R (R Z6084 u70 70) u118 118)⟩,⟨(R (R Z1172 u21 21) u55 55),(R u119 (R u113 Z2612 113) 119),Z3861,(R (R (R Z6796 u68 68) u82 82) u98 98)⟩,⟨(R u32 Z1582 32),Z2984,Z5059,(R (R (R Z7521 u25 25) u82 82) u89 89)⟩,⟨Z1943,(R Z3233 u55 55),Z5287,Z7805⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u112 Z2076 112),Z3322,Z5597⟩,⟨Z777,(R u112 Z2375 112),Z3665,(R (R (R Z6358 u25 25) u82 82) u89 89)⟩,⟨Z1395,Z2678,Z3993,(R (R (R (R Z6948 u25 25) u70 70) u82 82) u89 89)⟩,⟨(R u96 Z1654 96),Z3046,Z5127,(R (R Z7581 u25 25) u89 89)⟩⟩,⟨⟨Z310,(R Z2183 u98 98),Z3385,Z5727⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2433 112),Z3762,(R (R (R Z6516 u25 25) u89 89) u118 118)⟩,⟨Z1466,(R u119 Z2821 119),Z4757,(R (R Z7120 u25 25) u89 89)⟩,⟨(R u35 Z1819 35),Z3105,Z5184,(R (R (R Z7691 u25 25) u89 89) u98 98)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R u48 Z2255 48),Z3489,(R Z5970 u68 68)⟩,⟨(R (R Z1036 u68 68) u82 82),(R u112 Z2485 112),Z3827,Z6670⟩,⟨(R u96 Z1559 96),(R Z2892 u118 118),Z4927,(R (R Z7438 u25 25) u89 89)⟩,⟨Z1891,Z3164,Z5258,(R (R (R Z7724 u25 25) u89 89) u118 118)⟩⟩,⟨⟨(R Z640 u9 9),Z2338,Z3618,(R (R Z6126 u25 25) u89 89)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z2645,Z3866,(R Z6810 u68 68)⟩,⟨(R u96 Z1602 96),Z2990,Z5064,(R Z7543 u82 82)⟩,⟨(R u35 Z1990 35),(R u119 Z3248 119),Z5304,Z7830⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3326,Z5668⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2390 112),Z3697,(R (R Z6382 u82 82) u118 118)⟩,⟨(R Z1411 u75 75),(R u49 Z2687 49),Z4121,(R (R (R Z6984 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1658 96),Z3051,Z5140,(R (R Z7587 u25 25) u89 89)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u35 Z2203 35),Z3399,Z5744⟩,⟨Z969,(R u48 Z2458 48),Z3767,(R (R Z6528 u25 25) u89 89)⟩,⟨(R u85 Z1512 85),(R u119 Z2831 119),Z4775,(R (R Z7126 u25 25) u89 89)⟩,⟨Z1844,Z3115,Z5198,(R (R (R Z7696 u25 25) u89 89) u98 98)⟩⟩,⟨⟨(R u11 Z531 11),(R u112 Z2269 112),Z3498,(R Z6024 u68 68)⟩,⟨(R u85 Z1070 85),(R u113 Z2506 113),Z3831,(R Z6686 u118 118)⟩,⟨(R u32 Z1573 32),(R u113 Z2930 113),Z4957,(R (R (R Z7490 u25 25) u82 82) u89 89)⟩,⟨(R Z1897 u33 33),Z3176,Z5262,(R (R Z7732 u25 25) u89 89)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2342,Z3633,Z6146⟩,⟨(R u32 Z1216 32),(R (R Z2652 u50 50) u51 51),Z3875,(R (R (R Z6832 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1629 32),Z2996,Z5068,(R (R Z7547 u82 82) u118 118)⟩,⟨(R Z2025 u99 99),(R u48 (R u32 Z3280 32) 48),Z5359,(R Z7835 u118 118)⟩⟩⟩,⟨⟨⟨Z251,(R (R Z2134 u73 73) u97 97),Z3333,Z5692⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2405 48),Z3706,(R (R (R Z6494 u25 25) u89 89) u98 98)⟩,⟨(R u32 Z1430 32),Z2742,Z4221,(R (R (R Z6996 u70 70) u98 98) u118 118)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3056,Z5145,Z7606⟩⟩,⟨⟨Z377,(R u35 (R u11 Z2209 11) 35),Z3434,Z5816⟩,⟨(R (R Z988 u67 67) u81 81),(R u112 Z2475 112),Z3774,(R (R Z6551 u98 98) u118 118)⟩,⟨(R u32 Z1523 32),(R u119 (R Z2836 u117 117) 119),Z4848,Z7146⟩,⟨(R (R Z1870 u68 68) u98 98),Z3147,Z5217,(R (R Z7709 u25 25) u89 89)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z2295,Z3506,(R Z6070 u70 70)⟩,⟨Z1095,(R u113 Z2550 113),Z3854,(R Z6741 u68 68)⟩,⟨(R u32 Z1578 32),Z2959,Z5007,(R (R (R Z7516 u25 25) u82 82) u89 89)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z3208 u118 118),Z5266,(R (R Z7754 u98 98) u118 118)⟩⟩,⟨⟨Z680,(R u48 Z2351 48),Z3642,Z6166⟩,⟨(R u96 Z1238 96),Z2666,Z3880,(R (R (R Z6838 u25 25) u68 68) u89 89)⟩,⟨(R u96 Z1646 96),Z3018,Z5072,(R Z7554 u82 82)⟩,⟨(R u48 Z2047 48),(R u112 (R u96 Z3306 96) 112),Z5459,Z7852⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R u112 Z2070 112),Z3319,Z5537⟩,⟨(R u11 Z737 11),(R u48 Z2362 48),Z3651,Z6322⟩,⟨(R (R Z1355 u82 82) u89 89),Z2674,Z3885,(R Z6888 u70 70)⟩,⟨(R u96 Z1651 96),Z3032,Z5110,(R Z7565 u82 82)⟩⟩,⟨⟨(R Z270 u2 2),Z2144,Z3357,Z5706⟩,⟨(R (R Z908 u2 2) u50 50),(R u112 Z2429 112),Z3759,(R (R Z6508 u25 25) u89 89)⟩,⟨(R u96 Z1450 96),(R Z2757 u50 50),Z4689,(R (R Z7096 u25 25) u89 89)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z3101,Z5173,Z7630⟩⟩,⟨⟨(R u74 Z501 74),(R u48 Z2243 48),Z3452,Z5871⟩,⟨Z993,(R u112 Z2482 112),Z3810,Z6648⟩,⟨(R u32 Z1535 32),(R Z2865 u55 55),Z4912,(R (R (R Z7434 u25 25) u89 89) u98 98)⟩,⟨Z1880,(R Z3157 u117 117),Z5247,(R (R (R Z7718 u25 25) u89 89) u118 118)⟩⟩,⟨⟨Z628,Z2326,Z3615,Z6110⟩,⟨(R Z1173 u55 55),(R u119 (R u113 Z2614 113) 119),Z3862,(R (R Z6799 u68 68) u82 82)⟩,⟨(R u96 Z1599 96),Z2985,Z5060,(R (R Z7524 u82 82) u98 98)⟩,⟨(R (R Z1971 u98 98) u118 118),Z3234,Z5293,Z7806⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2083,Z3323,Z5603⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2376 112),Z3666,(R Z6370 u82 82)⟩,⟨Z1404,Z2679,Z4025,(R (R (R Z6960 u25 25) u70 70) u89 89)⟩,⟨(R u96 Z1655 96),Z3047,Z5133,(R (R Z7582 u25 25) u89 89)⟩⟩,⟨⟨Z320,Z2189,Z3394,Z5733⟩,⟨(R (R Z960 u3 3) u51 51),(R u112 Z2436 112),Z3763,(R (R Z6521 u25 25) u89 89)⟩,⟨Z1476,(R u119 Z2822 119),Z4763,(R (R Z7121 u25 25) u89 89)⟩,⟨(R u35 Z1821 35),Z3107,Z5185,(R (R (R (R Z7692 u25 25) u89 89) u98 98) u118 118)⟩⟩,⟨⟨(R u11 Z518 11),(R u48 Z2259 48),Z3491,(R (R (R Z5986 u25 25) u68 68) u89 89)⟩,⟨(R Z1037 u82 82),(R u112 Z2487 112),Z3828,(R Z6678 u118 118)⟩,⟨(R u96 Z1560 96),(R u113 Z2921 113),Z4928,(R (R (R Z7439 u25 25) u89 89) u118 118)⟩,⟨(R Z1893 u33 33),Z3165,Z5259,(R (R (R Z7725 u25 25) u89 89) u118 118)⟩⟩,⟨⟨(R Z644 u9 9),Z2339,Z3619,(R (R Z6128 u25 25) u89 89)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z2646,Z3868,(R (R Z6813 u68 68) u118 118)⟩,⟨(R u96 Z1605 96),Z2991,Z5065,(R Z7544 u82 82)⟩,⟨(R u119 Z2006 119),Z3260,Z5305,Z7831⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z2130 u97 97),Z3327,Z5669⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2402 48),Z3699,(R (R Z6406 u25 25) u89 89)⟩,⟨(R u32 Z1419 32),(R u49 Z2698 49),Z4209,(R (R (R Z6985 u25 25) u70 70) u89 89)⟩,⟨Z1723,Z3052,Z5141,(R (R Z7592 u98 98) u118 118)⟩⟩,⟨⟨(R Z350 u69 69),(R u35 (R u11 Z2204 11) 35),Z3424,Z5745⟩,⟨Z971,(R u48 Z2461 48),Z3769,(R (R Z6529 u25 25) u89 89)⟩,⟨(R Z1515 u89 89),(R u119 Z2833 119),Z4779,(R (R Z7132 u98 98) u118 118)⟩,⟨(R (R Z1865 u98 98) u99 99),Z3121,Z5203,(R (R Z7705 u25 25) u89 89)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R u112 Z2274 112),Z3500,(R Z6026 u68 68)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u113 Z2508 113),Z3832,(R (R Z6713 u68 68) u70 70)⟩,⟨(R u32 Z1574 32),(R u113 Z2933 113),Z4992,(R (R (R (R Z7512 u25 25) u82 82) u89 89) u98 98)⟩,⟨Z1899,Z3181,Z5263,(R (R Z7749 u98 98) u118 118)⟩⟩,⟨⟨(R Z668 u69 69),Z2343,Z3635,(R Z6150 u118 118)⟩,⟨(R u32 Z1218 32),Z2660,Z3877,(R (R (R Z6833 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1631 32),Z2999,Z5069,(R Z7549 u82 82)⟩,⟨(R u48 Z2032 48),(R u48 (R u32 Z3283 32) 48),Z5360,Z7840⟩⟩⟩,⟨⟨⟨Z261,(R (R Z2135 u73 73) u97 97),Z3335,Z5699⟩,⟨(R u49 (R u1 Z840 1) 49),(R u48 Z2407 48),Z3708,(R (R (R Z6496 u25 25) u89 89) u98 98)⟩,⟨(R u32 Z1432 32),Z2748,Z4229,(R (R Z7000 u70 70) u98 98)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3075,Z5146,Z7609⟩⟩,⟨⟨Z378,Z2218,Z3437,Z5832⟩,⟨Z989,(R u112 Z2476 112),Z3793,(R (R Z6552 u98 98) u118 118)⟩,⟨(R u32 Z1531 32),(R u119 (R Z2837 u117 117) 119),Z4854,(R (R (R Z7400 u25 25) u82 82) u89 89)⟩,⟨Z1871,(R Z3152 u117 117),Z5224,(R (R Z7710 u25 25) u89 89)⟩⟩,⟨⟨Z621,Z2305,Z3536,(R Z6071 u70 70)⟩,⟨Z1114,(R u119 (R u113 Z2602 113) 119),Z3855,(R (R (R Z6782 u25 25) u68 68) u89 89)⟩,⟨(R u32 Z1579 32),(R (R Z2967 u50 50) u57 57),Z5015,(R (R (R (R Z7517 u25 25) u82 82) u89 89) u118 118)⟩,⟨Z1924,(R Z3210 u118 118),Z5267,(R (R Z7761 u98 98) u118 118)⟩⟩,⟨⟨(R Z697 u10 10),(R u48 Z2352 48),Z3644,Z6300⟩,⟨(R u96 Z1241 96),Z2670,Z3881,(R Z6857 u68 68)⟩,⟨(R u96 Z1647 96),(R (R Z3021 u51 51) u57 57),Z5077,(R Z7555 u82 82)⟩,⟨(R u48 Z2048 48),(R u112 (R u96 Z3309 96) 112),Z5485,(R u48 Z2048 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R u112 Z2071 112),Z3320,Z5540⟩,⟨(R Z773 u75 75),(R u48 Z2363 48),Z3656,Z6324⟩,⟨Z1360,Z2675,Z3886,(R Z6933 u70 70)⟩,⟨(R u96 Z1652 96),Z3035,Z5116,(R (R (R Z7578 u25 25) u89 89) u98 98)⟩⟩,⟨⟨Z308,(R Z2162 u10 10),Z3375,Z5707⟩,⟨Z936,(R u112 Z2431 112),Z3760,(R (R Z6510 u25 25) u89 89)⟩,⟨(R u96 Z1452 96),(R Z2759 u50 50),Z4742,Z7105⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z3103,Z5178,(R (R (R Z7689 u25 25) u89 89) u98 98)⟩⟩,⟨⟨(R u74 (R u66 Z503 66) 74),(R u48 Z2247 48),Z3456,Z5883⟩,⟨Z999,(R u112 Z2483 112),Z3813,(R Z6656 u118 118)⟩,⟨(R u96 Z1547 96),Z2866,Z4916,(R (R Z7436 u25 25) u89 89)⟩,⟨Z1881,Z3158,Z5248,(R (R Z7721 u25 25) u89 89)⟩⟩,⟨⟨Z633,Z2332,Z3616,Z6118⟩,⟨(R u85 Z1175 85),(R u113 Z2616 113),Z3863,(R (R Z6800 u68 68) u82 82)⟩,⟨(R u96 Z1600 96),Z2988,Z5062,(R Z7539 u82 82)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R Z3235 u55 55),Z5298,Z7815⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3324,Z5658⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2377 112),Z3668,(R Z6374 u82 82)⟩,⟨(R (R Z1407 u75 75) u89 89),Z2680,Z4065,(R Z6965 u70 70)⟩,⟨(R u96 Z1656 96),Z3048,Z5137,(R (R (R Z7583 u25 25) u89 89) u118 118)⟩⟩,⟨⟨(R Z326 u3 3),(R u35 Z2191 35),Z3395,Z5738⟩,⟨(R (R Z962 u3 3) u51 51),(R u112 Z2437 112),Z3764,(R (R Z6524 u25 25) u89 89)⟩,⟨Z1482,(R u119 Z2823 119),Z4769,(R (R Z7122 u25 25) u89 89)⟩,⟨(R u35 Z1822 35),Z3108,Z5186,(R (R (R Z7694 u25 25) u89 89) u98 98)⟩⟩,⟨⟨(R u11 Z519 11),(R u48 Z2260 48),Z3495,(R Z5998 u68 68)⟩,⟨(R Z1040 u68 68),(R u49 Z2501 49),Z3829,(R Z6680 u118 118)⟩,⟨(R u96 Z1561 96),(R u113 Z2924 113),Z4932,(R (R Z7441 u25 25) u89 89)⟩,⟨(R Z1894 u33 33),Z3166,Z5260,(R (R (R Z7726 u25 25) u89 89) u118 118)⟩⟩,⟨⟨Z660,Z2340,Z3620,Z6138⟩,⟨(R u32 Z1209 32),Z2647,Z3870,(R (R (R (R Z6829 u25 25) u68 68) u89 89) u98 98)⟩,⟨(R u32 Z1627 32),Z2993,Z5066,(R Z7545 u82 82)⟩,⟨(R u119 Z2017 119),Z3264,Z5306,Z7832⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z2131 u73 73) u97 97),Z3328,Z5671⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2403 48),Z3703,(R (R Z6408 u25 25) u89 89)⟩,⟨(R u32 Z1425 32),Z2736,Z4213,(R (R (R Z6986 u25 25) u70 70) u89 89)⟩,⟨(R (R Z1734 u2 2) u33 33),Z3054,Z5143,(R Z7595 u98 98)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u11 Z2205 11),Z3427,Z5746⟩,⟨(R (R Z983 u67 67) u81 81),(R u48 Z2466 48),Z3771,(R (R Z6530 u25 25) u89 89)⟩,⟨(R u32 Z1520 32),(R u119 (R Z2834 u117 117) 119),Z4839,(R Z7136 u98 98)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R Z3130 u57 57),Z5211,(R (R Z7706 u25 25) u89 89)⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),(R u112 Z2280 112),Z3503,(R Z6042 u70 70)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u113 Z2512 113),Z3848,(R (R (R (R Z6720 u25 25) u68 68) u70 70) u89 89)⟩,⟨(R u32 Z1575 32),(R u113 Z2936 113),Z4996,(R (R (R Z7514 u25 25) u82 82) u89 89)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z3182,Z5264,(R Z7752 u98 98)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2345,Z3639,Z6158⟩,⟨(R u32 Z1221 32),Z2664,Z3878,(R (R (R (R Z6834 u25 25) u68 68) u89 89) u118 118)⟩,⟨(R u32 Z1636 32),Z3005,Z5070,(R Z7550 u82 82)⟩,⟨(R u48 Z2039 48),(R u48 (R u32 Z3284 32) 48),Z5368,Z7841⟩⟩⟩,⟨⟨⟨Z262,Z2136,Z3337,Z5702⟩,⟨(R u49 (R u1 Z846 1) 49),(R u48 Z2409 48),Z3715,(R (R Z6502 u25 25) u89 89)⟩,⟨(R u96 Z1440 96),Z2749,Z4233,Z7069⟩,⟨(R u35 Z1770 35),Z3077,Z5147,Z7620⟩⟩,⟨⟨Z379,(R Z2236 u99 99),Z3439,Z5839⟩,⟨Z990,(R u112 Z2479 112),Z3794,(R Z6566 u98 98)⟩,⟨(R u32 Z1532 32),(R u119 (R Z2839 u117 117) 119),Z4903,(R Z7404 u82 82)⟩,⟨Z1874,(R Z3153 u117 117),Z5230,(R (R Z7711 u25 25) u89 89)⟩⟩,⟨⟨Z622,Z2311,Z3542,(R Z6074 u70 70)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R u113 Z2603 113),Z3858,(R Z6787 u68 68)⟩,⟨(R u32 Z1580 32),Z2978,Z5057,(R (R (R Z7519 u25 25) u82 82) u89 89)⟩,⟨Z1930,Z3211,Z5271,Z7800⟩⟩,⟨⟨(R u74 Z703 74),(R u48 Z2359 48),Z3645,(R (R Z6306 u25 25) u89 89)⟩,⟨(R u96 Z1242 96),Z2671,Z3882,(R Z6872 u68 68)⟩,⟨(R u96 Z1648 96),(R (R Z3023 u51 51) u57 57),Z5083,(R (R Z7559 u82 82) u118 118)⟩,⟨(R u48 Z2050 48),(R u112 (R u96 Z3310 96) 112),Z5488,(R u48 Z2050 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13650 ok13650)
