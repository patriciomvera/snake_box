import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28888 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 783715955963707422) (lf 1204363) (lf 1204363)) (node (lf 3288703017) (lf 9150539918246993887276) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 78073513017358) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 135247849406500) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96217938927759) (lf 1080959579020197934) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 10805526570) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 129749620129812) (lf 135804653068439) (lf 135804653068439)) (node (lf 3424537) (lf 9002956955159259398182) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 1135024764781297750) (lf 119307280507017) (lf 119307280507017)) (node (lf 855787295642878112) (lf 74769609555976) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967070927) (lf 82466727821334) (lf 14967070927) (lf 14967070927)) (node (lf 3195219) (lf 9076689904751377694788) (lf 3195219) (lf 3195219))) (node (node (lf 29140078370853) (lf 7895918118056491204636) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 76968632680460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792233005) (lf 84665214205978) (lf 68726792233005) (lf 68726792233005)) (lf 878296495001272336))) (node (node (node (lf 1122313) (lf 774711505823563816) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 88520081440780) (lf 3691421747) (lf 3691421747)) (node (lf 133605092909203) (lf 882783596853886990) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641238713) (lf 1098986069003108388) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114908697059469) (lf 1080962877555081268) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254742555) (lf 5239505895649074839560) (lf 8254742555) (lf 8254742555)) (node (lf 8120901657) (lf 107756703268884) (lf 8120901657) (lf 8120901657)) (node (lf 3408169) (lf 891820483057057834) (lf 3408169) (lf 3408169))) (node (node (lf 120407194820755) (lf 6420169578360718196752) (lf 120407194820755) (lf 120407194820755)) (node (lf 1468220762757857351) (lf 7748380183268449107976) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729121) (lf 9002758787979561713686) (lf 729121) (lf 729121)) (lf 3490145)) (node (node (lf 57727112241189) (lf 8855419025868775440412) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 747674506507878412) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174932143) (lf 909811792090578970) (lf 16174932143) (lf 16174932143)) (lf 734173610880778264))) (node (node (node (lf 10403029131) (lf 981877088682983464) (lf 10403029131) (lf 10403029131)) (node (lf 134153036562613) (lf 107762944606228) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704738771155) (lf 8707773007988211138574) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664527037) (lf 115456908869668) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29139004497941) (lf 918844286085726280) (lf 29139004497941) (lf 29139004497941)) (node (lf 516151) (lf 7453124191697502322696) (lf 516151) (lf 516151)) (node (lf 67626072694859) (lf 891820483057057812) (lf 67626072694859) (lf 67626072694859)) (node (lf 3309875) (lf 1108013059601661994) (lf 3309875) (lf 3309875))) (node (node (lf 103364831715482) (lf 5829873772398985314328) (lf 103364831715482) (lf 103364831715482)) (node (lf 99135754527527676485861384) (lf 945830694041829384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 945838390623223830) (lf 1597603) (lf 1597603)) (lf 3457393)) (node (node (lf 3154485291) (lf 8043555122140730982430) (lf 3154485291) (lf 3154485291)) (node (lf 12322848423588720623630) (lf 76969169731596) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132506789224625) (lf 882790197547794458) (lf 132506789224625) (lf 132506789224625)) (lf 927831143637172248))) (node (node (node (lf 112711552966797) (lf 963864889196724268) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 91268122460196) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 84665214124052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 891803990382493734) (lf 3514795) (lf 3514795))) (node (node (lf 100615985504407) (lf 1135019267223158860) (lf 100615985504407) (lf 100615985504407)) (node (lf 499745) (lf 1107960283042840584) (lf 499745) (lf 499745)) (node (lf 8389369947) (lf 1062964968028782612) (lf 8389369947) (lf 8389369947)) (node (lf 3342663) (lf 1107994367903711282) (lf 3342663) (lf 3342663))) (node (node (lf 122606218043535) (lf 7600770210677578252312) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107668906121) (lf 8560235080896750436360) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033337000) (lf 9076689879462610255894) (lf 131957033337000) (lf 131957033337000)) (lf 3277179)) (node (node (lf 1433647) (lf 8043600158137004769310) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 891789700221157388) (lf 14966972559) (lf 14966972559)) (node (lf 139104664330421) (lf 891803990382395428) (lf 139104664330421) (lf 139104664330421)) (lf 810737553593761820)))) (node (node (node (node (lf 1597587) (lf 819744752982736926) (lf 1597587) (lf 1597587)) (node (lf 7583703081) (lf 7896026217641687826484) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 675618012786769934) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 111055640870948) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 113810124955787) (lf 878301994975412276) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622837) (lf 111055640870945) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 91262283989012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391773) (lf 1044926381203193894) (lf 3391773) (lf 3391773))) (node (node (lf 7969822190145161576584) (lf 1117024659922944112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1728707) (lf 909801896485879816) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 945838390623109142) (lf 1827031) (lf 1827031)) (node (lf 3342675) (lf 9076743947946906239044) (lf 3342675) (lf 3342675))) (node (node (lf 1368103) (lf 9297870667660967264284) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 909804095509004300) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 945840589646364698) (lf 139104396091597) (lf 139104396091597)) (lf 819744752043212816))) (node (node (node (lf 40134926016521) (lf 878300894658461736) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 891789696731193356) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 78073513148430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1121531563521933496) (lf 1044943972181000228) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 97316510998665) (lf 900827140072210486) (lf 97316510998665) (lf 97316510998665)) (node (lf 1024061) (lf 6124949611188743929864) (lf 1024061) (lf 1024061)) (node (lf 14564384921) (lf 129749620178964) (lf 14564384921) (lf 14564384921)) (node (lf 3244331) (lf 1098986069003108394) (lf 3244331) (lf 3244331))) (node (node (lf 981871590655615122) (lf 7895909104260166680592) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 118211393167559) (lf 9076545756577952743432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 882787994900447254) (lf 1827025) (lf 1827025)) (lf 3195235)) (node (node (lf 89464347826477860678582280) (lf 7379454321087469649950) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306155323589) (lf 891789696731217932) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957100495022) (lf 1107970178647670810) (lf 131957100495022) (lf 131957100495022)) (lf 774708756306296856))) (node (node (node (lf 13624369291) (lf 783720904101576748) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 135248588226580) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761551708356) (lf 747680004065902612) (lf 118761551708356) (lf 118761551708356)) (node (lf 16980476092) (lf 129750560243748) (lf 16980476092) (lf 16980476092))) (node (node (lf 46732801155093) (lf 954873085252239432) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309023) (lf 675614712372822024) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357961242) (lf 1062957271447273492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359031) (lf 891820483057057842) (lf 3359031) (lf 3359031))) (node (node (lf 17044242358287) (lf 7379400274593406222360) (lf 17044242358287) (lf 17044242358287)) (node (lf 110514274869385) (lf 1107960283043086344) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 82471559774230) (lf 66528037642281) (lf 66528037642281)) (lf 3309941)) (node (node (lf 59926403964965) (lf 7379481342685233922078) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448519) (lf 945832893065019404) (lf 14027448519) (lf 14027448519)) (node (lf 16577880275) (lf 891797396802551834) (lf 16577880275) (lf 16577880275)) (lf 963877532842246168))) (node (node (node (lf 918828892453707914) (lf 1080958479508570156) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1107989974220062870) (lf 107762944606244) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 909811792090447892) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375377) (lf 7305793449980110340134) (lf 3375377) (lf 3375377))) (node (node (lf 118209782210711) (lf 1080977171206242382) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056817) (lf 675614713715015688) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 1099008059235991572) (lf 6241820701) (lf 6241820701)) (node (lf 3539273) (lf 1107996566926999602) (lf 3539273) (lf 3539273))) (node (node (lf 8191210140627843104910) (lf 8855211858086892765208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262138234951729288) (lf 1044909888528777224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 9076707893861119770646) (lf 7315742795) (lf 7315742795)) (lf 3473789)) (node (node (lf 11142112670088899674126) (lf 8043708244528061857822) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 5436465225) (lf 1062926486061547532) (lf 5436465225) (lf 5436465225)) (node (lf 1135041812513849524) (lf 1062940778772611108) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 927831143905607708)))) (node (node (node (node (lf 303113) (lf 927831144039825438) (lf 303113) (lf 303113)) (node (lf 11879702673) (lf 88520216551438) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 9002686725987477143566) (lf 1728595) (lf 1728595)) (node (lf 113643749955257345633878072) (lf 134148203626532) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 927837190414786698) (lf 918841538447507508) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8254890035) (lf 1098986069003108385) (lf 8254890035) (lf 8254890035)) (node (lf 5973401685) (lf 909818389160312852) (lf 5973401685) (lf 5973401685)) (node (lf 3490079) (lf 108856349179946) (lf 3490079) (lf 3490079))) (node (node (lf 50029859676187) (lf 5829855753602429288464) (lf 50029859676187) (lf 50029859676187)) (node (lf 5704884293) (lf 1098953083654012936) (lf 5704884293) (lf 5704884293)) (node (lf 1826975) (lf 82471559659542) (lf 1826975) (lf 1826975)) (node (lf 3359067) (lf 8707773038774536716358) (lf 3359067) (lf 3359067))) (node (node (lf 161631833489447) (lf 8043564128240474112028) (lf 161631833489447) (lf 161631833489447)) (node (lf 42336231399437) (lf 76974001389580) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416012) (lf 747682203894595610) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 954852740864573456))) (node (node (node (lf 110512261177481) (lf 900827139132686376) (lf 110512261177481) (lf 110512261177481)) (node (lf 93089501971846011145191444) (lf 909805195020738574) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972369477) (lf 78073513197582) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615707) (lf 108859839004708) (lf 8389615707) (lf 8389615707))) (node (node (lf 7674638256168252850316) (lf 954863187500105782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 8707493781512778776584) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 108856349179924) (lf 16711885001) (lf 16711885001)) (node (lf 3506477) (lf 945864778902454314) (lf 3506477) (lf 3506477))) (node (node (lf 1286173) (lf 6420178585559972954128) (lf 1286173) (lf 1286173)) (node (lf 117661570228418) (lf 891787497708011528) (lf 117661570228418) (lf 117661570228418)) (node (lf 1712289) (lf 1044917583901704214) (lf 1712289) (lf 1712289)) (lf 3342691)) (node (node (lf 128104984289417) (lf 8043537107742221467678) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062963875027697860) (lf 1107962482066227212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577380161131920359472) (lf 945840589646479386) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 810737553325326360))) (node (node (node (lf 42334217707533) (lf 878301994438541356) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633159703) (lf 88520753365014) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 891795194289242132) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 882796790993469478) (lf 1056893) (lf 1056893))) (node (node (lf 30238650343447) (lf 1080973872671359048) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 74769609424904) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 909835981346619412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 1062957271447273522) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614550798350) (lf 8043483061248158040088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119310502125705) (lf 8707745983091911983112) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551554600) (lf 9002893895968383074326) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375481)) (node (node (lf 90673421238059478307602444) (lf 9297942726354516951070) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 909804095509250060) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 945840592331096090) (lf 68727597867061) (lf 68727597867061)) (lf 1116982327987077144))) (node (node (node (lf 43432789811215) (lf 819750800632234030) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 129749620129825) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 91262015537172) (lf 122609976631495) (lf 122609976631495)) (node (lf 3490065) (lf 9002893904764476096550) (lf 3490065) (lf 3490065))) (node (node (lf 963870386419859607) (lf 963886881576763476) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564849) (lf 7453160220494521352200) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 693636808805924886) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 1099005860212703282) (lf 3391821) (lf 3391821))) (node (node (lf 270365) (lf 6198817663272125448220) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 639588114242846732) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 9076743922658138800150) (lf 7181262891) (lf 7181262891)) (lf 734170311808974864)) (node (node (lf 12819226791) (lf 8855419026968287068190) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 78068144308238) (lf 7583965261) (lf 7583965261)) (node (lf 205616728432694) (lf 3355787300) (lf 205616728432694) (lf 205616728432694)) (lf 981891931620196380)))) (node (node (node (node (lf 565261) (lf 981874339568369694) (lf 565261) (lf 565261)) (node (lf 16174686381) (lf 74775448141832) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 693632416128122894) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775456473) (lf 909834881834975268) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907429036952849072140) (lf 963869287243235380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254906395) (lf 1098993765584617505) (lf 8254906395) (lf 8254906395)) (node (lf 8120901717) (lf 1098969576328445972) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 129749620244522) (lf 3211559) (lf 3211559))) (node (node (lf 87421711769739) (lf 6641512492847125954576) (lf 87421711769739) (lf 87421711769739)) (node (lf 116561655931074) (lf 747672308289945608) (lf 116561655931074) (lf 116561655931074)) (node (lf 778273) (lf 7453232285785140805654) (lf 778273) (lf 778273)) (node (lf 3375457) (lf 945866980610162762) (lf 3375457) (lf 3375457))) (node (node (lf 100066833784994) (lf 8043699236229295472668) (lf 100066833784994) (lf 100066833784994)) (node (lf 100344827939109294114947084) (lf 693631311247785996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399170220) (lf 747682208726433818) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 1116982327450206224))) (node (node (node (lf 109962438246537) (lf 954855490918711336) (lf 109962438246537) (lf 109962438246537)) (node (lf 12617973941) (lf 10804822036) (lf 12617973941) (lf 12617973941)) (node (lf 64327135043605) (lf 8560172033800502018062) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732019293) (lf 1107996566926999588) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161207443) (lf 981891933365026870) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 6124958618387998687240) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 129749620244500) (lf 1794139) (lf 1794139)) (node (lf 3506479) (lf 1062960569982205994) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663781805736280076) (lf 7822131135164449013776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 74774978314248) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 82471559708694) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 1044931881915957384) (lf 7527046288075924013086) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 52232104534087) (lf 7305658327697637818380) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175177905) (lf 84670583029786) (lf 16175177905) (lf 16175177905)) (lf 900809545872900120))) (node (node (node (lf 112709673787531) (lf 918841537910636588) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669463) (lf 88521021210650) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 1098960780235292692) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 1098969576328478758) (lf 3350935) (lf 3350935))) (node (node (lf 1252030385236410391) (lf 963882481382768716) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 516153) (lf 909801896485748744) (lf 516153) (lf 516153)) (node (lf 122060489179290) (lf 1107994367903711252) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 909835981346619442) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076311) (lf 6346391613663047041048) (lf 122606218076311) (lf 122606218076311)) (node (lf 128107668906181) (lf 8707754990291166740488) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 7748524306153106620438) (lf 132506789159081) (lf 132506789159081)) (lf 3506553)) (node (node (lf 129754989985965) (lf 7822230222052832739358) (lf 129754989985965) (lf 129754989985965)) (node (lf 13893197967) (lf 7748515293456293724172) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028083) (lf 1107970178916728858) (lf 139104933028083) (lf 139104933028083)) (lf 878288799225069596))) (node (node (node (lf 1216014783430770703) (lf 927837191689322542) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 891803990382395425) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 108856349065236) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 9076689888258703278118) (lf 3293463) (lf 3293463))) (node (node (lf 84628054252200188107210772) (lf 1135023665269669972) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548449) (lf 693629112224530440) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 9076491721079005593622) (lf 6376054863) (lf 6376054863)) (node (lf 3359055) (lf 1108019656671526962) (lf 3359055) (lf 3359055))) (node (node (lf 1319069) (lf 7379409283991684235292) (lf 1319069) (lf 1319069)) (node (lf 1486246157188972619) (lf 675616911396077580) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1941613) (lf 9076897045045469675542) (lf 1941613) (lf 1941613)) (lf 734173610343907344)) (node (node (lf 3288719405) (lf 7822230229749414133804) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 909805195020632078) (lf 7583965201) (lf 7583965201)) (node (lf 136905775538391) (lf 115454224187428) (lf 136905775538391) (lf 136905775538391)) (lf 756694358199435294))))) (node (node (node (node (node (lf 1335435) (lf 878297595452440606) (lf 1335435) (lf 1335435)) (node (lf 3288702993) (lf 9298113870836938735660) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 5682272792713718054926) (lf 14027432137) (lf 14027432137)) (node (lf 16577650871) (lf 8187625508) (lf 16577650871) (lf 16577650871))) (node (node (lf 113810124972175) (lf 1116988376039227438) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 107756703334433) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 134148203511828) (lf 135804116066455) (lf 135804116066455)) (node (lf 3473689) (lf 9076743931454231822374) (lf 3473689) (lf 3473689))) (node (node (lf 828750302635278472) (lf 1080983768276009050) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1614019) (lf 74770146426888) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 882787994900398102) (lf 1827035) (lf 1827035)) (node (lf 3227987) (lf 891820486546735172) (lf 3227987) (lf 3227987))) (node (node (lf 3020234789) (lf 8043492070646436053020) (lf 3020234789) (lf 3020234789)) (node (lf 8634004080183119200394) (lf 76969169551372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845393964) (lf 84665751076890) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 783715955024183312))) (node (node (node (lf 1677860873) (lf 783718705078321192) (lf 1677860873) (lf 1677860873)) (node (lf 168228903354419) (lf 76974471151628) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361344659) (lf 1044913185855143950) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641107641) (lf 107760327360548) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 97316511015049) (lf 1116991674574110772) (lf 97316511015049) (lf 97316511015049)) (node (lf 499765) (lf 630578715964833800) (lf 499765) (lf 499765)) (node (lf 14564384981) (lf 108856349114388) (lf 14564384981) (lf 14564384981)) (node (lf 3424553) (lf 909834881834975274) (lf 3424553) (lf 3424553))) (node (node (lf 120407194820747) (lf 7379400270195359711248) (lf 120407194820747) (lf 120407194820747)) (node (lf 179225630408775) (lf 8560036922513145774088) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 9076545764274534137878) (lf 663585) (lf 663585)) (lf 3514795)) (node (node (lf 57727112241161) (lf 9150566931048665137180) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 76968632811532) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925327) (lf 945840589646413850) (lf 1925327) (lf 1925327)) (lf 878288798956634136))) (node (node (node (lf 13624254603) (lf 1080956280485314600) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 111055640731668) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 9002956941965119864846) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980541676) (lf 1108013059601661988) (lf 16980541676) (lf 16980541676))) (node (node (lf 46731190542357) (lf 918844288233209928) (lf 46731190542357) (lf 46731190542357)) (node (lf 516143) (lf 8559928836122088685576) (lf 516143) (lf 516143)) (node (lf 50033349713947) (lf 909834881834975252) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326259) (lf 127551536955434) (lf 3326259) (lf 3326259))) (node (node (lf 846764701413228684) (lf 6346382606463792283672) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 114912455614661) (lf 1044909887320375304) (lf 114912455614661) (lf 114912455614661)) (node (lf 133056612024482) (lf 1062931982679687190) (lf 133056612024482) (lf 133056612024482)) (lf 3482023)) (node (node (lf 1342130966160048171) (lf 8855211861385427648542) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12322848423588720590862) (lf 882782497342308364) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1085497268139327664) (lf 7453376403172240179226) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 927848735823216664))) (node (node (node (lf 774704907479523466) (lf 963877534184423468) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1107989974287310998) (lf 2818867233) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215052822) (lf 84665750994964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3547567) (lf 1044926379994791974) (lf 3547567) (lf 3547567))) (node (node (lf 118208171548823) (lf 954876381639639118) (lf 118208171548823) (lf 118208171548823)) (node (lf 466993) (lf 74774978134024) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 1098993765584617492) (lf 6241869853) (lf 6241869853)) (node (lf 3424585) (lf 108859839004722) (lf 3424585) (lf 3424585))) (node (node (lf 7010483411371519295630) (lf 8043492068447412797464) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8560262142083443769540) (lf 8707908112678497615880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355079848104) (lf 891795197779296278) (lf 136355079848104) (lf 136355079848104)) (lf 3391869)) (node (node (lf 26941189349415) (lf 7896107270340352737310) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 8707773006888699510796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863572) (lf 909818389160312868) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 819744752848519196)))) (node (node (node (node (lf 106663500726410) (lf 900809546275553310) (lf 106663500726410) (lf 106663500726410)) (node (lf 7583703057) (lf 9298122882434240004148) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 7748308128972945932302) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445950943320) (lf 115454224252964) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 113811198828687) (lf 900818892459933748) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 891820483057057825) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 91262820859924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440925) (lf 1062940779712708646) (lf 3440925) (lf 3440925))) (node (node (lf 972878685320454280) (lf 1135039058432458864) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1613893) (lf 945830694041714696) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1044917583901655062) (lf 14967038111) (lf 14967038111)) (node (lf 3391829) (lf 945863682075279428) (lf 3391829) (lf 3391829))) (node (node (lf 30239724216359) (lf 8043537106642709839900) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 945832893064839180) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091565) (lf 1098962979258662938) (lf 139104396091565) (lf 139104396091565)) (lf 900809545336029200))) (node (node (node (lf 40134926082057) (lf 819747502097350696) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 1062926485121409036) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206032956583854226) (lf 747675606824828942) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1121531563521802424) (lf 1062958370958917668) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 114908697043081) (lf 918834390481076278) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074925) (lf 7231754255613330292744) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 134148203560980) (lf 14564368585) (lf 14564368585)) (node (lf 3309867) (lf 1107993268392067114) (lf 3309867) (lf 3309867))) (node (node (lf 981871590655615114) (lf 8043483056850111528976) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 963883583378350274) (lf 747672313121783816) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826977) (lf 891795194289405974) (lf 1826977) (lf 1826977)) (lf 3228003)) (node (node (lf 89464347826477860678565896) (lf 7600815249972386922526) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912724033677) (lf 909804095509135372) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 84670582964250) (lf 1974385) (lf 1974385)) (lf 878296495538143256))) (node (node (node (lf 1155085) (lf 878297596391964716) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 88520752709654) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154915848402) (lf 82466190835732) (lf 134154915848402) (lf 134154915848402)) (node (lf 2023647) (lf 134148606820388) (lf 2023647) (lf 2023647))) (node (node (lf 46732801187861) (lf 963880282359513160) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 693629111150739464) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 1098986069003108372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 909834881834975282) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915351) (lf 7526974227183351070744) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107132035271) (lf 74774978379784) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 7305793441184017317910) (lf 62129453998121) (lf 62129453998121)) (lf 3211639)) (node (node (lf 59926403964941) (lf 7527055295275178770462) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 1062926485121482764) (lf 114912858267791) (lf 114912858267791)) (node (lf 135256306770130) (lf 9076707896060143026202) (lf 135256306770130) (lf 135256306770130)) (lf 981874339165716504))) (node (node (node (lf 918828892453732493) (lf 1116987276527599660) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 108856349065249) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1044919782924828692) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408145) (lf 7453367402570055188518) (lf 3408145) (lf 3408145))) (node (node (lf 819742003801809042) (lf 1117005968225271886) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 96718788214909369626001440) (lf 675614714251886600) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 129750560243732) (lf 8389369933) (lf 8389369933)) (node (lf 3195211) (lf 111058862293042) (lf 3195211) (lf 3195211))) (node (node (lf 8191210140627843072142) (lf 6715425574329711493144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769480) (lf 1062924287038291976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 909809596288811030) (lf 7315742763) (lf 7315742763)) (lf 3506557)) (node (node (lf 11142112670088899641358) (lf 7896161313535881281566) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965263) (lf 675618010907705358) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 1098969576328445988) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 954852741669879836)))) (node (node (node (node (lf 565257) (lf 954852741804097566) (lf 565257) (lf 565257)) (node (lf 16174686383) (lf 88519813005320) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 9076473702282449567758) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554793) (lf 135247849472036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 927837191354318991) (lf 927840490224205876) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254890027) (lf 909835981346619425) (lf 8254890027) (lf 8254890027)) (node (lf 5973401673) (lf 945847186716147732) (lf 5973401673) (lf 5973401673)) (node (lf 3522847) (lf 111055640870954) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 6198790635077291409424) (lf 6107144219) (lf 6107144219)) (node (lf 117111747322053) (lf 1107960283042971656) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 747680004334469142) (lf 778333) (lf 778333)) (node (lf 3490139) (lf 909835984567877702) (lf 3490139) (lf 3490139))) (node (node (lf 161631833538599) (lf 8043591149838238384156) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551710733) (lf 675616912335618060) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399415980) (lf 7305658335394219212826) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 963859940119330832))) (node (node (node (lf 110512261243017) (lf 918826693899681832) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337380) (lf 1044913185855119374) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158341) (lf 1098956382189010958) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255266907) (lf 945866977925742628) (lf 8255266907) (lf 8255266907))) (node (node (lf 7674638256168252850312) (lf 963870386754863158) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 639585915219591176) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 111055640870932) (lf 14564270233) (lf 14564270233)) (node (lf 3522861) (lf 1062958370958917674) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 6641539514444890226704) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 909801896485928968) (lf 1646665) (lf 1646665)) (node (lf 122060287901856) (lf 1062931982679621654) (lf 122060287901856) (lf 122060287901856)) (lf 3178857)) (node (node (lf 128105521160329) (lf 9297915704756752678942) (lf 128105521160329) (lf 128105521160329)) (node (lf 936861435992506508) (lf 76974001520652) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111225898279994892218925104) (lf 1062934181702942746) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 878300893584719896))) (node (node (node (lf 42334217805837) (lf 900814494413422636) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 84664811528218) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 909809593067159572) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056889) (lf 891803990382428198) (lf 1056889) (lf 1056889))) (node (node (lf 47830836387863) (lf 1117002669690388552) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564847) (lf 74770146295816) (lf 1564847) (lf 1564847)) (node (lf 120410684874907) (lf 945864778902454292) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473729) (lf 1098986069003108402) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614550765582) (lf 9150287705672744402968) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128106595147913) (lf 9076680864566774104072) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598065704) (lf 9076680872263355498518) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424633)) (node (node (lf 130304007577741) (lf 6715425577628246376478) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 1062926485121548300) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 1044919784133427226) (lf 66528305913909) (lf 66528305913909)) (lf 1134996726496591896))) (node (node (node (lf 43433863553039) (lf 900815593925050414) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 135247849357345) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068499) (lf 2818867220) (lf 135804653068499) (lf 135804653068499)) (node (lf 3522833) (lf 882796794617561126) (lf 3522833) (lf 3522833))) (node (node (lf 963870386419851410) (lf 981901277938794580) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564833) (lf 8559964864919107715080) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 693636809342795798) (lf 6376087639) (lf 6376087639)) (node (lf 3440973) (lf 1108013059601662002) (lf 3440973) (lf 3440973))) (node (node (lf 270361) (lf 6346391615862070296604) (lf 270361) (lf 270361)) (node (lf 12175328519692063703115) (lf 639588115316588556) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1941739) (lf 945838393307840534) (lf 1941739) (lf 1941739)) (lf 878285499884830736)) (node (node (lf 11745419407) (lf 9150566932148176764958) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 78068681179150) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 107756703268900) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1080953531236483100)))) (node (node (node (node (lf 303125) (lf 981891931754414110) (lf 303125) (lf 303125)) (node (lf 11879653521) (lf 1044909887320236040) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 747675606019506190) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775456441) (lf 945863679390810148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072136) (lf 963877534721294388) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3422904347) (lf 115456908869665) (lf 3422904347) (lf 3422904347)) (node (lf 5973385241) (lf 1107976775717404692) (lf 5973385241) (lf 5973385241)) (node (lf 3260711) (lf 134148203626538) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 8043465042451602014224) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561924366530) (lf 7231871349203642138632) (lf 116561924366530) (lf 116561924366530)) (node (lf 761937) (lf 7748380190965030502422) (lf 761937) (lf 761937)) (node (lf 3408225) (lf 1062960570922008650) (lf 3408225) (lf 3408225))) (node (node (lf 100067236438178) (lf 8043708243428550230044) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939109294114897932) (lf 693631311784656908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175161551) (lf 84665751126042) (lf 16175161551) (lf 16175161551)) (lf 1134996725959720976))) (node (node (node (lf 109962438312073) (lf 954870334661230632) (lf 109962438312073) (lf 109962438312073)) (node (lf 134153036562613) (lf 91268122460180) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762089264516544363790356) (lf 8707745986390446866446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658288700) (lf 111058862293028) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 639585917232857096) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278219) (lf 134148203626516) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522863) (lf 111058862293034) (lf 3522863) (lf 3522863))) (node (node (lf 85837127663781805736230924) (lf 7895918111459421437968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 882780298319118344) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 882787994900512790) (lf 1925283) (lf 1925283)) (lf 3375473)) (node (node (lf 1044936279962468488) (lf 7600833264370896437278) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 43435743043599) (lf 8707610877302113878028) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175145169) (lf 7453367395972985421850) (lf 16175145169) (lf 16175145169)) (lf 900827138058944536))) (node (node (node (lf 95118293082253) (lf 927836092177694764) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505322663) (lf 891797393312587802) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 1107967979624251412) (lf 65426781003799) (lf 65426781003799)) (node (lf 3416479) (lf 1107976775717437478) (lf 3416479) (lf 3416479))) (node (node (lf 1252047979033067543) (lf 981896879892283468) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516145) (lf 945830694041583624) (lf 516145) (lf 516145)) (node (lf 120410617757850) (lf 108859839004692) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211591) (lf 945864778902454322) (lf 3211591) (lf 3211591))) (node (node (lf 105014032031887) (lf 6420178589958019465240) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502109321) (lf 8560199052099731406856) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 8560181045397803286550) (lf 136904835670185) (lf 136904835670185)) (lf 3539321)) (node (node (lf 129754184654988) (lf 7896017198347805163550) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966972615) (lf 8707745985290935238668) (lf 14966972615) (lf 14966972615)) (node (lf 139104664576213) (lf 91262283989028) (lf 139104664576213) (lf 139104664576213)) (lf 756694358065217564))) (node (node (node (lf 87420906365067) (lf 954858789453594670) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639513) (lf 1044926379994693665) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 111055640756244) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326231) (lf 891803993872318502) (lf 3326231) (lf 3326231))) (node (node (lf 84628054252200188107210760) (lf 981902377450422358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 8559982879317617229832) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 693636814174634006) (lf 6376054815) (lf 6376054815)) (node (lf 3440975) (lf 135248118464562) (lf 3440975) (lf 3440975))) (node (node (lf 1319065) (lf 7526983236581629083676) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 693631310173995020) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 1098960780638715926) (lf 68727060930637) (lf 68727060930637)) (lf 878288798419763216)) (node (node (lf 3288719401) (lf 9150395803058917769260) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 945833992576466958) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538359) (lf 127550328487972) (lf 136905775538359) (lf 136905775538359)) (lf 878294296917508126))))) (node (node (node (node (node (lf 1597579) (lf 810737553727979550) (lf 1597579) (lf 1597579)) (node (lf 7583703085) (lf 8855401020266358947884) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 6124994650483552600078) (lf 16174948557) (lf 16174948557)) (node (lf 1117028513516011702) (lf 107756703334436) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 113811198713999) (lf 1135002774548742190) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 107760797122610) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 135247849357332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490073) (lf 945847189400862758) (lf 3490073) (lf 3490073))) (node (node (lf 972865490711134344) (lf 1117012565295038554) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630403) (lf 882780298319003656) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 891795194289356822) (lf 14967070879) (lf 14967070879)) (node (lf 3277139) (lf 7748542345840383574084) (lf 3277139) (lf 3277139))) (node (node (lf 3557105701) (lf 8855148809891132719132) (lf 3557105701) (lf 3557105701)) (node (lf 8634058123378647646346) (lf 882782497342128140) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091627) (lf 891797393312612378) (lf 139104396091627) (lf 139104396091627)) (lf 878297594512916496))) (node (node (node (lf 22541666230281) (lf 878297596123529256) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 76968230133772) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056162730178) (lf 1062927584633061390) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136904835801273) (lf 909835981346619428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 114908697059465) (lf 1135006073083625524) (lf 114908697059465) (lf 114908697059465)) (node (lf 499757) (lf 5534653800828964536328) (lf 499757) (lf 499757)) (node (lf 14564384969) (lf 111055640805396) (lf 14564384969) (lf 14564384969)) (node (lf 3522857) (lf 945863679390810154) (lf 3522857) (lf 3522857))) (node (node (lf 711654513434574986) (lf 7600761199080276983824) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 179226167279687) (lf 8707610875103090622472) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 747680009703178262) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539297)) (node (node (lf 57727112224777) (lf 9298140883638609985564) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 76969169682444) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925295) (lf 1044919782924959770) (lf 1925295) (lf 1925295)) (lf 756694357796782104))) (node (node (node (lf 10403045515) (lf 1116985077504344104) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796967) (lf 115454224113684) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 9076842997451894620174) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104597409980) (lf 127551536955428) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 3556974613) (lf 927851485340483656) (lf 3556974613) (lf 3556974613)) (node (lf 516127) (lf 8707502788712033533960) (lf 516127) (lf 516127)) (node (lf 67626072694811) (lf 945863679390810132) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391797) (lf 129750560243754) (lf 3391797) (lf 3391797))) (node (node (lf 103364831715468) (lf 6420169582758764707864) (lf 103364831715468) (lf 103364831715468)) (node (lf 119310502125765) (lf 1062924286098292744) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 1098960780235522070) (lf 1908841) (lf 1908841)) (lf 3506545)) (node (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 891789696731267084) (lf 14027448523) (lf 14027448523)) (node (lf 16577896691) (lf 7748524308352129875994) (lf 16577896691) (lf 16577896691)) (lf 954852741401444376))) (node (node (node (lf 918820095555379338) (lf 981879287706239020) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107986675685179542) (lf 3355738145) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441748167) (lf 882790193923571732) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 1062940778772709414) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 963883580894396494) (lf 118209782161559) (lf 118209782161559)) (node (lf 466977) (lf 675614713312362504) (lf 466977) (lf 466977)) (node (lf 6241820749) (lf 115456908869652) (lf 6241820749) (lf 6241820749)) (node (lf 3457353) (lf 945866977925742642) (lf 3457353) (lf 3457353))) (node (node (lf 8191075032088930599054) (lf 8855148807692109463576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 9003056017858387312648) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 8707773012386257649686) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 34637770743847) (lf 8043681222930297585694) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 9003074034455920082956) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863540) (lf 945847186716147748) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 900809546141335580)))) (node (node (node (node (lf 106505) (lf 900827138461597726) (lf 106505) (lf 106505)) (node (lf 11879702701) (lf 7896107283534492270646) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 8559964868217642598414) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950812216) (lf 127550328553508) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 783713206245908618) (lf 900827139937992756) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622825) (lf 945863679390810145) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 882796790993436692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490077) (lf 9076897053841562697766) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 1135043456478969976) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1044909887320260616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1098960780235407382) (lf 1827023) (lf 1827023)) (node (lf 3359063) (lf 1107993268660912196) (lf 3359063) (lf 3359063))) (node (node (lf 1324087980348211239) (lf 8043555121041219354652) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 51132458688581) (lf 1062926485121302540) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057627309) (lf 84670582915098) (lf 132507057627309) (lf 132507057627309)) (lf 918823943845543952))) (node (node (node (lf 92919001391241) (lf 878301994170105896) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987412501) (lf 882783596853862414) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056095482002) (lf 8560036925811680657422) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121531562716496056) (lf 1098987168514752548) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 114910844559497) (lf 927841589735833654) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074909) (lf 7305541231908302716936) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 8187625492) (lf 16711885013) (lf 16711885013)) (node (lf 3326251) (lf 107760327360554) (lf 3326251) (lf 3326251))) (node (node (lf 981870491076804746) (lf 6198817656675055681552) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 113263121064130) (lf 74770146476040) (lf 113263121064130) (lf 113263121064130)) (node (lf 1777873) (lf 909809593067323414) (lf 1777873) (lf 1777873)) (lf 3260771)) (node (node (lf 97318121824393) (lf 7822176178857304195102) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 1062926485121433612) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577380161132188991568) (lf 882790193923768346) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 783715955561054232))) (node (node (node (lf 24740957921293) (lf 810742501865848876) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 882787994900373526) (lf 65424633258007) (lf 65424633258007)) (node (lf 134154714497220) (lf 82466727706644) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023615) (lf 135248118464548) (lf 2023615) (lf 2023615))) (node (node (lf 5704687637) (lf 963880284506996808) (lf 5704687637) (lf 5704687637)) (node (lf 12819292319) (lf 74769206771720) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 1107993268392067092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375425) (lf 945863679390810162) (lf 3375425) (lf 3375425))) (node (node (lf 86440483642843358226989070) (lf 7600761203478323494936) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 114912455614601) (lf 7305793433487435923464) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7748515298953851863062) (lf 66527500509225) (lf 66527500509225)) (lf 3252619)) (node (node (lf 59926403915789) (lf 7822203200455068467230) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 76974001569804) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 909811795312066586) (lf 2007157) (lf 2007157)) (lf 981891931351760920))) (node (node (node (lf 1171471) (lf 1135001675037114412) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 111055640756257) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1098962979258581012) (lf 119311441649815) (lf 119311441649815)) (node (lf 3440913) (lf 7748515307749944885286) (lf 3440913) (lf 3440913))) (node (node (lf 963857191877664914) (lf 1135020366734786638) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564861) (lf 7231799291609604079624) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 134148606820372) (lf 6241755165) (lf 6241755165)) (node (lf 3244363) (lf 1108000964973576242) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 7896017195049270280216) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443753096) (lf 1098953084057321480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255266891) (lf 8707809041183276679190) (lf 8255266891) (lf 8255266891)) (lf 3539325)) (node (node (lf 11879702671) (lf 8043735266125826129950) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 78067741655054) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 1107976775717404708) (lf 2023543) (lf 2023543)) (lf 963859940924637212)))) (node (node (node (node (lf 172045) (lf 954870333990141982) (lf 172045) (lf 172045)) (node (lf 11879686313) (lf 88519813136392) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 675618017618608142) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775554777) (lf 8187691044) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 927837191354310794) (lf 954862087988478004) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254890011) (lf 1062958370958917665) (lf 8254890011) (lf 8254890011)) (node (lf 5973401625) (lf 1044926379994693652) (lf 5973401625) (lf 5973401625)) (node (lf 3326245) (lf 115454224252970) (lf 3326245) (lf 3326245))) (node (node (lf 6107160603) (lf 6346364587667236257808) (lf 6107160603) (lf 6107160603)) (node (lf 954875284611965122) (lf 74774978265096) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778329) (lf 747680004871340054) (lf 778329) (lf 778329)) (node (lf 3539291) (lf 9076743949046417866822) (lf 3539291) (lf 3539291))) (node (node (lf 100617059377319) (lf 8043600157037493141532) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 7305586270103599759372) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 7453232287984164061210) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 981874338628845584))) (node (node (node (lf 92369178460297) (lf 918841537642201128) (lf 92369178460297) (lf 92369178460297)) (node (lf 93091568025198314593337364) (lf 1062927584633036814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1107963581577969678) (lf 46734814781461) (lf 46734814781461)) (node (lf 1702428837122228314) (lf 1062960569982205988) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 7674638256168252833928) (lf 963877534855512118) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058221) (lf 5534662808028219293704) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 115454224252948) (lf 16711884953) (lf 16711884953)) (node (lf 3359023) (lf 108859839004714) (lf 3359023) (lf 3359023))) (node (node (lf 85835946946058649289785356) (lf 7379409277394614468624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 1044909887320309768) (lf 57729259987013) (lf 57729259987013)) (node (lf 2900074) (lf 1098960780235456534) (lf 2900074) (lf 2900074)) (lf 3211625)) (node (node (lf 828759099802173576) (lf 6420241643651337650206) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1062963875027648652) (lf 747674506776330252) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177961) (lf 1098962979258777626) (lf 16175177961) (lf 16175177961)) (lf 819744752580083736))) (node (node (node (lf 86321394720907) (lf 900827139401121836) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107859607) (lf 88521021095962) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470535) (lf 945838390622994452) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056881) (lf 909818389160345638) (lf 1056881) (lf 1056881))) (node (node (lf 47832447000599) (lf 927853684363739212) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564831) (lf 882780298318872584) (lf 1564831) (lf 1564831)) (node (lf 122060489244874) (lf 1044943972181000212) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506497) (lf 1107993268392067122) (lf 3506497) (lf 3506497))) (node (node (lf 87421577519247) (lf 9297861658262689251352) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107132035269) (lf 7453376393276635529224) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 882787998524538902) (lf 136905372803273) (lf 136905372803273)) (lf 3449251)) (node (node (lf 130304812884109) (lf 7379508364282998194206) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972619) (lf 1098955282677383180) (lf 14966972619) (lf 14966972619)) (node (lf 68727329169461) (lf 1062934182642941978) (lf 68727329169461) (lf 68727329169461)) (lf 1135014318682636312))) (node (node (node (lf 43433863667727) (lf 900827139535339566) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 8187576353) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 3355738132) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211543) (lf 7748524314949199642662) (lf 3211543) (lf 3211543))) (node (node (lf 1253401) (lf 1080980469741125716) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 9002686722688942260232) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 8559982887014198624278) (lf 6376087631) (lf 6376087631)) (node (lf 3457357) (lf 1099008059235991602) (lf 3457357) (lf 3457357))) (node (node (lf 270353) (lf 6420178592157042720796) (lf 270353) (lf 270353)) (node (lf 1486246156383649867) (lf 639588115719241740) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15906726091) (lf 9076843001849941131286) (lf 15906726091) (lf 15906726091)) (lf 734172510832263184)) (node (node (lf 12819226767) (lf 9298140884738121613342) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 882783596853755918) (lf 7583965257) (lf 7583965257)) (node (lf 205616661053494) (lf 108856349114404) (lf 205616661053494) (lf 205616661053494)) (lf 1116982328255512604)))) (node (node (node (node (lf 565269) (lf 1080953531370700830) (lf 565269) (lf 565269)) (node (lf 16174686377) (lf 88519813840904) (lf 16174686377) (lf 16174686377)) (node (lf 133605361361107) (lf 78068144439310) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775325369) (lf 1044942872669356068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907429036952849055752) (lf 981883685752750132) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254808107) (lf 127554154348648) (lf 8254808107) (lf 8254808107)) (node (lf 8120901705) (lf 91267652698132) (lf 8120901705) (lf 8120901705)) (node (lf 3309863) (lf 135247849472042) (lf 3309863) (lf 3309863))) (node (node (lf 120407060603027) (lf 9297843639466133225488) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (node (lf 1056861) (lf 8560036930209727168534) (lf 1056861) (lf 1056861)) (node (lf 3440993) (lf 9003056058540317540434) (lf 3440993) (lf 3440993))) (node (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 7231817308207136849932) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974479) (lf 882790193923702810) (lf 1974479) (lf 1974479)) (lf 734172511369134104))) (node (node (node (lf 900812294652559497) (lf 963862690173468712) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16376070325) (lf 2818842644) (lf 16376070325) (lf 16376070325)) (node (lf 102762974726248130400518164) (lf 7453376396575170412558) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672121417788) (lf 1098993765584617508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 115459056910483) (lf 1116992774085738550) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091053) (lf 7231763262812585050120) (lf 16980091053) (lf 16980091053)) (node (lf 51133398212635) (lf 135247849472020) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195187) (lf 1098993765584617514) (lf 3195187) (lf 3195187))) (node (node (lf 103914386186381) (lf 8043492064049366286352) (lf 103914386186381) (lf 103914386186381)) (node (lf 99135164195684672269221896) (lf 891787497708077064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 891795194289471510) (lf 1990851) (lf 1990851)) (lf 3408241)) (node (node (lf 8560118009301034123400) (lf 7822194193255813709854) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 52232104534031) (lf 9076545758776975998988) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175145137) (lf 7748515301152875118618) (lf 16175145137) (lf 16175145137)) (lf 918823944382414872))) (node (node (node (lf 112710479126669) (lf 954857689941966892) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968320663) (lf 909811792090505242) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 82471559544852) (lf 65427317907527) (lf 65427317907527)) (node (lf 3449251) (lf 91267652730918) (lf 3449251) (lf 3449251))) (node (node (lf 1252047979033116695) (lf 1080976071694614604) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516129) (lf 1044909887320129544) (lf 516129) (lf 516129)) (node (lf 6241869909) (lf 1098989367538040852) (lf 6241869909) (lf 6241869909)) (node (lf 3260743) (lf 1044943972181000242) (lf 3260743) (lf 3260743))) (node (node (lf 122606218076303) (lf 6641539518842936737816) (lf 122606218076303) (lf 122606218076303)) (node (lf 128106595131529) (lf 8707773004689676255240) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355549880520) (lf 8707754997987748134934) (lf 136355549880520) (lf 136355549880520)) (lf 3187075)) (node (node (lf 129754989961356) (lf 8043591150937750011934) (lf 129754989961356) (lf 129754989961356)) (node (lf 122609439662223) (lf 882782500966400012) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028053) (lf 91262820859940) (lf 139104933028053) (lf 139104933028053)) (lf 774708756574732316))) (node (node (node (lf 96216999387275) (lf 963865988708352046) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 1062940778772611105) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 115454224138260) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375385) (lf 7748542329347709157414) (lf 3375385) (lf 3375385))) (node (node (lf 84628054252200188107194376) (lf 1080981569252753494) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515681) (lf 693629117593239560) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 747680004066017302) (lf 6375989279) (lf 6375989279)) (node (lf 3457359) (lf 7748524331441874059332) (lf 3457359) (lf 3457359))) (node (node (lf 1319057) (lf 7600770212876601507868) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 76968230027276) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 1107967979893473302) (lf 68727060930605) (lf 68727060930605)) (lf 756694357259911184)) (node (node (lf 3288719377) (lf 9297969755648862617644) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 1062927584632930318) (lf 14027448521) (lf 14027448521)) (node (lf 16712130775) (lf 129749620178980) (lf 16712130775) (lf 16712130775)) (lf 774708756708950046))))) (node (node (node (node (node (lf 1335443) (lf 878300893987373086) (lf 1335443) (lf 1335443)) (node (lf 3288670225) (lf 9298276000423524368428) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 675618012249899022) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 108856349179940) (lf 2039929) (lf 2039929))) (node (node (lf 96217938911371) (lf 819754099167117364) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622745) (lf 108856349179937) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 8187576340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375389) (lf 9076843010646034153510) (lf 3375389) (lf 3375389))) (node (node (lf 972878685320454294) (lf 1135026963804553306) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1663171) (lf 891787497707962376) (lf 1663171) (lf 1663171)) (node (lf 14967038159) (lf 909809593067274262) (lf 14967038159) (lf 14967038159)) (node (lf 3293523) (lf 909834885056249924) (lf 3293523) (lf 3293523))) (node (node (lf 1315079681447624741) (lf 9150296715071022415900) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8634058124478159274122) (lf 891789696731086860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639757) (lf 909811792090529818) (lf 139104127639757) (lf 139104127639757)) (lf 810737552788455440))) (node (node (node (lf 40133852274697) (lf 810740302842593320) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834789) (lf 88520081571852) (lf 33538661834789) (lf 33538661834789)) (node (lf 8043744303020015894674) (lf 1098956382188896270) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1121531563521933528) (lf 945864778902454308) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 114910844559503) (lf 900819991971561526) (lf 114910844559503) (lf 114910844559503)) (node (lf 499741) (lf 630578717038575624) (lf 499741) (lf 499741)) (node (lf 16711885015) (lf 115454224187412) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 1062957271447273514) (lf 3195179) (lf 3195179))) (node (node (lf 8043492070650799079562) (lf 7822122127965194256400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 179226167328839) (lf 9002758780282980319240) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827033) (lf 82466727870486) (lf 1827033) (lf 1827033)) (lf 3162467)) (node (node (lf 89462576903014139050622984) (lf 6420223629252828135454) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 130305886871693) (lf 882782497342259212) (lf 130305886871693) (lf 130305886871693)) (node (lf 1695919) (lf 1062934181702877210) (lf 1695919) (lf 1695919)) (lf 878294296514854936))) (node (node (node (lf 13624270987) (lf 1134999476013858856) (lf 13624270987) (lf 13624270987)) (node (lf 34638307680295) (lf 134148203487252) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 82465788182548) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980541628) (lf 1099008059235991588) (lf 16980541628) (lf 16980541628))) (node (node (lf 5704458261) (lf 954873083104755784) (lf 5704458261) (lf 5704458261)) (node (lf 4228309039) (lf 9002650693891923230728) (lf 4228309039) (lf 4228309039)) (node (lf 67626072629275) (lf 1044942872669356052) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424565) (lf 135248118464554) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 6641530511643681980440) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 1098953083654127624) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 1107967979624480790) (lf 66528037642313) (lf 66528037642313)) (lf 3539313)) (node (node (lf 24741897609229) (lf 6641611579735509680158) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300559) (lf 909804095509184524) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 9076689881661633511450) (lf 16443662547) (lf 16443662547)) (lf 963859940656201752))) (node (node (node (lf 918828891648401546) (lf 981891932693938220) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651826838) (lf 8657453092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 891797393312530452) (lf 135804250415315) (lf 135804250415315)) (node (lf 3260687) (lf 91267652796454) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488019) (lf 981897979403911246) (lf 100615985488019) (lf 100615985488019)) (node (lf 401441) (lf 6124994647185017716744) (lf 401441) (lf 401441)) (node (lf 8389369941) (lf 1099005860212703252) (lf 8389369941) (lf 8389369941)) (node (lf 3490121) (lf 1062960569982206002) (lf 3490121) (lf 3490121))) (node (node (lf 8191210140627843104918) (lf 9297870665461944008728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560226109437932765320) (lf 9076842994153359736840) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255283307) (lf 9002920917566147346454) (lf 8255283307) (lf 8255283307)) (lf 3441021)) (node (node (lf 25841409253391) (lf 8043699237328807100446) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 9076861010750892507148) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004367540) (lf 1044926379994693668) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 918823944650850332)))) (node (node (node (node (lf 172041) (lf 918823944785068062) (lf 172041) (lf 172041)) (node (lf 11879702697) (lf 88520082333708) (lf 11879702697) (lf 11879702697)) (node (lf 8855378520966094717072) (lf 8707538820807587446798) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 113643749955258445145505848) (lf 129749620244516) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 927828394321764490) (lf 918833290969448500) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622809) (lf 945863682545041476) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 891803990382395412) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 107756703334442) (lf 3359007) (lf 3359007))) (node (node (lf 2080612379) (lf 5756068777307456864272) (lf 2080612379) (lf 2080612379)) (node (lf 5167980613) (lf 1062924286098178056) (lf 5167980613) (lf 5167980613)) (node (lf 14966972575) (lf 1107967979624366102) (lf 14966972575) (lf 14966972575)) (node (lf 3424599) (lf 7748542346939895201862) (lf 3424599) (lf 3424599))) (node (node (lf 161631296618535) (lf 6715398554930970476572) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551710789) (lf 1098955282677137420) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 747682203357724698) (lf 139104127393965) (lf 139104127393965)) (lf 927831143100301328))) (node (node (node (lf 110511187435657) (lf 900812295390167080) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987297813) (lf 891790796242821134) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1062927584633110542) (lf 1744981) (lf 1744981)) (node (lf 1121530463204868280) (lf 1107994367903711268) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7674566190327676371080) (lf 927848737836482614) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 8559919828922833928200) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 107756703334420) (lf 14564368537) (lf 14564368537)) (node (lf 3391789) (lf 909835981346619434) (lf 3391789) (lf 3391789))) (node (node (lf 981871590588432522) (lf 6346391609265000529936) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117661167575234) (lf 882780298319052808) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777825) (lf 945838390623158294) (lf 1777825) (lf 1777825)) (lf 3309923)) (node (node (lf 128104447402121) (lf 7895963155152276619294) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 1098955282677268492) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132188794928) (lf 891797393312727066) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 878297595049787416))) (node (node (node (lf 42333143965709) (lf 819749701120606252) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307581975) (lf 891795194289332246) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915848388) (lf 882787994900283412) (lf 134154915848388) (lf 134154915848388)) (node (lf 16510599358) (lf 91262820892710) (lf 16510599358) (lf 16510599358))) (node (node (lf 1237015) (lf 981894680869027912) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 747672307484491784) (lf 1564855) (lf 1564855)) (node (lf 122610245066907) (lf 107760327360532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408193) (lf 1044942872669356082) (lf 3408193) (lf 3408193))) (node (node (lf 86441664369572614550798358) (lf 7895909108658213191704) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128107668906183) (lf 8560172030501967134728) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098088) (lf 8560172038198548529174) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3277175)) (node (node (lf 90673421238059478307651596) (lf 8043564129339985739806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609439695047) (lf 882782497342373900) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867093) (lf 9002956948562189631514) (lf 68727597867093) (lf 68727597867093)) (lf 1080953530968047640))) (node (node (node (lf 25840603766799) (lf 810743601377476654) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655849) (lf 115454224138273) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 84670582833172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3457297) (lf 8560172046994641551398) (lf 3457297) (lf 3457297))) (node (node (lf 963870386017198226) (lf 963886879429279828) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564857) (lf 7305586267904576503816) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 693636808403271702) (lf 8389369885) (lf 8389369885)) (node (lf 3293515) (lf 115456908869682) (lf 3293515) (lf 3293515))) (node (node (lf 270367) (lf 7896026202248525037592) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 1107960283312078856) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 9002956946363166375958) (lf 8255266859) (lf 8255266859)) (lf 3383707)) (node (node (lf 105015105872015) (lf 8043744273325080887326) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 747675606019375118) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 91267652698148) (lf 66528440148023) (lf 66528440148023)) (lf 981874339434151964)))) (node (node (node (node (lf 303117) (lf 963859941058854942) (lf 303117) (lf 303117)) (node (lf 11879686289) (lf 747672307484598280) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 693632410759413774) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775554745) (lf 891820483057057828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907356971112272592904) (lf 954870335466537012) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228210715) (lf 1062960569982205985) (lf 4228210715) (lf 4228210715)) (node (lf 5973385289) (lf 1062940778772611092) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 127550328553514) (lf 3162407) (lf 3162407))) (node (node (lf 87421711769747) (lf 6420151563962208682000) (lf 87421711769747) (lf 87421711769747)) (node (lf 112163609419970) (lf 747672307753074696) (lf 112163609419970) (lf 112163609419970)) (node (lf 778321) (lf 7305658333195195957270) (lf 778321) (lf 778321)) (node (lf 3318163) (lf 945864781586907206) (lf 3318163) (lf 3318163))) (node (node (lf 95668787273890) (lf 8043681221830785957916) (lf 95668787273890) (lf 95668787273890)) (node (lf 100344827939109294114947140) (lf 6125012663782550487052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 7748380193164053757978) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1080953530431176720))) (node (node (node (lf 109961364504713) (lf 927833893154439208) (lf 109961364504713) (lf 109961364504713)) (node (lf 93091568025198314593222676) (lf 88521021014036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 7305793436785970806798) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 1098989367538040868) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403111059) (lf 981884785264377910) (lf 10403111059) (lf 10403111059)) (node (lf 12685058205) (lf 639585916293333000) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 127550328553492) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3457327) (lf 945866977925742634) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736280084) (lf 7526983229984559317008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 1062924286098227208) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1107967979624415254) (lf 1990891) (lf 1990891)) (lf 3178861)) (node (node (lf 1044936280432255142) (lf 7379472335485979164702) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695823) (lf 7231871351402665394188) (lf 1695823) (lf 1695823)) (node (lf 16175177937) (lf 1107970178647736346) (lf 16175177937) (lf 16175177937)) (lf 878301993096364056))) (node (node (node (lf 95117487743115) (lf 918828892922937388) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 88521021145114) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 1044917583901540372) (lf 65426781003847) (lf 65426781003847)) (node (lf 3252619) (lf 1044926379994726438) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 954875282128011340) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 891787497707831304) (lf 516157) (lf 516157)) (node (lf 122060489244826) (lf 1098987168514752532) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522881) (lf 107760327360562) (lf 3522881) (lf 3522881))) (node (node (lf 105014032031895) (lf 6198817661073102192664) (lf 105014032031895) (lf 105014032031895)) (node (lf 114912455598217) (lf 8560181037701221892104) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 7453376400973216923670) (lf 136905372803241) (lf 136905372803241)) (lf 3473785)) (node (node (lf 103365905588364) (lf 7600869293167915466782) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609439694991) (lf 76974001635340) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407238955171892) (lf 1098962979661971482) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 734173611149213724))) (node (node (node (lf 1215997190170869775) (lf 918829992434565166) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639541) (lf 882796790993436705) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 107756703219732) (lf 135804116164807) (lf 135804116164807)) (node (lf 3277079) (lf 8560181054193896308774) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 1117009266760155220) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 9076473698983914684424) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 9002704744784033169430) (lf 6376087583) (lf 6376087583)) (node (lf 3490125) (lf 129750560243762) (lf 3490125) (lf 3490125))) (node (node (lf 1319071) (lf 6641539521041959993372) (lf 1319071) (lf 1319071)) (node (lf 1486246157188956235) (lf 8707502790911056789516) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925323) (lf 1062931983619686422) (lf 1925323) (lf 1925323)) (lf 878287698908119056)) (node (node (lf 855780697969049742) (lf 7896107275837910876200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436416017) (lf 891790796242714638) (lf 5436416017) (lf 5436416017)) (node (lf 16712130803) (lf 111055640805412) (lf 16712130803) (lf 16712130803)) (lf 1134996726765027356)))) (node (node (node (node (lf 565285) (lf 1134996726899245086) (lf 565285) (lf 565285)) (node (lf 16174686353) (lf 639588115115261964) (lf 16174686353) (lf 16174686353)) (node (lf 120410819158163) (lf 78068681310222) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641238745) (lf 1062957271447273508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 79724190736521) (lf 981891933230809140) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254808091) (lf 129753177604204) (lf 8254808091) (lf 8254808091)) (node (lf 5973286937) (lf 3355787284) (lf 5973286937) (lf 5973286937)) (node (lf 3326247) (lf 8187691050) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603019) (lf 5829873768000938803216) (lf 120407060603019) (lf 120407060603019)) (node (lf 47834058006599) (lf 7453232278088559411208) (lf 47834058006599) (lf 47834058006599)) (node (lf 761889) (lf 8707610882799672016918) (lf 761889) (lf 761889)) (lf 3473761)) (node (node (lf 22542605918217) (lf 8043744272225569259548) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323595) (lf 693631316616495116) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974447) (lf 891797393312661530) (lf 1974447) (lf 1974447)) (lf 878287699444989976))) (node (node (node (lf 9597722763) (lf 963877533915988008) (lf 9597722763) (lf 9597722763)) (node (lf 16376103093) (lf 107756703195156) (lf 16376103093) (lf 16376103093)) (node (lf 119311307530437) (lf 891790799732785166) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792886373586534460) (lf 1108000964973576228) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946361877) (lf 1135007172595253302) (lf 1946361877) (lf 1946361877)) (node (lf 16980091037) (lf 7305550239107557474312) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195851) (lf 8187691028) (lf 67626341195851) (lf 67626341195851)) (node (lf 3277107) (lf 115456908869674) (lf 3277107) (lf 3277107))) (node (node (lf 87971467575436) (lf 9297870661063897497616) (lf 87971467575436) (lf 87971467575436)) (node (lf 99135754527527676485877768) (lf 909801896485994504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 909809593067388950) (lf 1990819) (lf 1990819)) (lf 3441009)) (node (node (lf 1044936280432255112) (lf 7895981169550786134046) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 100948774286038799349235726) (lf 747674512145039372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16174948529) (lf 9002893898167406329882) (lf 16174948529) (lf 16174948529)) (lf 918841536568459288))) (node (node (node (lf 112711552868493) (lf 954870334929666092) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096552431766) (lf 88521021800474) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426780905495) (lf 84664811470868) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 882796790993535014) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834835) (lf 1117004868713644108) (lf 100615582834835) (lf 100615582834835)) (node (lf 499761) (lf 1098953083653881864) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 111058862293012) (lf 6241869901) (lf 6241869901)) (node (lf 3293511) (lf 1098987168514752562) (lf 3293511) (lf 3293511))) (node (node (lf 105014031999119) (lf 7526983234382605828120) (lf 105014031999119) (lf 105014031999119)) (node (lf 128107132035209) (lf 909801899707416584) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355549880488) (lf 9002902903167637831702) (lf 136355549880488) (lf 136355549880488)) (lf 3219847)) (node (node (lf 1062952877965025420) (lf 7379517371482252951582) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13893165199) (lf 8707754992490189996044) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 882796790993436708) (lf 139104933028021) (lf 139104933028021)) (lf 783715955829489692))) (node (node (node (lf 113809185431691) (lf 981880387217866798) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639145) (lf 129753177489450) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 127550328438804) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408153) (lf 909818392381833254) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462601) (lf 1117010366271782998) (lf 101715094462601) (lf 101715094462601)) (node (lf 1450145) (lf 747672307484622856) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 82466190950422) (lf 14967070935) (lf 14967070935)) (node (lf 3539279) (lf 8560181070686570725444) (lf 3539279) (lf 3539279))) (node (node (lf 1368227) (lf 7822131141761518780444) (lf 1368227) (lf 1368227)) (node (lf 8634058124478226456770) (lf 747674506507747340) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722466349) (lf 747682203089272858) (lf 62129722466349) (lf 62129722466349)) (lf 774708755769425936)) (node (node (lf 7583703087) (lf 8855256905078282829868) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 1098956382188765198) (lf 16174948559) (lf 16174948559)) (node (lf 16712130743) (lf 134148203560996) (lf 16712130743) (lf 16712130743)) (lf 878296495940796446))))))
set_option maxRecDepth 524288 in
private def p28888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109e1848426884b0c242124f1f8caa3c7a18ac30306290cbe182832e865b0c14196442b861210aa216c30908590dfe183837e870f0c1c1c3410b82f6042a082c17b0209041e0bd8106832f05fc0cb4381860e0e021c2c307070906660bf819882cb05dc0b2416982ee05a21b4c17d06d13f3e1818fce9f1f05ec8024f4385763e3a368c2eb0da21a8e3aa86a28daf0bac2928f430dad4136704904b803632ca824ce0b208f006c65a504589860de2821c33306451b3636682ea8d33092c34c504185d61b6436b473983424092396c155011d1ca601f809f00cd0cc618283308d7f02dc0aa8f5c86630f7c19846998a6a1ca4396875f0e721a6435f8191030a088a81fc56d0ade159c75c5023808a408a81ec45720793cfe1c78f3e8d6b1dbc35a503d89823d5a796c4591e5940ee05c8262a06b40d401c5039898a106281bc4d3070d1d3e39c874e8ec31ce43b05035833a3d8a819c4b908311b7e36f8192a06315b432b502f898a40a2816c6ad064d40ae05b815501e540a67a58418a04f00c404750259e8e0642811c155012940867af81928e631cc429a501f88a20c9a80ec5711e493c9e0f38f26a0370e24792501980e201cc4e745db8bb6150a0a2c52f056e051280bc21701610da6206821f01650d9e1b3852d06d1405615f86489f430fec7d05013880614ca2d8c6550b61404620580b0a01f07fc2d7500d8bc2191a805c17902894026159863ca00f1a3c33e466389c2194427b816f055218c408a82c50cc618f2802c0e505023fe2801c4a50a0e3e5a800c5550aae00e26dcc30d07de0e6a38ac1150c6208846dc4693829e132438a86929fff125406980f89ffb08ac1178cb09ff7010c1c04ff98952041a7fbc3a500860192339c6730db21ba27fac0bb1fc53f4e06184e91fa53fce3a286718e4619c27f6c20b07f20262337c4ef0cde3fb431f4ff1860a0d2418b4fef82e609ec25080f91fb218427f6c76b0d1b1c8c3464feb8b8a150a7f4c3490075198e3b681510cc61a4a7b3cf670b653f9e0b880fd0d1204da7e9c1731fa53f9605b8fe38082002a7f0c2eb01f61b44340c7550d013f7e073800a9fbb1b441754fb59f6a0baa7c8c17301fa027434087550cd91b263b786c8822305c408884f71f2204e27edc27b0c1a03f47ecc7590d0b1c8c3424fd7808e002a7eac0e5021119be159813a8cbf197c33747158cc61c5239dc73b0d1f1dbc3474fd381fa1a2409d474b8ebe1d2a7a2c4151e8a088a7e8c55d036d3f3e1ae83169e573cac29a4f7d82e23df2393c7270a693c9629a8f2506e91a2634487650cfd1d0632f87409f9b173412046e58eae1d0c37246a58cc61a927e5c0b700153f26024800a9f8f007c0d54fc584160fe42d947638eca1d8a7e1c5c70a853f0605d800a9ebb0114097469f8d3e3d741924fbf88f23eca7dec0bb008a002a7ddc50d0a653ee62ab862e83373e740cd4fb785d6183c7dac65d0da13ece182833086cb100c1b24fb19f2204ea7d7c04100cd3eb615b81408e431494390843c825705e40954fab85961d4a790c2fb05de3c821b2c31306c93ea61768238825714042994129825600040944fa786060ff42808f990a660dec255831a9f4b10242e14fa386260eca7d0c37b07c51b3e36782ea9e4f14d479381c29f330ff47cc85328337066c0da4f9f86060c627cec17f03693e6e0bf819a9f330d141f14f9787fa14ca28ec26d0a393e5615b82389937092464d4f938082018a7a1c6630e491d4e0ca825e8ceb3d0c33a465d8cba1d4a7c8c5250d121d9438d443b89ba10ea357c7650d5d10ee279843a84630b041184f8f82f201840a1443b8922104c292843b0e431c6c385c7650e15198633087210a493e3671784591c7d3e261588f889f17149c1f1414182f205027c4c4eb0b0207441cd86b10def1c8c37b4f878ebe19d27c2ce41098638ea118c2a304da08841758f8504611b163b286c49f0b1b143b286ce9f070a7c7474f818ab618ba513ca2706013dfe10a82b503ad1476156851c9efb04ec11b868b0d8f1d543634f7b853631ca7bcc2b50475147611082c10a3a08c2081c17b0205058e0bb81629eef328c7bac3bb06453dce20c8f559eaa19d27b8c571038504260bd81089edf0c0c2a14f6d8dda1c0a3a6cf230dd519963a6866486570c141954f6b8eca1a227b4c6550b623d9e17587410e861b4a7b2c303068e0caa386c76f0e191be63b786f88e6f1d7439b4f639e8e063a32dc7290a69147636286c70cb61974367868b05d6147409d4f5b8d3619de39c86768dbf3d6c19146ad8e2e1b7a32cc6590d593d8632c869e9ebf1a7c1938f5d8cb21b827adc6df0e2e1a727acc6db064d3d5e19384190db71b6c7aac75f0e011bb63a686ec8d2b196434a4f53860e0e9418d4f5188a21062383c7170e0d3d2e7a585349e9f17547a6c535082e3d2e39687058e721c127a4c3470ab93d1e29a86990ebe1ca27a2c7070e2e1b027a1c75f0d793d0639685349e7b3cf429a4f3f8ad23cd2792cf250dd93cf63968f3b8e721afa79cc3891e69195e32b83789e6f0de4377c7170ddd3cd61bb86578cae1bb2799c3271e521baa798c03f013e0242797c03f00153cb629a83271e571ca4794c75f0db51aa63a686a88caf195c395c72b0a693c9e3548f258e9a1caa791c75f0d313c860bf81f69e3f0fd4104854b0b61) (ReplayFast.packedGroup 6 0x5a28bdc211010a02c28bcc2cf0c9d0c6627f8533094a128c18c4f9786360e1418b84ab0a023e5a8bbc32d1f663db627f8f6ca2eb142c87c45d78c6e175a84ec4c121393b760f98f9a9d9f3b7419b8ece86f313041bc51738a02141c21651718a06193a368c6d1034d45be0d781969edb1294809437986f23db420c45fba1f617ec2a1516d868a14ca8b5c2cd01d2142c0b5516988b23d5a8b3c50b02c9459606e83270cf61b828b1c5070a65458601f809f0e5201948afc2bb028145762be8204a2b7129c3165159817211ec2e484289f030a347c051578182125407c515589de1d8c7b586af0c7a04e415081cea2a70384083515184ee17443064205840a16ba8a7c509059e180c32750fd874643f28a6c2bd0b1e19228a5c4b5051e042a8a4c21f0169451e25284b301dd451625a8106a287120c7d95141896a18ba89fc2b90c9144f61d78316a2770b4c89cc5b50b5144de2da8594847f0a741508c62847b08fc17a823ca247448c4fa47498e0e1d2289ac3b7064544ce1d28fcea263211c421857d104144be21b8f4ca25b266408789e6a25725cc08989c0a253027c01b512784f6128430785b10e821d5a7a8c72b0dda3d043828373076e3d447d951258b623fcc04d472d808a1cb2891c10f134919ce339833ea243197438d511f8092134c1c2511d8086002a88dc043074a0e0a88cc1d900c5445e22b8fdaa22b09347ff4727a01604922c1c7270b05444e0838036a223106c26a510f8ae6150a886c41b088d442e0bf8542a20f039c0b34fed876e3cc279bcfc51fe63fb22fad1070be91aae79b86aaa213130420c5029898240a22f8c5f1220f1d3c7a04f3d9e7a088a882c37b09a9440e185801f2191440604e801501f9425e2289096a1ff15d402183a7070543f62ba8382a1f70a0c31650f985a205a287bc3330ac143d6165828104c143ce10880b4a1e3116c20a50ef801e2bca876c073013543ae1288c08a1d3170c17b86449feb0c247fa4fbd86123ef2873c1670129439658c80131cbd438e2198c98a1c30e4c1c78bb6a1bf12bc08350dd8e5614d437686ad1fa5436e0a380dca1b30eec1ba50d788ae0c9286ac3ff0659434e39585350dda1c1c1ba8415076e114419550d18b52087c04850cf9cd2433600e8c8ea19711442fa4cd38036334a864d0c90026003c63b50c9960a007456650c787924222862c0111699430e0d7803aa17b42f403250c1879242fe1a5832c9fa70eec7e94269803e006c662426584d20bbc1324fd39fa60c8a85ec2bb03b142ee2288324a173110c7cf469389ee1a4a85bcaff001e31c285ac24b15d542ce008801b159d42c62b0855d215f0a3431550ad836618aa559c01b156542ae0d08aaea153006c65850a78036324a39bc59d0ab91c9e39b8726a14b09441258c08a147110c18d50a180262c1a84fc00f160940b61dd902ca13b0de484dcf6d082d42660078b10a12f1ab419250958036004456b5073849a41ca849c35d1f3d424600d8c8ca11f0a8c36b508d86923e7a845c27b0dad42261a1832ca10f0074638508584a2064a841c69105d542060f38192a0ff1bf438e4f2b9e560c9283ec38f1e4941ee7cf9079894614ca7becf7d1bc141de83a8aff0026377a83ac01f00222c6a839c22b044541c6130828101d917ce2f9854d032141be1c4842f06353f6e7ed85349e670eec7998374a0db0c5c18d8333085e0c94835c6db082941a60aa808ca0cf3e6c0cb815b20cb09fc13150638446032420a5061845a088a82fc4070165417615f900aa0b7115c22d8d04a0b3381482bc01d18e94156219843718ed414e71084351905414670b801d18f1413e22883b71f6540de0f98196a01f0104181800aa01318247ffc65b0e9617ca35bc6b70da53fbe0078b1c9fb71c1c20a4fcb808a3f2a7e9c37506663ec61c48316818f033406382230cea036a7d5c3051fc93df600d8c8e9b73006c645476f898610623b2c5af0e821c72349c16f0d251d7e0b88fb08cdf05c4337475d855a3df23aac6531fb5044627181108ea709fc7d5451d82e214723a1c49b1fa51cd602490368e671954807472f8ca63fba391c1731ffd1c5e2728db88e27194480446d984fe1d4a308c6530c21183e329860e8c17194c305413982e204e209bc171026d04d60b88134827705c409d409782ea025a306c6530c1902760ba809c813305d404c45ad8caa16b22d9c6550b6503f60b980fc81f305cc07c40fb82e603ea31dc6510c7518fe328863e8c7b194431e45af8caa16ba35dc6d90d751ace36c86b28dcf1c8c38946cb8e461b9a348c7230d211b0e36586c28cf71b2c33d46798e2e19e237ec7430df91bd63a186f48d6f1d0c35b470f8eaa1c3a371c7550dc51bc63b286f08e231dbc38847258ebe1cd238fc75d0e6514d639785348a4b1c94292471d8e3e149238dc71d0a491c6638d85248dab1c6429242eb8daa0baa369c6d305d5405e1818f2e829f05bc0a7415182de05420a6c16f0299026e0ba809a82a705bc0a94fa18a023e82808c17d202d40160be90109ff305ec7fc4ffb860e3fea7f6c1751fd93f1632a8fc486cb12ac1b24fa388063e8a7bcc2851ef102d60be80b4815f05f405740b382fa02ca18bc303062d02c60be80b0827f05e409f414382f2050a1c1c307070505ae0bb816a82cf05dc0b3431b86060c6a214c3090851)) (q (ReplayFast.packedGroup 6 0x4a40118a55003628da0a5c4c11e6903c62b38582807b09ec2508fb6804703c40bc8023022a05f40bb8113123e00f44c283f90caa05b417c81df0296463c3a2866109c219244c4414b8046045408981df01e205e40be8177123e00f44c283f90caa052c29782fd02da0be42a285150bda192454f898909c20aa42be87190e3644ac3b1865d0c76173431789870a9245444b88f7912ed145629582f30c9d09063b1863c83bf05e40bb817b12821254250898103be261a078c1790046044c08a817701e20aa41518989227e25da078c023022a044c0bb817909ea25f42d38975058605ec4a084f31302077c4c3827b0a2a05f448f803d130a0fe410586550a5e05b42988f6905d615142a386710d0a25e4194836b0042440201ec023022604540bb8179007a13d43ad403d8046045408989e5134a05dc0bc853105fe170c078898905521384328854502fa247c0bd8941029605b4330871b0ed61b8c31d824112f2009c1a0830b0c22261c8e6803d143918462e6817702f214bc2e7844f12fd09062e6817702f203c44c482fd05f218444c385d1048225da4f2c17702f605e44a0849f094225e43088986934b05dc0118115022605e40be891f07da1d6e2ce897c8c2314c417f85550b8503c617c8648804705dc8e880f1021e008c24a84a113de27cc0efc52b05e617f4327413382ee0b042f089e0804705dc078810f02fa24f415391d105fa05b417c8023136200941038279134a27c432a83f902660b044f085e113e615240ef8f91013a030433689dd0cba3f3430841df82ee05e417c82ff009601340ef912a826709e4103802505d61d6c3388132934b05f40bb893d02da16742cf89e90126273c1f69019058628448e5402382ee03c408791d100461916138827b13c227cc2f0c52b05e617fc32740238296008c14b8a80804703c4087817d02ee24f401181fd0416475a011c0f1021e292c0be8177127a0a9c8e8814b0a5e05b48208fdd05d61db4340867114a227944d289dd004627cc7c085cd0bbe474c31d89f4804703c40878177134a27748e8817d127a05b452582a71fba1a04175867114a2279454e89f120821db417c91990c8a178401189ec934b05b4078810f14960a9c7ee868123a203044d280fc8047030c01180fca33303c4153810f029605dc0bc91d313ea1c4c31d85d10afa17344ee8f7922552a7629882ff0ab2170a528c02707ee03f4099c1330139292e0bb86550ca627c48e689f2934b03c44d1c177021e47440be802312791d6e01282070e1f466407e40f185f205e4078864913491b26025809c81e305dc0bc8983058a474415480f1134609ec250852b05e6193c328817902fa24ac0b685ed0d921514307875b208207f410589910b3e2682364c5ed02962a7c328817902fa24ac0b6853105fe170c54e89a1041615242be9041131626343ad860d22a217347bc899281e314ac179864f02ee05e44c191d1029605ec2ff85fd132a03c40688a5084a71b343648252829714ac0bb817905e605ec327814b0bfe17f4078870f054247448e7810f133e265406b8a4aa39f05dc0bd80f113c227bc06a8a4a8e1f0be432482948c731c6c3878460852b05dc0bc829482970be4324817702f2052c14ac115022618c44c4414b8a560bcc32785ed05f2192429882ff0296170c4c7817d02ee05b414a829923a2043c4f989f5127a18e44f8498f82fa05b40bc817b134a268c495895113420a5414c86398ca209ec250820b07f241043ad87470c1a18dc2d7414b8a560bcc327817702f2151414f8295053218e40a587519346043c4f9414ba3a217b40be816d02f2194c13d84a10c1e1d443ab875b0d921d0482091d5239e476408784fd09f6052c495899b133e094c0fe85a70c06263a8ecc17d02ee24f48c781fd23af27c42cf89cea3ab05f40bb91d5021e24f48c783ed13e216744f451d582fa05e4495918f07da268453fc59d133518e615082f90c9205dc0bc91d3134a18e453f51d3821e13bc4fa51d182ee05e40bd8963021e25428e7c65304f61284890860ea39b14c417f85570b85472e04d865f0da5420e06882712106054a8e4c3a522360e148c38fa7062d446617f82f902f205f488c41dd83ba311a829d05520a529ee0b8817502de247c0178978943712bc0854a1794f6286c0d08a1694f7067c0d28a7aa38f03a42858166a38b00ec05951c380c2402a8e0c217016946fe2228532a37b0e8c1c251bb84ba3b728dcc32f07fa3eca8dbc2b5047146d615e820d03ad46ce1c283fb070d46c61a4832ea35f076c42b51ad8a22193a18ccf9f08060c628d5c30701761cd426985378a6e10b21c0c3a50701105e21a8416a35315dc1c351a7a1fa14041c251a5868e15828d1d043062d46860be817707a6023a8cfc6130bc9160e31b8582a33b04dc0a7868f0d0d466e07c91998d023f728bdc40122f5465e142827d0331465629b82b50572165a8c9c353065907765f6814918bd076e0ed82f703b9464601d8035094a102c299518f84160fe42d8448d8a7a178c2f382b9050a0c02244c48d0a4e12221c6c309060a1294242438b87160e3438d41bd84fe083c0ca81bca31b14440b5518b898a105a8c4c4ab09460cba806c2b92019461e02383d3070546168a78fb2a1ab3e9486a85c2a3071d8c35051818aee0f641c1517f88b210528bec2d50a22) (ReplayFast.packedGroup 6 0xb6e1fe831685af0bc417d825e85530fe404c8ff30ec90a5e12e8f9a852b0ae432341cf841a07da0dec17304ea1b3a0bbc1ff0b6104ce151826d0da504a610782cb032a07da05fc2fb05ee08e2035c27b0c1d008e0bb8179004615e4094806b0226045409980bf0a26145c27a897d037a2624154863d0ed21d040bc817d02ee247c2ce8765130906f60bb8179025201ac08a811300461f5c3ec81bc826705dc0bc8113022a1f5c3ec82f902660a5205fc17702f204a405f806b022605ec08a8941094205f448f8653004615e40b682e905ae0b0c4ba8329039e262431e876b0cc20fe42cf8984839f008c05f8653025201ac089811502ee05ec0bc894109420ba416b832907321acc14b82db02fa247c2bc816d05c61c743a083bd12f6073c1b2912a839f01440e743bd85c615e40bb817907790ca60bb81790fae1f6417c84e109be13744c4897b12fe161c2ed864685d305dc0bc8129017e01ac089817b022a2504250817d123e194c011857905d21d1c194912b054a080c1cc851b09c2137c4c4897b077b16242d7898487331db42bc817702da05e4292863d05c62622194c17902fa05dc48f816d065214941f983f912f616344c2432982ee05e41cc42e9817e04a4035811302ee05ec0bc8115128209ec0be891f0ca6008c0b6832922560ba41ccc4e109be26242c7897a85d304a40bc817700d604540b680bf0ca6044c0be891f02f6250413d832922561284011857905d226241b2c58b0eb62612194c2a504064102174c0bf025201ac089817702f605e408a894104f612840be891f0ca6008c2bc816d055218f4820876b0416080c330898522560fcc2c6897a85c705e40be8177123e0fcc1fc897b0b12261216fc0c3053303f421e870b0cfd02fe0358129022601ac0948299017e0bf4297806b13e218bc2a28129004605dc0bc811512e20b7c2da898485bf05dc0bd8179025201ac08a894102fa247c012820704f2008c2bc83f91f8a1d143a386710d4a027400b81aa817f04a403582990a5e27c405f8f8105fa14bc03589f10c5e151409480230af205f40bb817902f6045448f8941130a25e410583f91f8a127c01387450ce21b2c04e801906810a660bb8179022a261a05fc06b025214bc17e817702f204544c389f11f7101ae09480230a5e0bf40be817900d61fc43f7892b017e081c105898b13420a643a88fb90aae27bc316429980d602fc094817902fa24ac10589a10652081c4c581fd13220b8c0bb898302f6254417984a1053203ec06780d10db2265214cc06b017e28444f6817902fa24ac101898d004604a410589a10b1a266427583f305be0ba40bb89830af205b433f86810ec61c6c31e84fd0532266a194c17902fa24ac103898b02f6254417e82ff0042009c4cb8559037d0b66250827b1fc102fe05f817900d61fbc3f88023037b0be4099c9f30c8d02fe0bc817700d6260c0be892b037a266c05f806f0b4e264205fc06b02f206f44cd89ed0266139c4ce8177025213ac89685130552194405f8983058a05ec4a8817d125605b484189950bc21d4413d86d305d6197c348809b02a6008401380d3132e267c1948364837b05e403589ed0266139c4ce8177025213ac89685130552194405f8983058a05ec4a8817d125605b40389083132a17843a8827b0da6197c37e809b01320084013804b132e3e8c1b2836f063a0efa099c17900d627b41548651017e05dc4c182c502f625440be892b02da06f414c899b00e213f4841868702650a6629582f302f204a4035864f0bda1fbc3f8859d0b46263c2fb8542837b05e403582a90ca205dc4c182c502f62544011857902da18f43b6904104e209ec099ca4b132902fe0bc806b02fa24ac09483f907da29fc4d0406b8252008c2bc817723a2043c51b806b0c8a0b6414c81330ea212840de89ed23a61c4c3b38681073202fc07e4399934604a20dec12923a2043c51b806b0c8a04cc3a884a102ee05e416189cf0582278414b817d127a0a9c011857902da167c4d083f9037a44ac2c789e7009e13b435787450ce21bdc330809907320ef42d389e88d5f05f40bb893d07f21d920dec3f9009a073c35886af0ce21cf404e85b3004200942a281bd136101ae0be81770252043c49e802302f2195432889a113ea16242c589e700d6013c5074a3782fa05dc094810f127a07f410589cf0b3e2682322c1770252043c8e88645146d292e2f08750946f0a9c0b686d30d9e1d0451b8a4b0252043c0bb817d127a008c2bc85af134216742cf901913d1292e0b682a70d9e28dc36987410cbe05f40bb8129021e24f4011857902f20264026804f225644b42c68765134128de0be81770252043c49e82a7004615e40bc83f307f244b44d085890b1a27b4895804d22a9287610583f91ecd28460bc817d125604a40118203041626342c589a093e3008c094817702f2044c08a87d70fb227ca4d0c17702f2268408789f093e714ac179864f13df15cc7f547518ea204a24f6c12902ee05e48914993821e264a3a8c17702f21d422c1c043070904a60bb81790252160c52b49e58b9211dc21649a587b246a23b2c20b0b5d160e0bb81790252160c52c475b84160fe43b246878942422a308c57500860e9c1c2458382ee05e4094829d14bd14c638886868997138431884ca8a2b184c2ae41df8c26157a011c17902ee))) (q (q (ReplayFast.packedGroup 6 0x14960238524a45b05fc7ebc3071fad48ae0bf800aa4530f4c7d9519f80322eca2e2c5c5233d420612590809b8f358405b8dc6a44f16d42ae50f79e523c8c19190f7031d4896251860483df096c0f78f9aa447383c5d290ff1c1148861998a1098cf319c05b8c50a43f007c90ec01d190d45fe00e917ea4370584047521989863aea90bd2171e2615c475a52178ade15b4757431189860c447a65039898a3c4a7a5c457207215b47a5431186223cd290ac01d1949484e10d80b2a423481c819520f8ae215b469c520d8b6a158287bc19d21ed372e6b480b71b95482e13f8260a41300ec01b821b036d481e00e801f240b31cc14e8c86a40733f405b8d7e9ea317147a85201a4023adc2b68ebea40315bc2b88f18a3ff3c6c81f8ec49e3715bc2b88f1a931b130c84d898ca3fb0a7c7624f67803e00747b344638e1a118a73fc4c31cfd47ee7da860c98bf007c62f51f984ba02f28fbc249049a3a0a7a8c4491ea147d61158f3ca3e7339405d8c6ea3e3178c15c8238a3df0a7458a4acb959202dc5654f7b9a2202dc6c64f518c26179a62fcc5f06de00747bd4c5f803a317c63d838f0ad23d442608c86884310842a151ed87be464a8ccc29d1b31175e11685d69ef7000451c875b18f5317e62f801d1c1646646c4829b1bf1317e00e80bb18be3dec63a518587be461476e51eb8bd2178c144915a8eb715dc3ad51e985360a7c7014d8580363612716c22d1c59479e00e8c72a3cb00645c04cbd84a232f2372c60f0dca0cfa8f1c22d1e79478623b8330a3bf10e465351dd94760baa8edc3dd079614ca8ecc47d07ba3eca8ebc2f103b13d1e7a39080a3ab11f48e9c3db1f6527a61c389e9070947461a8832ea3970b2c0fb4525a30e0f4c29291caa39f0a7c75a51cd88d60cba8e5d177070d470e00d91c2a393007c627513b803a44ea8e3c01b189d45568aa80bb017233ca8e1ccb501723132661c01b198533be8e180bb017233ba8e1cd89016e34228decc4b0172329a8d6cd3501723af28d3c6550ca6153a379c10d01790a661a086e30de5089624d8225053146867ec80faa33302ec63e518d8cba01aa8bfc01f18e544d689a8f30a2db007400c8b7aa10f007c8435163803a31ea8abc01d18c12e2e00c801d171545566a080b71b61454e2878166a03f0edc80f514980362de28a2c015188d450600a8c74a27f005c00d8b82a27744b45d3513980362e02896c0172259287600f8a1c9deb08bc77a46db94221b6c8bf512d802a31da895c0151941448e5ed801d1719442e8858019222b0054667510b97ba00745c8510197460054639508b806a401401d5087803200745be5065886a41927bcc435086633a23b5c4351ef11b9e373876a971f08a45c75083886e45fa83ecf1f03521a943a3506b845608a46555065886632aa82fc4ab095e44a282bc50309ad410e7db8e049c43332c00d8e20a067007c82b5019803e421a7f0c01f003a320a7eec27d04713f362b5856f1c913ee600f8fb7803632ba52cc3b714b13d3e25c8f4e9f473ab46e0829b1dad3e5e00d8df29867196c7a68f29085e30ca7c8cf9b04fe065a7c0c09f00693de62198ce69ecf311c05b8c5e8dc31b8438489829eab3d546c14c6b854e1d0a62bcc57016e31aa7acc33516193d5605b8d0099a7065c7cd827f037d310e70681a31bb930ce821831498430d6c18a4c0798f2003c5834c0399a6389a5ffc01b19a12fde00f8cc295b3006c0088ad897eb003c6234a9f813e2a7a56dc01b15b52b160078b0a94bf004400f8a5e953f44a41ccc39900712a765048034950308441804a7f8022297e00d8ad494b307847984a5788b20c9a52ac0111591294622c8f5922fd292e00e8e1a946f0b440b34a1d803a311a508c4590649283e00f8a0e86530ca461047558eaa3084507c01b17e928260818107096600e2031c14100c527d628084d893e711e419749f1871e2b124f6c4ff09ad27a61e789dc93cf018c82f806893c307c47cd49dd874214ca4e9cf9b20ca065a4e7d15f00cd268e1a680369327182488a4977932625dc08989dc932704544c949a1870e46cc8b1496b9412274c069896a933714140b2496d9336276c068896c933f3024603829b1805267614081069337035c06a895c9333019415d8066932f0b440b54995842202ca4c7c98f17fe08a46194991827a0c020eac1d503a60c024c7c22b045e2fca4c6c4c306ed262e7aa80da8eb70f441c3917707051cd63ad873518851d6e219875a93070c9c1db9033070d120e241832e92f30dc47a64765898215b47a6475b88722fea3aac01f06511d46254832a8e7b006c5fb4735886610d45ff471382e6420a16fc49b05bd0b660b982d88e1705d450e403d82e600f236cc56920f904ce16081328da7010c8e4431986060c62367c34322d91ac67cb83828cdf0acc33746af82e61d5216dc3fb05b50aa610582a88d0f0e8c8d3466184ea455a2efc5df052901ae250806a837715d48de41b983760bec0dc438180860e02322c5732271178614091528bb715cc89d43758ae20dd22c7c3090e6916361468fb88ab30b348e3452f8576470a292c0472341146e16a91ac8a2f0b548c6451389623e0227ec28f228110f6206914887e70a3c8a243bf88ae41aa1dec4b908a210b21ccc28b020d0d9620080b0865300745f642e9860a442a171c5b50abd) (ReplayFast.packedGroup 6 0x18ec4ab8181062a29d231dc1291f961d4a2ccc2bb03ad08160ba816f02e60334488896d042e08441028958899308540eb411f85962a02066c0cd20ba047c01780cd0846132431d8f8f050205bc25781072016037c17b82bb102a26fc4e289b7008a02c47408365080e270c2cc89bb065626e42bd831f152918ee26480cd08463e3c140816f20160bb415d87fd0ffe26fc4e289bd023a29f44e084130c622a6a2d2c21703ad13261408f95023e00bc01680cd1f1e108c4b6816f0b4a27544ed81c1138e45ec4eb832b099116960b785a513660604532829d14e916960e083150b4a060453a45a582de26a44d389af22f60cac4d584c9863e28a40e38a6a862b05bc14e863114ca06043fc87fb023a26c208fc0cd1f1e0a04211896d02ea05bc010893b062a24c480582f705760afc15b893f023e12bc083816f02ea24cc49782cb0ef61de428f82e705ca0b8408e8fcb127a04a40fb8631125a06240c08965034e460c31e411f82de05d4499893f0ef61de4086851f05c224e42ea811d127a18c426486e70c75047608f811d0015132628f85190c62104c2644315819a25b40ba816f20160aec0e0892e819b108c1408f8f0b4a24d44b6817502de03343bc877b1fca28243a981c11261033621182811f1e169449a813d12da05b40b7809f005a00bc054805d06020b2c06681c1100503360b7896d139226b41408243019a26d425781071fca070440040cd82de10bc1868315145a19d44008fe5019919d60f3819714ed03360b9816f149a28fc54180cd0ce924d6020817502de24bc3fe87ff137e00bc02e8fe51fea002c4db89b9023a437c4e089bd062a2a622d2c42300823e3c140817502de018402d89370ef21dec49d8fe5020e12cc2578935062a2a4449c830d149a2a3422c832f1515108e2d2842302e605d40b7813f013e244404689cb0502037c3a98a08939705d40b787790ef6002a406c80b101a002a4e4c1c1139126d60e089cc935b07044e549658392072c51245a5884600fc09f442394a62594016915f12da04fc02a84230b4a0bb40a048158ffa1ffc00545a583c20704140816f0ffa1ffc00580df1e09108e4b2813f00ba02a402a8a53005e457c140816f02820bb415f82b70b4a1ff43ff89b5001607dc06f90df137a0c547b98423148d16960a08a5312ca00b409f805d01520154025802f0a460b9c0b782ed057e16944e589c9134e271c4e88181061e3e222d2c28103ee05fc2d284af020e037c0058317061211222d2cf8f065e05bc18a8f730846291c4f58815135a48ac06f91f90b4a06044ec45a594de416c539442382fe3e3c140830914fa48ac21185a50a853dce2f583f301be48ac29e85e894fb109c21285c9207525968af896d02de05d449781c1126204a44968141056e25944994a3594fa079c51a4a5382e605d40b7891114a60aec02d814294a705d40b78173122225b429182e705ca05b401089590382256c09482cb042207dc4ab818914a60c0415f82b712ce25740c081a70d461cfc8ae8f7294a705bc0b9895912da09f44ae89658302294c14d8a648d67016c80841d192da05cc0b781d1040b07044ad41d192da08140ba816f02e62444108917b009601740e8895e840b05d40b781731222100417b82bb057e0adc058895912ce257402e81c112be256c2c081290b42255c2cc8f8483a3148c17382e102e605b40b78129059607dc2d089570602465c4b2895d0afe08140c087470d6607427e0c09f1f81435e166811b0a0a3f7c0b34fd5806a09fc51e4fc1859a3f7c0b14f85830229c27b9c59f12c93c160cb825e9d03103493f4a99861a104c5464a9186123f02523ca47151a291421c8a98948f291c51f84371521291e2198435148d39fe0c08d96947b0aec1808215042e00d24b6c96d1479298e15b900a92db006c531474b850225b22f9c74b1e463ca422b824b0be6435a73ec25d033119d6111867501b125b62548fd492d725b44b54e3386aa15826e0c5030a6536ee6dd8dc1098613147834dc19e16131c7824dbb9b8236f42608dba9b2f365c6c68d890982361a6cbcf85098e13147194d959b2a3a146cb84c71cf9365673f84c50982365273fce7f1b310dee1bd84d89ce33dcc06e4c93992639b473884371919324e74090e319253a0621c84351d01454e046915301214a06805812ca4ff087c058527d8596084c180527b8962189a93cc5b524ef16542c882bd0c8d268625189a0a4eb128c27f8532a4e710041965263a4c63e7a938c8e1235e15f446e526f8ac649b62ae821d1f3949ae31184b501de03b4934c2cd04c1499e8d98fbb070d49962f28605056e3f72931c31b1eda10aa930c29f1cb9497e281842ca4bb09fc0da525b850a0a242b152599116224c18f8898a4af05fc92acddb24a7006c6445251803e3942927c3a5062d477e21991dea3cb00748f24afd853a2bf27f0c56b1e8d054680381508e270b2438949e9808627a216fc4e905bd1c2e32a870a9c433f84710431986320c6a337c6510cdd3c6e2b58f1aa25b0064896524d82fe3fd2343c3eb02ed15d62ba8686a497027c01c475189661d42924c2870475491e2688386a48b0a7473d5243803a2dfa920c22919b148fe0018542a47b0f447d9523b853637da91cc29b053e2ce291bc1af033148d6021875aa4670a7c6765231803a28e2917c4b92351)) (q (ReplayFast.packedGroup 6 0x437c4bf811906820c2c186897b07e6261c1da85790b1226242e7863e8233037c36587590231047608b86fb00aa05c40b7805700ee29ec03685230a3203341e1411782de05c402a802100ae01dc53d8175123e00b44b880a3130a148c29082e50cba1b8c08e897d022e17b42ff89870a9a183a08ec6a302e205bc3eb87d902ea247c17382e500fe002c06f80e7035204740c485ed04c9039e3eb87d90a8a1534073411d8cba05c40b7852105ca046630783f3130d045e066833f0a8a15344c384b521f50336140831f130203947fc40a38a46148417382e50a9604640d585b10e8a1b2c00f834080ef015c02a896d02e205d40b7802100ee033448f8a7b005a3a044b889850a96028c4be836522f6085c4ba8973022e0466351873f1e3d045e17382e5035206ac0f381c7143d028e2a5816f02e2148c29082e705ca3c7c16782810e8a1d1c36586a5067e06a418f818913020394301826680ef015c03b80a3059a0384287816a814701dc02b805502e205d40b7891f0fb229ec3eb802d12e2028c2a2854b0a9a2614073c987096a166c2fd40a382e201540b7805702ea247c0168971015200bc53d8077076e25b401080e70312472c4ba81e7146615842da8a350ad6028c5168fcf249e0e247928a3081470b9c17280a30d463f1a051c17102de148c39f81770145039e0b8816f12e20b9c17281a90d461cfc0b8816f12e23c7c051c59d130901de03b817102de015402b80a31f1e260206cc5450a9a261c300915a80ef11447d9805700aa05c40b780cd14f625f418f8a2f12da015c0ba805502de05c448f802d01ce1f5c3ec824300ee199c33b80d91fca296c14d8a8681b305cc0b780d9149d039e0f081e7032e29e2066c05701470b34070820502d5015e02a817302e205bc4a080a30a2e0154051817102e605bc4a0916b129e0b343ce8175121e1e7c073800b019a250c10b805701620d948028529080e2534195894902d2252c18f804902462a4c1b88950819b05cc0b8805512da028c0ba890f022e102c08c80b10422033208cc17102e605d402a890f0f3a1e7c0b7894101ce25b4051800b059a3f9402c804302d2252c282850f12a225341b88a5d05362a2208bc17302e201544b680a3007604a4066c1c11289028e0b8817300aa1e740ba890f02de25043cf807b1fbe05c40b9805502ea243c0b78941010225144b680a30382250a051c17102e605d402a890f013e028c17a8162814705c40b9805502de25041668175121e028c0b68301056a251c15e895500f6027c3ce879f0a42147c17082630bda076c0058579019a059c09089510c6218f43b3865d22a217fc4a940cd82e205cc0b785111281015606680550232045c09f4119823a015406682cd12da05cc0b6811904fa0adc18081a7042e18ec0a141a792da033416682b702da09f4180811d02e605d451e8035041e108a08cc11d00aa03344b6851f05ce0b94170817302ea00840d68675031205fc2f082bf02321b9c2cc8773123224542118913123a2594043818121ae069c48d86a10c6209022ccc59902311b9e08c8675035a0474066896d02e605d40ca86e7084504662f082f7035a047402a80cd059a25b40b981750ef604a408c477b823a015484546758cea06b408e80cd12da05cc0ba85990ee61dc42118087001516660d6811d019a16644b646e780f6074233ac1ad023a015406682cd12da05cc0ba85e105ee472c08cc423016214a40b4811903a1178606685e1035a047402a82cd12da05cc0b68143060218ee08c81d10422083c01a45e1835a047402a80cd12da0bec13f908b006a1666040807b02e607460e883150015108e48b81c1122906b608e8055019a0b340b682bb147a058e17d81d6823b0334166816d0502038412f811d05760c040d6820d1e09047606682cd0502038408e859900aa097c08c816d02c605d421187812455108e02a905d12da0154066811d0b32108c08c85e1059a0a0407082570015178618385390606164c2cb84050765166602a813e8847259453881c7145509560408f0482c700b40708281059a058c08f8f0482c7038414082cd05ee3c142f080810a5a02c202ac0cd059a05b402a828101c2095c12a809f015226440b1425782fe097a12ac0cd00aa04740708281059a25b40b6817504aa059c0b5813d1e5e0c045048215041e1e040e0878484ab033402a820581c2149c4ce411d81c20b3408b85e10a4e059a02ac0cd059a05cc0ba8055013e00fc3b980350ee2002c073811702ce143c3a98f3080ab0334166896d02e605b408e805b00aa02a402e8255060204f415f816302d2039c282850f1ff6095c7e0922b0f52472c102425782e614e43df87cd0f561f543e185970b020dc454b425592da033408e80a900aa016c8b582cd02e609f413f8423022e16640058ff5060a1f243d587a70f6607440c081f714d629bc12b825508b2416c68745999e420c52211c0a9059a25b40b9816304aa472c0e88fc1062b1ea4102c1c10f5907463d581c10f5d047606682cd12da05cc0b681751faa00d448a81290382245a066c173019a05bc0ba8911040a01744af805b12b2027c211813d0f461e844b6816d023a258c0e081d112b625847fd811f06e209f45218a8912ba08a4536420582de05cc06687a30f42108c4b682050b32256480582bf056e259c4ae81c112b6) (ReplayFast.packedGroup 6 0x1fac0c580c112c9258e00380ef02fe258c3ef87e30fc21fb43ce818b126a259606a8c4892c713a416f89618f621ea449a81810eb9257e41c87a505be1f6a4aec50b01d612224adc5d90c8d17e61828fb30a1617e491f80948bf317642fc927a92b308740bf84a905160b742dd81b692af05fc90542778ba609dc306495585360a746ec49539df60a846db493b9276343a4a6c53f000e25324a8c23d24b1253e459831f114d253625584a50851252e197832d0a0e25261e482dc928f0ebc18d4945800e05fc07690f501e5250e68789418036316a49fc53f000e10a427f842a927b14fc00384711f661404216493b803e354a49cc17f0042009c012888b104e156c0dc443b88262a3c21d493782fe06e4001802d051604040db82dd042a0fec0334935819603243ce493388020192498c90d11f2174c452492f8a7e08f414391f082d3100c1b18169076124b620184050ab924ae0bf81b909660a2c936492982fe31c463b8acd18fe0cec0d1882e8a57210c4228547105d0dde10a8f9c82d3100c16e853b079e14ac1bb8fb281b303640b44927800e000c0ae8124924b383c723822d1901248e0038003025a365a490cc8103962df248fc117123524768298e1b1c7a10e463e491b9c2a47a46c64919803631ba48bc579039a0e4c8d74915803e3a3a489d1df1d4a10dc6504911a0ca3aa2487cc6d045236d2461c021037122be4578229045e3bc2457cce7045632da40ac2bd0b1608640ec480399923de467047ff8ffe08a477a47ff997208ac67447fb997e08ac67647d985360a7463747d589ea0f061f3837107811f368e5887e8f93486475f47c39b4213046d147bf9da20e4477347af8f462f5c14d8b9e8f470a8414e8b9a8f3f1e7c0e48bc3071e2f1a3cfcba7071e2eaa3b3c7810ece39223c2c77317c91e065f48bd3053a2f2a333c6671b451dee3f5830d0fcd1dde0198f9c809f013402788568ee71dcc0e38eb907223a9a3b9ce1f072238d23b3c1c71d891d6e3fb85810fcd1d660bf82cf04bd1cbe0bf81b910421ea4435885d0a7e21342f385d301921b3c64181a519cd1bfe5918b6704962d0a374c20b01351b9e0aa80ec8da709240c98f5b01b91af635e870120c51b3e3678b03162208b456646cf8d9e2d1c1178ad28d9f08ac1148ade8d772d94586822b16851ac61fd8355062d1aae283831707f60c02350c9f508591a7e2e38443004519d626086568ce73c6c81f91ff0ad23aea333cdd1053a36c20e8c66703a20704397886a8ccf1eb439788828cbb22b4457800a8c7b0d3493989a28c770eec1954023804610a2307cf5f031d180e46088c30a85008e0119262823f008c08f45fb804641e22f0c02324f9166e01189a08b33008c9334575804637022acc02324e914ce01191da8a57008c4f4452380462772290c0232469147e011875a83ab008c0ea4519804646fa246c02322ed108e01186d28787008c2464379804646421bbc0231ed90c66011831886cb008c367434180461ac2180c02320f50bfe011901285fb008c80142f980463e9a179c0231f750b960118f9885bb008c299411980460c0206fd2372186037c08c42b5808e2692133c05f2381069e023857482fb03b4140810a82f70d244f9417989820dda0b8c78903161e0a011c17d056a05c40bc8ff7034e0ebc01180012231008e0bd82b502e205e40be8ff70606008c915417b84ce05c417e817d05fe05ec01a82e5036d0ad615a801705b90ad617e82f905fe0bcc15a8a26834f05f40bc81a6867f011c8c0432b8ada0de2173c3b70b1d0536803814c85cb05f40bd835d006d0b8634f819285bb006c51042b5802a28e2133c2671426006c50a42678022003c51c425587460c5a120c3471f3d08161c981cb01e107ae0f38f62835b06b450680d313bd06b606a80d113c5069e03280238082008a0bbc6ab038505c60b88176804714ac26c802282ef29a400d8a4082e3007c918416d85163fe20b1c047012904fe2568428824712a42578428823312bc4ce41178542039e14e8d8281b30b340778164814703bc0b340898c0a193a043c26d044208d203fc317089101ee24e80290a9a19cc04d407780ee370c81c8f0e80ef01dc78b84c71b8901de26184c11b91015e1838fc880ab015c140807f059a038412f805700fe0384166807705020154016825480ab015c03f80e10502282402a805700fe0384140817502e20b3412b8077014601ec00590df124e0654048850f02ce3ef40908f8f125624a42098a45003629ba03dc18900ae01fc07082cd00ee01b414080550a460b9c16e851902e205d40438089008a01ec4908f05124a1564494803312460c7c1e181eb0d761bfa051c777005a02040cb407f80ee015c02a817102ea05bc48f87d90fae00b403f807d001640dc05140cd863e0cfa051c0df05960a0412f407f82e201540b7805702ea247c016897100ee027c3eb8a7b0fb201b44b685230a420b9c1728519004225d40518985022e1bec06c81190bda039c81b80cd12fa01fc00580df04c9039e3eb87d900da0a0419f86e90d4a06a40c483c312fa01fc00580df04ce0bb42d281c112e5036614080d901ce26044be811d863e0f0a08cc1170ece05bc0b880550042015c03b8a7b02ea247c04f80a5005a25c405189850fae1f6414085230a42147c17282e1023a25f403f800b01be)))) (q (q (q (ReplayFast.packedGroup 6 0xb720d6c62305be101c16e851103591666124824b18b5099e415802b114d06b60b4862305be101c31082fb051e0a0c30b80b50e323ecc1b5800701de0a24146826700ba1b4402582dd0b9a000c29d826b11c6140c2cc812712be06b47cf85dd046a1d7444e925900ed1d7627780c114aa1d720d6c8e31f6611240d647198a120b72368c2dd000614ec3d887a50f52060427184ff070e248c3e544e38f821ed40038fb301de1f1c1b587b9063e38bc682824d1c0d0b7e0b486170c42188c2e68007051a0a24141828f04d60bd42718317065a01fc38c892901de0b7c3da87b10f721ef43e287c70f820c3418f86d11a96092476449298a16121216fc32d062e001c07782df10c224063f9888a90c32394483802b15ae006c58342df865a0c5c92c87f305be1fb4805805b1202207c43089079056035441e486180560604494801d1609207e42d831f10c11fce0bf88a7105e232c46380d50462032440f89288e330cb418b800701d6122438c900b00b61fcc47181ad835a4964480882f118e214c064818112512406483831f106e240442d4907907a2184480c02b03022b920d6c48911c623940d648e3920222cc06888168fe7001c075832d062e1ed43dc87bd0f8a1f1c3e087a1061a0c7c06b8d4a8e330cb400380eb09121a2c196800701d6122418b88e3035a23944b589010fe61c62480c0d301aa2022472cd4b1ab60cec57741ad891205fc0d6882f119608c4682819f15dd238e1968489062e05fc92c87ed0fd60b7c49481ad105e232c118881f833e2b223fbc22118990b7e3f9831f106e235416f88e28fe720f447788d905bf00ac18682de8fdb1f943f6831f0fd11fae06480c10fd51dee9088cc08e330c5c3f2877b0fd624d4660468b8f6a1ec43de87c50f8e1e843ce84e5126a0b2406b82a7021e4672271c1690c42188c20583f185ba0dac2848fb287bb22743318804846b22fc45287d3120e207c3fb84e305920344153810f018246720b4c6170c42188c2e6800702fe0a341448283051e09ac17a82fb004200d401d840b05ba13c40b485dd046a0f741b1830b0626110c4ae80ef0a1a1a2c1f889010fa6211c06a8495046203ec0c5867d110a1a3c790808100da207c164815287e300ec01a82f505f60abc38c83f10f7a1f0427583e70ec61fcc31f839b0dea1da23f9c5790af616047d281d912d11d8e02581d720161ea4029879c8e330bd417d88e511b213ac1f387190c7e1da437a839b0096075c805886100a61fb238cc2f505f615e42bd85811f4a076450243f182e600840bf826b05ea0bec06a8495046203ec33f86810ec60fc427584ef10661f9c0c5900b10ee027c79043f18ca21c6c31f85791f4a0fc446a83eb11b90fc61f383f111d11a2e3da88ab117e22cc456817309d60f9c32882af092a1c643b1863f0af215ec2c08fa503b227fa1eec03b006a102c16e893d1fd2112211bc82b0bf239fc45b4235807600d420582dd04d6209c452823506c614248e942358ca21ec40b9888709e20084003817f06260d24221888f12ba13ac077889901aa125407d868104621c6c0c583e707e221bc44985a1114108c668b8d2308ae346a0dec2dd06c624f422441698c460a3c146803b006a102c16e80210c2e18842e68289050609ac49f8169063608c404f8f21037a1a2c11a83dd006a00843f987b5046e20aa3f9c6d10e860324666824b195d1d0e3d2818b0f591b460bf8ddf191a08a472f468b80961734274851d01960ab409d87430d161ed436380868a3b31ac3d84235806a173411a83dd910e21bc41387e10316016c92b81c1109908d601a802102fe0f7441587a510461f6c0b9849b01920b1c02d80fd104219fc34282ab03f21b1417582351476092c52443dd82fe08dc3da879d0f5a062c02d87a9030231c421a8de4846f05fc0b9849b019203f433f86850d8a08dc155851d0bf2062c645822718e108de0bf8237030214740fd83dd0bf3213c02d87e28a3b212402d87de87bb062c16391dc837b012c01a802102fe22c444a88390f8a235c43d817303f6062c16381bd0fd6016c42e81810556298436841bd855a0304276813b14763dac0de42318c420a3c146803b006a102c31182830512185c0b4831b06c60b7449f853f0bd200842e6853b04d60bd417d900503ae402c8c383dd0bf23ecc493808109fe08c44af851d112a217441c87f311e5257e3ee87e10fb61fbc3f9c1811245147601084e9054e14743d889770936030c7f3451d854e008449a851d0032258228ec4e90f4a1fe4420849b022a3f9a118c31b12be36ec45b8865113a236c47987ef0402060402989350a3905a6003803b006a102c16e893f0042173413582f505f605a480281d7201608c4185834912be257407787f311de22c444a885d0f8a1fac06a80c10302311a3f9c00701de1fcc16f87e30fba1f843f68181126a035462347f38f621ea43e389350302321482d8c7c846314ec1b18525076505a629f85e9007600d420582dd00421734135804b00be017404f8f2112c605a42c4823110721e9441388210fb60aac3a1423192ca25843ef87e30fba1f843f9879d03fe060449a823092c313a4153874312c1259643d88b1112a217447a87c50fd607fc0608181046319540b9823092c7001c49f803b004205fc185834912be2574077896310f622c444a87c511de) (ReplayFast.packedGroup 6 0x10041fe84eb8efa0fc6013882e879320cc421877d000614ec03388210b2a01442bf8ab086db09341248b28858f05fc1638af283fb05fc0fe86ff058f2b940d08ae683fb05fc157809919fa05a60d28d1c8133067c1b64087810e05a430b86210c460a341448283051e09ac0fe82f308020ff41ff8099058e06b444588a10792221a163c623010e0ff44a582c68793152c37f42c78c4205a4135828f05060a2414686230c2e021c0fe82c70133021c1fd840107ca0a3c04c87bc858f185c04383fd07f60c5c20081690c420a0c0d683f11252229a0fec82b0f4a209c0b982f30b4e10041fe83c907fe0fec411877d105e210c18b82c703fa127c01386d10caa1bfc4b98229044e1c3a0dec2ef0c9d021e043861705de06f2271c22104cd0eb6110878886db068c1258e42855f310c0cf81a51cc506f6278864e810f05a430b86210c460a341448283051e0bd417d8087037a1ed43d887a50ee21f041f680990f7a0abc3d481d903ae0ebc1d6836d07e2126e01487b8855f0a3414781bd0f4a0a243d880870f821dc41f680990f7a0a0c3da81690c2e188431182af07e3258c33f42af830200a43dc84030e32138a155cc71034631fa04cc28f0ee20a343d282890f620a0c3da81690c421734001826b05ea0bec1c480990bba1f143b182ab0f52019c0c0900b126a2df2155c17f03b220542bc87cf04420b04151867f0e16069462140998ee2081c0ba826b05ea0bec3e98651055e13ac15587a903b2075c2bc804b0c7e1da43b6865f20820264163806d1e421eb2155c389000614ec0e2818100a216040338597175906f604381690c2e188431185cd02fe0a34144828305ea0bec36281bd1056209c41b877d07da19bc0eb882105560fc441980510936177442386630b022eec5e9824b17cd126e41388392016126c06484e50fb6288c3af466f851a06f441b80870efa0fb436281690c42188c33783f1106519be025828d0efa0a244138283105605cc0b486210c461734001826b05ea0bec1c4806703b2198c2ee88151072210c24d84e50caa082c33746638af20e2429d85910fae211a0dec1bd0d8a021c0b486210c461734001853b05120a0c13582f505f600943c487870f1e198c02583f10f1a019c1f381d90af21b242ee879b0b221f5e15784eb081218fc1b6876906161bd41cd46c98f0e05cc29f85e90f22205424d84e50f2e1954104866f8582423a1f8c40307e1198e3c3817f03ae1dfc0c08221188506f63628087037917ce0d08b0886270dc426541bd82d2185c3108623051a0a24141826b05ea0bec0de85dd062620ac413883912c6032456943138cfe0c4c4b186631162032456e81a115990c4e33f817f110e1e1c4498975112a0fb41038b29159e126c12680c301f61f84341900b0cbe1b220dec5cd0a7e05fc001853b0bd20c4c22181bd080610241c1859103b2019c80585f30cfe19bc4ba888f163e4384592466f92c622ac3c488bf0fc622ec02780c10af619ba2f9c53b0b22209c4238833108620843ed857b0ee61f5a189c42f000614ec2248313070617cc4158827106e20cc4b18b2d16822cfc2b8897892c7198c125896b1625198e0bf8aff04522b3a2f9c44902fe19fc331836b0be614a45948b1d15fe2b3c59084850452115c44c46638cfe001c0018fb32112156416e850b025e198a362c08702d2185c310828d05120a0c19686c51f3e42e4217897b114e20bc0d689630dfe17cc4bec1a1160525ee4bd802b004e1df24bdc32d12c617cc5968b49167a2d0488b856f169517ce4ba85f312d608a441581a115b917ce5668b0716262c34585824b08ae17cc35e4975910e209c37f824b03422c4a4b1c32d02fe495c5948b1d1642445c2b78b2a8d8b0cb404381690c2e18840bf828d05120a0c3628963125220ac3be80270da21bfc4b9822912d62b3a4b9cb3b066a2cf24b5c22904962b8237fc17f0dfd258e0bf8887104e06b41ee86d112c225ac591496183422c6c19a8b1c925305fc0d683dd0da208a456e875d83422b3a368cb071eb22c12362c1690c420a341448283114e20bc44581ad044219fe4948b028cc725a491c892303422bea28ec837105e0c7c41e41ad804a00ac3c5408782d21884311828d05120a0c14781ad0da20cb485c80870f721ed43d887a504420f764b189651251021e311862102d206b4368832d0c2e173429f8007051a0a24141828f04d60bd417d8961038a07640eb805b21fe012c02f83dd0bba24fc214842b09161364067810d0a3a1fac33180f90cfe3dac36281350bf20a8c0434135855a04d2331c49b093e231a28ec82711161f8444a802b0a390f762bc86d121720cb42e6853f000e14ec2f48591081a0da416e806d07ba156428280ef11c6198c3ae888b24b221823aec75d01821fdc45f4663865a1f943f6886087bb14fc003842d0a1608d41ee86630faf030433746638fde198c3eb4961835a188c31081690da242e41968617051a0a24141896092e33c842d4496192c2221c413888b0056248c4948969034225ae1258b6692d305fc92b829d165524a60bf892892c32584415882f0442259e4b28b3b167a0cd45a149659d9e0ce419d8ec892c72c0c70383391c1925860bf896104ce00ac11088530302310a4b0c17f12460604427822112532c640d08b4292472c048f78b028da3102c1b582df927a)) (q (ReplayFast.packedGroup 6 0xa34144813b00be04462d590b515ed017e17d86c502e20a3c1418289051a021c09982370c4a186c09d80b3016a0b742a2826b05ea1ed444388ad1176017c0408110827742c416e874309e2151429f8007000614ec13582f505f60d742d48f210a12140c288806d013e10b41c3864703ae111c1d9812f0282257c3458235054e238c32881ab0276221c45b88ab0e1e0dc445641ab84120804434413b8e761c4c40e405f910e22ec43882090d0e1d143a3868d0d4a06ac0c0884f03ae017c02585f911560ab406084ed027506a62a282370266021c0bf828d05120a0c147826b06a6221c45682530076155445d820907d606a4351873f0b610d4e0b886c50c4a0b7430d8237010e001c1468283051e0bec313803b06ba0d4c3b4895d089e24fa3b4c2dd0a2214fc003817f000614ec2818387085a111c0978d95192623ca3b1c53b0b511d0e00380eb0a1603ba313c00702fe02cc58c836d15ce058407541718d8a189416e861b046e04cc043817f00060a341448283051e00d40b88b1904a6221c3b1836d1e42486c57341718d8a189416e870b02e116ae0bf836d04a22d220b8c13305063c840b8828302663c842d5828f051a00d411b80870512189c443887100e62b1c55b822b1575189e36787628b5722b40c5887889c71d0c3da42378d8a04cc043828f0042138c16e82370b561dc401487b906d61554313870b8006144404746278a7625c22d5c6c509c60b7411b80210266021c141828f035a0dac30d8509004a1e2429f800702fe000c7d980ef0f2603542818511085a023c1188f2103161c2a1b5c62706d611f47d944e38b56008409980870a7e001c1468283051e187425384b1095a18947d980ef1f3e10a404c802b0fe502660bf82af0f6a1f1404c8c92846f0bec3628021016616ac099817f051a0a0c147826b09c608dc3da87c107d61e6c3d0816f0412088416082a3055e15147b4423785f61b1401080b309c602d42d585110223142409982090caa149c278806d0096021c29f8007000614ec146828304d6140c3258387085a189c097854505461cec45688b3101222dc11b83eb092a044239dc1730caa1c4c40883eb05823da2271c2fb0d8a008405985ab0266021c0bf828d05060a3c39d82af0ed2138c11087b48e770bec362802101660a3c39d876d0f9d1e6e29f800702fe000c29d850b02ba14140408387085a1f2c3a18d948e77186c17d86c5004202cc2d58133010e0a0c147873b0edb000c288859f01291cee29f800702fe22ec2848fb301de23f406a86210a0610b4118819f049634022d5c0210d8a04cc043828905060a3c17d87b1127200ac3c3888b016612c416e87690a8a16ac2aa88a08b5713c444987b1110e14ec2d5820907d6142444c80d50b5201b404088050b620b2439d81528ed312c431391d906d51b160998289051e1da436287b1127200ac3c3840b11151da6147828d0e3214b40998087000614ec14486ff11261da4196888b0eda103420388a10ac20e0c18b888f0a962d3c5ab8b5b061a49641b88895221a22723b6c28f05120a3438c86ff0ed2222c141888707ca04cc3c38763040e3c84036809b0ce21d1478f859f11411da61478289051a1c6437f87b10506221c29683e50266021c003840b08121e1c45082070ec61c6c2a286270bfa03bc44c80d5058d1d8e3c3889302fe000c4378091031601cc55c471b9e4201b48924719806a102c01d46c580061c6c79087630816023c362861b0a351b161478283051a04cc362817f0e311d8e1478283051a04cc362817f0e321d062dd85608e370a3c141828d02661b140bf84bd0e330884157470b8f5a00943c146c58f6a099c012840b0f11198e45d8f370f1112f629d85bb0b51094e58c8b2704562bfa099c087051a0a24141828f104e1b14331862702660a3438588370d8a021c331862704a60a3c3d281730512209c141882b000e000c29d826b05ba13c438a8555108619541f5850901de20f4483849501f619f4340868f0e36140c288838710821fe438784bd0592053a38ac03b0d9d1c2e33186c5051a021c38582f28cc7094c144828d104e021c141828f094e12c401d86628e1714b41fe83ff0ac2189a362c61d05120a3441382831056021c0038003051e0bd4362870b0076102c16e85030a22191c42087f9108e04bc38a470f9ace341c1158d3e8e17094c144828d104e1bfe04386ce8d8b0a341298289104e021c14780350d9d19be3be8035106e1e944158007000603ac3fc808f01a201c455a46638f4a001c077890715ca2bac1158af484a70a3414787a502e60a244138283105609ac33786630bda186c362840b08121df4421820b0caa17f4483822105820a8c12946c58f4a165c415832d105e009c3be8407062e08844b24663851a0a3c33786630512209c14180870c4e04ce2a287a502e620ac2dd884321621954205877d0416463c3a081328cdf198c144828d104e0a3c3d282831056021c29f800702fe0b74179866f0d8a3ecc077883d120e1884281842d0462092c364cd3d08ae3502362c6630e3119be146866305e6008430d85fd106e0b7429f8007000614ec7d9883d06d6140c288882f070e2104216831f025e01da331c021051a0a3c3d280070506129c25884ad0c4a03bc483882f065e3e7c430863f866e0ce46a746219a8e343c1158d788b2f) (ReplayFast.packedGroup 6 0x59e00480ef000a43a42c585890a4e01a43238309060e0bb426a8005001204b41848303060a059c313863912ee1c3c11f85d920d623c474884591d291c3e1848303060e1c3c9078907189e0c444da4907845208bc6a2423f860608fc114822f003a3b4a11fc23f0ff518e631c801716f516162ef8584900716241d845858b0a05fc02f89c7102a200c48384a7095a12d425887b10f521e941978f9f0f7200ec4dc490780be2402401c05f100624060d4862c900705fc02f89c7102a001c25384ad0962240441388391006032430a926b04ca241c3fb882a920303d4258803b095a3e7c253832f02fe2404463885d112a26e60c0833a920303d4258803b095a3e7c253832f000e14fc214805f02fe26e4314926b04ca27240158900939305fc132875d0cfe0b1c064836d110d26e607a84b1007612b47cf80070a7e129c214817f0bfe185407789b71372324c1638887049219fa4dccf9f02fe00ac33088c690073e7c003853f085220544108827107220bc48e85d9019207244dc88030b1220ca337c0c101862252275c0f509d619ba4e3c21d036d27162e186410231270e2cc8c4c867726fc368833b066e38a24e0c1fb004a43b24dfcb051c3a068c6ef475d95ba1d7456642e9954e2abc55581a1066a2aa41748aac89db0fbc27284ec937b12d4147862c92270a340db49119bbe379c19a8de08bef067c0d08b348bb3244c4888ebc8b0b17642fb8584937732d465d8433195d26e61868caf199633141159054936f247445781a10332324a4dacc7d19c608ac65a49b3975e2e3c5ea495b978e2f8c0e48baa8bb3256c31485d90b0b150c2c285c305ee26ca4adc2fb05ea170c2c2895b0a8510ee1f7830d019210ea4d9c6470c92176488745878b0e19224d8c4a5094e489a4d7c5290a5a121a4d6c39d05b926ae598830b1602495c0bf8b3503720d9c0d089a9866a20ba2f5c6410bc646542f541a7834e011c28c83c721f9269e4ce8b00934b11c416e49a3939e01924d0c3fd0816023a4cec01b15a126561e3838293230cbc19686b101bd26262678234930f15b433a40878086021a4c2d14b0c0925261ed8948930315b41dd86748faf10043eb497f88ca0b724bdc4ff09b125e60f882cf1f3525d6811901f205525ce4b1896b803a00640098aa292c7258c56a800d1709258e00a800f1555257e26284c71d6d1dae3b58efe87270e4c799494ba2562f0a49cc3bb20360c6a494c52d1f1506be35686ef1fa501660d7805881333ecc8448098921f141487c46619926067c48e413781820ab43308689026d22fe28083fb05b9218657c8d9f06723692362c4b10c55037e283830080fb12b49124059832e0c0c1ae90931f9e037c01c8407245601f402c86c4908f0ebc7e7481b85da0bdc0fb47f389a60e74024843f05ba04bc285850f23551fc68c48f9e8faf02144ca42db8c2243fc28083a704aa0b6c18d87a389560b723cdc20f036a0bbc0fb476d865a3ecc1a2847f05b91da602f82590c091cee01d803508160d8a391c6a50b5111b623691d08b37166c215471b814a023a38acfb323720bca347c381074a0edc8d1467d8a02135227dd0cb1f650d4e16a8352829f1c8c16284fb01a619f4347814e8e2703840b546ff843a09fc08c411d87d20472374c0830a2d09c60138271093e03ea362c211016106ae2cc81ab18911a96169864e8d4708a41168d8a8d1b2e643d18b9e8d1716448da85948d0f131c818463986120c0c22686391b7a36fc21b8897045a36b231cc63906060c2422686870872225c1168d828d0f362c31cc3030612113431c86871b9e10d448788968d0f08bc21c88968c730c0c184844d18ca36f46df822f086e225a313c009000a049418483071b2e206c3f8810f01cf36340738d808c4b0c2418385b18a0613522d5d18f1fe60d022aac0090a1e141c0764515851a0462276c497061a1c8203fc41b00fd126e32785150c8512667648f03053a3a82239c6190c9d113e068827101f509de24c82768827104c279863887d70a3c25a810886d703841a9c51102cd047627c811c86830fe437442a786820a9c75981cd17890d067158ba9039637d2153c1c9038e2f7a144c4a905b908de06980fa846b1724239842c82570fec09541bba1fa06ec17c825483fb10fc16e40999ea615641c040878aee0e941a0405f80be143402f828d05060a3c04c87b50266099c043413389620ff416e408785120a0c04c8887051e021c14687148133017c0998087051a0a24147809905ba0f9420083fd07fe1c642b081710d9e1e1c45081fd0a96222a0fec20702fe2c8c38d81ad831621ba0b8c1ad09361dc204cc133010e14fc003817f051a0a0c147861d094e12c4256862501de00ec7cf842903fa05c4157809901ee06ae1268c9a82e305fc1b6867e80bf04cc003817f05060a3c362823700be05c40d5867f046a0b7430e84a706da03bc1634235846e017c09981ab0cfe05c4362808702fe0a24141828f0a4e1d0c1b582c7065a09241298b1d0f624964068850b100906ae02f86c5010e0a3414781aa82e30a3c02f86c5010e0a340b881ab807612c493d81a98c960b720b8c2830512221c11b86fe80bf08dc3628087051a0a24141828f0c4a186c16e87430352017c2aa803b022204ee367888680bf06a414782830d8a189416e874302e2186c11b8133010e))) (q (q (ReplayFast.packedGroup 6 0x72459a49c980960aa24e2c0510afe0aa24dbc17f136d26e641b811d105d26de1458037037115ee434857b10d92586206896093671e4c3bf878f0f160c7c1534991800e03bc3c987890efa1dc406a816892fb16ec2af855d041e0ff425e4967841e16a24b0c53b0802257404085a88863082c0c5826f086125760bf853b080208442d44431805210c21e0c3c109be41fa492c3cd000614ec048840d0b51029e1e6800303da029c048490b8492384c0d08ef292033b8422c8eec91e316ec0bf855f0aba0d7c0da471b82fe000c10781b50e3607da3bcc8f1100201cc3bc48f180ea01c43c148cd82fe345c68281a11ab5155e02f817f0aad2326206805f02fe22e480089c68aaf155c4e348b9881a102401c48a9988a3b040f38870913f37b40d28e869123000c04684010129223629d83fb07fe1642108c21103ed21d6713801f1df9219e3138e2e90c738fc42fc01f1e1108c6118885f1cf21164741485f88b6117c73a46c98496094436448559ae2092c6a0471582fe4822163c3510e2905a60bf82c702d2215231cc63911c61e820b4c19f02d1216640080d30f5921560bf82c719fa068c68543dd8a7e179c7cf817f07ba247419d88c687bb05fc129853f0bce3e7c1ee888b04661b3a1eec53f0bce0f743638229112a228c21c84350a9a3c722fbc5f71602068c6fd48518ac610242af484b82fe212c0d181a51835212e0bf8c23033e30b22e0c35f036217042b0483b920e313241ac1c1110520c641882290456335a418ce2d18f10ea61ab83a9062d20b66f888298036327a3ffcd01003631323fbc17f21d630aa36ac4e909ca1f9a231c493063e0fa423186d48b0315fc2c0890a8f771ffc49247b782fe210c4688869137222823d5c40100711e9e1e682dc85d314fc29d83950f3e0ba4014877e8ebb044c08788188e1f195432989088da324bc2f346c782fe0cec36381a5033e39ba363c17f169e1aee4b086d0855705c416342538eba094c1554639828e114447180d70f6918a629683b28c4f007c7804623805603e64df8b4f03422c6a035c06b09423f6407c461796e6072c612458d87460954255831a8b1726cc116822b16f916162ff917889fb17242164447850e437a21dd0192122377a218c54b20f90e5e01f809f22a50e2e1a3855d095a0902141c347132109b60478a370121096e18485c9221d094e0cf81a5192908fe71e822d1c150666628819918b5084e1098c591aa210d46b742138426315421c8d4c8467069445742199a1a34041168c46842710dc2198c4e830313940c041f18a4e44120ccc45718a9065e02484d683030fbc186839682cf443c0bf81b680ef059c16e816703e206642c283070606200c1848167043206040cb82130bbe0c1414782830c2e08fc39d825b046601dc31c8229198d06662c283070606200c1848167043206040cb830506c6177c27e862f0e760a0c313819900ee225c4148661169d08662ee84468303059c0cb82130b0a177c10c818104a608fe1478283047d094e0b3890083e3192c3164197851a08742c689130c5a27140f881971f35086610c858b0b850606129826d0302225c186889084db217c186885884a720ec1868834847f066418183050e760cec11f882880ef059c11982dd0426177c2c28009000a01dc1298511025d094e312858480ef0c24183807709b6094a03bc30906060c14183807684b70c24004830512b901de6dd833500ed094e44f8221117108ce2c28213060a0c0c0b3836304661cec01c828f09fa26f410f864d138908ce181830512cd084e2c283050606059c1b185df111a096c4548221042613f42c6873b1062066415786bb12fa094a109c585060a0c0c0b383630bbe223412d88a904420a8c2ee88c904260a3410e89c513c2244a109c5cd060a0c0c1b1888d115209b4184853d0a720c1c4188199055e084c2e185890b16180c42a82dd030213c47028a650466382c7048a6708621b1c1c542139062084c10f88750072062c58c425b82ce17fc87d4197850608744e2825b1225059e2c284a7095a12d425881670c52188c387843b11921eec06487a7032e087416789c48f4f1eec466800901de1fdc454443b8e1e18a40b38585096212d425684a70a4e0c2418183070f6e00ec0cb8199047e20b42e185890b1623c426a87a7142e06043d5886310b210ec433482d847e066400480ef0432084c47887a7030221443d5884b10c60354064818b18911e9e00480ef107e1e9c41680c90fef03543fb423f83320c0c182833b0da208fc3d348f186060c1442f89b91075065e31181970b091ede3148623043a27144bc89128e1f18a43118167096212b429385850012177c1848303000a0c1c44688970e1e08742e189c50b12224448984d5061a07c444f8f9b1b760b34097470f8b0a12d42ef87b30962223431184a706060c1401d882900561b4431c81978e1e065c10982cb13891c3e253800924d6099231cc7b3105200ac44d800906060c140778889033203544b08af28c53059c2ef8585001212c425a84ad094e0c24181862921d20a341418589007606640778627111a226c44b87b311222224414830d01aa1984576462780760c0c18286cf0c4e259411f82210f6d189e1848303119226dc418423f86060c144b2802b044220b20b3c5df0b0a12d425684a70c2a17fc0b382bf0c8d) (ReplayFast.packedGroup 6 0xe8c2c6831b034e112a5c6c44b1f3d145610a851496f7011c15a83d9204602540b084d696ef39cc2608e6c96e715b439841eb834207aa5b3c01b170d2d9622b902e969b0eec81e46e188ae1b825a3c45901b920964128823001527de01687b10015125624f849513ed2cc60228094832b09fc0ca4b29894a121a593c573226d0e9e1d3833e8be30edc91745b1860e4472211c6090be10df628d85b1025d02661d28f53249e02647fd918906860f3c16e409988460df404c49fd93fa31e258dcbb1002a3212589c0151749281e7a9924f223612ac1ebc3d705b9280e638801517411af635e80da9403003c5814345868a119419749fd802a2ea24fdc00f162927e68f18c7a8bab0e9419f45d387aa0b722e7c5cf0ba628042ea8a068ba7174c2e88a028b9f27f44fd85cf13f12c4600d8cbe95f7006c6484af580363262563c34523992b0e25491289573006c5f94aab95563bbc2638ee49557130c2628eea95533e6c7c88cd305e2098a54dc01b18a52a665408038952f15bc2b88f06952b0edc53c4a93801e2d324c6c38913192a4600d8cce951f006c65045bd8b7a157a2bac4ab0ae91ebe16691068d1b1ebc3468bc1053e2f320cac20f032a06d224dd1b10692431c06f832c8923140c24d44138922104a51bc44d146d245e1fe89168b2f0ffc2cb490b84a2242a189c4f506251fc61a287f0951b15b40a5407b87ee01ea534c57324f127062b6909c92fb10bc53448f192fa23c21f6c3ed13811fce05d87f2846f125411b41f183e222fa401c40510051c4e166871286d70b341b546e7816e1b9a1bdc50106f52a2e1ef832c951314243024a87816e03b2540c1db042a42f253ec40b0062484a3a6c1e70776063c3a6837494f7129c16e4a79800207cc04a4a778022003c53ad20518e906fe0df81b904fe3e6a4e6c5a10ab9272e142823892b7272c58648838ac6212444187ad10e6273441148d59e4208e21c9c8d5101e01c43c641cd854e14ec001838312b607340e583931bed1ff63fe885b00e21dfa4adc53b00060e0c153879f12b60eec46a43938ad20e4a30bc61714e207245bb4a3b82fe20844298a3b10961aea539c2390bcd26ae4d58b2e94e3071c0e68c2e94df006c89d4a6d909a1ea4064885c8f4305bc0b987a094d329a449885cf114529ae39b81b6946f08f451b8c9e8ca31944329890c94d317544984a65807222e4530c0a512b9245e20083fb07fe245a52ec00701d6201444388950f62296e0688212851300e41bc84010511295600d8bf094a7129420582dc949f2024456807510e129360bf81b906ee017c2ae4a49966a079c561452b93aa14aa523c8731106153441141778ae205da522c01f1cbd290e04783e10f4d290623582dc947f0c041d94a3d802e2c323bcc77910221e3c03788789477212c56145a583b616942c84a3985ba12a405880af04360de2108c17f042128d62718a34946f31cc2ec906b1129169615e85a4946b0c5492b4a33975a2f4c1158be48de300e4082466b812e3cdc33588d111ea2374378871694631e1c79b88a0945f17f42454a2da4b649ba515c003102a162403349b78aba26da48bc03702fe157420781b90b2e275448b41ad835a221a514c53f0bc608f2342c1c7161909c60bf80370aba06e4415882f0f4a1df42958843004e3f145918b430e8a0924342827093b305fc4ec4a278d1616a21e0c4a109ea0f023f5c1ff04161e0a337c7eb0cde1f824edc17f13b528962b1853f094611ac23385e707ba08cc413483190623b7c7fe8e06944708f43e387d10f621ee43e987c10ba20c7c4188ede944305fc7ce81b9043a1572305c60b04f64682330c2d5096a17fc051423382fe06e411e8f9f0d9e25944188661118e08cc41c466182fe247433088af143f0ce44174a179c26007c76a417582ea05cc3b84a1584922402509c0030a7607b4868441389ba104a4ddc82722621eea337c7eb0cde1ec2065cfb30a7e001c0779147096a12bc0808f9f125624bc2b185e707ba20f4413882f106e1f6c41c831f019620c44dd4a0d82fe49a21f8c1710efa0fc43d247e582fe094c11987b9111603043f2423382fe00ac19d82330f6125960bf8965055e20ba502c17f24ae324c42e81c110f5162e2c58b828e6b079c39a8c388a93157c0bf8a05107223dc43d88f50a9222bc6f38dfb03ce308a502c17f123a176464988af131e06840f3882293ff3584310925893d73ecc0bf82310d9203546b08d0f1a8e275c4e149e991fe152447e49e3969e007c5864935803e2a9a2bec7cf0f5215f43e947eb926a1fac3e249e182fe1b3c07b825293bf05fc44c888713bb1b2411849db82e2276655490ab154d160617691d6809f16040278856922f0ff401b853b0b2a000c033817f0372165c0b885f3161a2abc48b8b628b2f0ff420080390b2e1e924ebc22924b127564ea89090a96234a4eac5490a9a2342035c27b00d517ce0bf8b5b0be62c7a2cbc3fb0b2e0f224e6c02b13990746003800303a1207e40f885293a31f7442680c10f51273e2bd87ba809f160402787dc8fcf310461d839116ed1dd63be882f104e1e9401386ce8b031dd402685808eeb1dd402887e6924324840e381c917191606027878c8af716042bd405382fe2eec5d6819f1561013e02780530efd033624980cc8ed314fc3b449cd82fe153419d89cb96c6)) (q (ReplayFast.packedGroup 6 0x11fc212804d175a0a7460c8dcd0ae2247c00f90dd175d1d4623f8425009a2eb43a887cd053a30641dd8dcc8f9b305c1dd8da08ea30a6c14f8ebb077630c223fc071009a24f47d9850b08fe1f32038c04d02ca2eb4038887923d20a6c14f8ebb18620eec3a8897e90f301c4026816515aa305c6d08d81077610943a8c75105ba431c40fc01f175d19761258f4680e3013426c88e700e20e8656a87c280e3013426c839f11ce2eb429f800702fe10ac21683a11b5630646cc81e710f2059402684d9115a001c29f842d229e1a94038847b133d0e8600380030c6223b48a7900d0cba0884449439f91ce01340b28bad053604543e188ad1021050e5ea8c30809b14ec001838702ca0134281895e809b14ec0018387070605940bf85290a5a0e842028407073e100c26b81db0d1a0cb4212876310363c8448781430d4a0b4c38d8a65021211ec4d987ed009a207a4afc53f000e135c09182dc915b14fc003899b01c610b20b2c7cb02c922ae28284d88f97001c8be80ed05bf453c075416592be266c0b28bad000e1f2c25c899f149e2b740389257049222b440481151b42305c1dd8425127a27943524071800e14fc25c842d0856128c5d6817f05360a746e68c191b320924456880906e20eec03888ab084a1e2420382de95bb05fc56e4a4f933e12e44cd8bad000e05fc5f3829b053a373460c8d990492079c527887917ca09925f3c99f000e14fc25c842d13362eb492b824917ce0a7c60b914f149d2f9e4cf8bad24ae092425c899b000e05fc75d8c311b56293c08a826510222f964f283bb0849267e5d6899f05362f6614f8d38933f2eb4678897b853a33ea3e5c95f133605943e5899f17b225ec473881900e21e545f2807510fd2f96169821097b3257c0b2853f000e2f642164bdf853a35aa3e5c1650f962f6628184d897ab0a7c60b485990b221f256ec2d723951f2e4af899b0a7e001c21687cb103203448a788b6933714fc003899b22ce10b24afc16522fa1f323e1c7c90f8636aa3e4c95f0f911f3626d8bad15aa1f3414f8ebb1d7e34e461884c3029220623e6cad512e2136c5d6817f0cce36ac6788da1182e130412488e7103222dc03a82d70f992b565d68ab585360a7448c891e92e32eb40bf925712df0a6c8cc4165800614ec1c3816520ad253e67c829b1a6d148e47182490c7225ba0b2c53b00060e1c1c184cd02ca0b744d682ff0a46101c01b897288d305fc1298add15ae26a456a441b87e22ad20b2c53b00060e0c29f800702ca110421484a70bce178c15c8649047216244b84165929a0cb429d8003070e133423484250a5a2eb40bf823d02ca496411081dd05ae0b3c12f827f007647141f886ce83bb253c4564165847a14ec0018387099a11a40b2841b08ce0774337814105da193a0eec17f04ca08f45d681ab1012221c0ee87fb17a70a748354a6d838229b25e6c55d02fe00dc0dc852b07e22d0a09fc13f05b91e8e43b887b061a21ca308c3fd0f45071e0e381c90d1a18445ce459b8a7e001c001853b0b3610b25e5cf9f0636129417f4bc7875e45825e2cd83054237c25d6cbad1763360c00d8c62975b2eb4150882c975b2c4470a44698a7e001c091846901b203b227ec4fd0a351c8e0bf8722973b2e745d691fd1b4d2eb614e829b1ba92e7674c8ef7054236ca5cdcca7003637e25ccc15905b92c8623c80b902f9268e5908b6103422c2a29bc04313450f5e05d8537223d0dfe2bb837f078a174a1e3c3c707ad2cce206809081270254049803f043e02d48c990d4963f010c0dd4ac1887e308237dc57707060e141e2848c82fb05f407946e383b226640ed453195822c7c0f38b3289c31b8c37d44cb887e1232212c4251d22473c6cf4425884a25fc1508ee2884b36bc14e8dc88567110c2e384248273020c01b41138566138408984cb0a6204e25c5c049017604ba4bfc29f05363ad21a1c47108ca26b44bf8343062d2c1617e924e86970d2c16e43ab87560c5a55dc17f037129fe1a18f9e948311f452049bf86ae0b72136c26d016a43cc17890e6932b011c4ca494ba29e146c07547238b8e443a290c5730c8a16d4345434fa3720d3c19743d1853e32b20cbc5210e4647945d68b8b0e46065c20883d11296010c82b91a881f326fc07c49ed94fe2c12391c5210e4526fe4df8abb034a39ba391c3d10e4627b48d48049175a2e6c1508b98973744545ee49ed93da48f25cccb9d002a31924f6cb8b032e10444f64acd802a005c0068acc8e471c8c5c5c0490a3d1c8e8b682a10616442a0cbc1970e46147c0218b8a92ff11c44bf448d899a0b720cbc48d0e46065c1d183d121fe2e6a0cbc1970e470f442bb832d247a129423b84710e460b72246c48d17322eb61e8832d175a48f25ccc3d10aee2ec41c1837f00861334196923d094a11dc5cc872388121c8a5d8d23d07a20cb423884650a46100c1da4baf9f462ebc150829d1b592ebe7c18d9c891b0f4424691a900920cb491e8bad1b7a3c2c1508ea4975b14241b2448d87a212340cbc3d10aee0dfc1c1923d09fe065a5a9d10316a52e9e5bc8017188d2dfe638801716fd2e6e8968bd897330b741da84ff06fd2dd6537912d170108fe752801f1bf108be117823e9577067c4df4a71965a2aec0f38b188c2f185c5ba8a7118392e3e1968fb308fe0bfa1a7c34f05b90d1e1a38a8a834f) (ReplayFast.packedGroup 6 0x25c45d6800702fe06dc13f828b02ca028c07781be82cb059416e817f029201340f6815f036e0a2c55d84a5060244a40c7c31f175d05960bf8149009a07b40af81b7051609fc55d819d03ea07844b88007000618f40528425011e00dc0c780a30666425c34e415f829201340fa81e112e22eb40af819d02ca0b74860864f084a063c34e86ad06d617fc2ad86130bfa0774110895086d716ec29f88f10aba09fc19990bb011105960af8149009a07d40b2859f061f11cc2ae41658a7e12c41b084a5032a02220afc14902ca017c0af4165829201340fa81ed000604640b28081061e0b742dd87411c66100c5d78999063f0064346430f829201340fa800702fe0c3c2b184a70c3212d413080a2861f12c40af4165829201340fa800702fe000c047821f05ba0594130825f08de186407684b30ac5087e205874082cb05244b88bad02ca129c30c84b5128a06fa0b2c14902bf167c2af4153975a369414f8ec2829314ec0a485a902a6059402683e107b2135c1d0887e82a7059433383b702be013403682c303fe0f7c1f083d9084a135c56a821f03d21f0c35c91691eae19c4348845502a62064041879507f2004404d421f887a2eb20b2c04d0a7e001c0388447043d057e026816507b205940af8071009a14fc003821f93ea1a8421584a30f4d057e0a48ad502be05960a4876282bf01341f083d909ae1f0c4814149809a2eb429f800302ca052418782dd06f6267c2ce809502be148c7d9842501120dac10f84b70b362dec18f8baf0a3213f22cdcfb3084a2eb422084fd847a496427e829b053a247c35187fa89fb2eb4835843da3d2360218fc21f0b3a148c7d98425009a000c04a8007115613f43a887c3119e23ec18f88e6843f01341bd899f0006167404a815f0122087c187853f0292148c044851b04b204647d9816505ba12ac4a684d716f6166c7d2843d1e620d6c3148baf0ea217ac2ec87c311e510f610f8fa5087a251c1b3459b86c20d641134523800601342ce837b133e02540b2830f05ba1366237851a88eb0ae4514437b809a11d41db837b07be109223ac0cf009a000c23a437b819e0134187853f000e000c1bd845108b2199c21684d9088e11d61a98094888f0f64026437b92e22eb41249165028e0134001859d01290c3e02680030a220f8404a4227a2062eba0b2c00307fe2cca0a4c04d000624940a4809507c204cc16e84ad0fb9052602689250a220b7425380070cc2146a0a1c4af125d0506329822b044e47ea089c00702fe41c4132410f80060254448850705b9036600f8d28809b03642288523028201341db8bad0006267c087829b0226059412490210a3e1092087c10f1b02013406c82fd02820f1406f881e821f043c291899f175a495c12480d908a2050402683b700060a7c0a4851f22ca3ad2087c143175903660a0804d07aa050402680070a7e111c21486110b360dec18b810f01b2000c5d784750ba6203c187880c8ba701340a0859b06f60c5c5d78523133e043c06987bd061e1ee223ac0070282013429f8447085218442cd837b062e2ebc46c830f1195044e5d6829b0225111e2e98007021e03642918141009a0edc5d6847509ae0b743ae87c915ba1f7c42c84250cce116447d8817022a059422383271b563ca4319865a8ccf2eb4333829b053e3afa3efc523133d1f2e1fa8547224d1f2629f807d0c0a017c09986190c2a3e7c38a823d046629723aec007021e0364291817f04ca267c3acc8e30c721f1a2e9d23d0281148e08787ca89ef3d7c0c842c78cde11a20dfc523133d050602685a7021e1f2c4cf853f009a27d400384f705e624a48c4842b12e216743f88bad049205048a783a1116d050629f80070856043c3e5804d0a1a45f45d6817f065e148c1a78133058e0b5c0df875905ea09ac13e85e7028215244bb866f0f6222640a7880489ef01340878bad0a5214b48be87cb129213dc2c2899f145e148c4b844f7821e013420083fd006e0ffc5d689170aba293423fc3f1073f14ac0e3cb69053a2cd2089c44702c9043e8be810f009a1d741cf81131b02071c1fe83fb062e007c6ce41c78ba612bc2598f9f24223672089c75d021e01345d6853f000e059422388010226048c038859b05ba0dec1fe831710ee20444394113923e0dbc001853b08ea11fc1c281c710fe212427b914d1e8622143ef801702251d76026810f0eba1fa41fe83fb062e2ebc8ab804d0eba1fa41fe83fb062e1d445d7475d8a1a01323a8c01f123d111e14e81e718310e7e2d3804c82cb2eb40bf919924ad043e5d6829b175a0134087875113ea0e7c3e4829f113a1fa4287875d0fde3eb40b28446913b0ff41fd88cf062e236c408c30f175d1fa616e83e3095212cc1974751821e11d43a882dd095e12cc3eecf9f0eb748445d7475187aa013223fc50112bd11d6001853b0a52135c8d9410f809a14fc003812300e20b7408783c509b1043e026853f000e048c03882dd07f610ac456875d073e043c223900d1f5a0a1c8db888d0fba1d6c5ce4447900a045444e439fa3d22eb2087cbad04520f42038c53f000e45ca026cbad009a1d4403891e905360a7c1cf88ab1022043c3f48fad112605961148cac80e31d44038804d02ca11fc22384db0f86239a223cd81175a14fc003893f0f9a224c223847524bd21e60bf881b11a91f361148c6088ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c300827f025e04942f681b5036e00842a2855d07fe0b745208559091e12a42338fa1006e489c35990150bc63e5450284f71062222c4fb88a3111e0fbc13d86e4809b00c4003817f0006013413282d70c02028c144827f036a095c09c912903c50a260bf804d04ca180416b80a30a0e0f3416e826704fa3ea412b426780762892026c59d0099078e176872681db0c54357883510d5013602680ed0a0e078c16e84a70952157438a41e3809a03b42968401222506f61248662809b141c02684a70f4d043e83a8afe80f7229c415854b11750136087807b0bda03b402681e102fe28842b181bd0b3a14ac5918b43166a2bcc0f184e30492229c45e87cb117506f60768a210ac6043c03d804d03c21aac1f8818d0802020c52081bd040e20bc3fc80d10c7e2392103c02b02d2034440541bd8ac605fc3dc87d109c61e942a68e6f066e39da03dc07b040d063613387b482cb071c33f407b81da141c0c682dd094e06f451084a9009a01b4355808307e20a2418e8111105607ec03d411182fe04440b28b1880f7229c45e882b00f61e22144c4a71442158c25184a9006214fc00384890856046c234866f049f11d411c4207837a141c0c682dd094612a425380ed009a0784001808d0c9e000c0038031024a28842b1853f0a760bb417880b50b3a016c02e852b04721cbc51a85950bce037c321895b137603dc0b441bd8a0e063416e84a9094e03b40a9c7370e2903b602681e10a0e00c4003800305ea054c076818d05ba12a40d9c13922521c9a076c5070062001c49283d905ba12a4233813909aa3d7206fc17f04a620ac07680de831b141c29683cb0915054e0a9818d032b141c0de418d80be158c087804d03c2141c22883b70062001c2ce892507b214ac16e846709aa3d7404183f116b62da41958b6082cb05fc088836d15cd057e02f85630b3a0f7c29589651685054e02f814d8e6e2aea076c599197a270a06fc0df24ae05fc4b4829d1a4a03dc64e40df82fe345458c80f7191501362d38873009a03b408787ad02a6053455d80df00be1cda0a6c8730a0e001c0bf8003104a053401584a705ba0ffc44085610a962c8a06fc17f0336086c3c1802701bd054e0bf826505ae180492e814d90e6001c0bf8003104a158c523802b164503b62d3887300da00c4086802101da04e43d68801093e05248a7887082930b24068814d089d03b628384a905ba1004076404d809a141c22883b70c1e06741448451076e0134307819d2042169c4398507021e1eb40a4840101060b7440084a701a2158c0b441498056127c0b9826f00da1e0c1fb8207013619b4338868101f609241278b4b165a286414982ea81bf25a458c408b82fe2aec10789cd00be06d2026c04d01be022c1ec92570a0e05fc26a815308ca14ca045c08b0062001c7ae40df809a21cc06f914f10e2043c3d683df02fe345c58e80d1004e20040418782821f141c25487a681bf013492b817f01be12a4299815281bf013492b850702fe04e48948891021e037c0a48153a48a39820a4c4a302fe14ec2928465147e13543d1887f16ee39aa076c16d007101368a7804c8147141c0bf84a90e960a0416e80a507fe3f4401c404d809a141c07684a905ba0f1c1ff83fb08020c5c05185a710e1028e90b80fd049240d41f5810901461574145896481db141c3d3804d01fa05fc25384a301da21c445387b5010a273401b87890b4206e4013852b16ad03b6076808501061eb4068880081fb34f4695829d1ac503b629f803701460fc455d8a2d139a21bc2f3883081472cf41248aee809b141c018800702fe14ec29285330796119452084d5095209947ae808b010604e443987ad10e21e0c0138110806305242d3814902fe028c018832d084a03b416580fd031a013424080e512ae098401d805f02ca158c19c8152809b052402680a301fa05840af418d809a03b405180fd02c2090c018832d084a05240f0897105c211440afc64b128903f60a480ed059600c41968425063e25c412b875300be0a0401d856302ca054c0cf8a1e81db25c4018832d084a028c5d680ed133e092428481dc81db028c026800702c2057a018c31f12e200c40d0819f02a605941ae875a8063028c0a4804d000603b40188753032a0584813403181da052410783a10666028c18f81e112e201340368bad0e86267c124818d0f6a1a5c38f83d104d6017c14288bd110e1284114844702ca03f40d980310d06054c3c4865f06821542223c011063d0f4618f80ed0292083c0bf8f9d036e0d7440f43a185161dda076c0a312e22eb400383a101da090c124899f02bf142407940ed8006013405183a1011e057c1998527063e05240f08971000e20ac1e8899f171e1094170801108a2059401780ec87a305fc067864b04c90e86026816106a5057e18f8bad02be0dee17f829f06d7006c65642ff863e006c630415f9066000c29d8383106e028c5d6829b053a37341b885031081028e18f8bad00361f6418f8bad00360f440af8153063e25c40d0814903c23d8c1b58dab12e2057c0a9831f0342028c001853b0c6615b44208da109ae0e0c4a682fe86d725c40af8153063e06840518149009a07d4196882f084a0cd4430851d175e2994180431f975a06fe8f480e682a72eb40a9829b053a374a0b2cbad24722bf457c40a382be052402681f503da) (ReplayFast.packedGroup 6 0x13417e817f0272054c293894d029a05441a783511216227c088414d82fe348c687814d03420d846ba4153809a0ff40384139809a0ff409c8071029206740268527096625341b08351006a250c0a0817f0462052402682fd0c723e3404181a1132e22a209cc1490282013417e8139029a146c31c414d82fe348c687819f15ed04e602683fd02710526026814d10560ff428682f30292193a0a6c51b029905460bf8a15046105360518141009a0ff417e813305ba12cc31c89430bde193c422814982fe0bbc1788148828301341fe82fd0a7e05fc459850d0b4e0bcc099887d0966181404487c70b3a146c17782f111c6050441e8149836a0d840db414182fe06740c589e90abe347209dc0a3026504e62598070811700c40038003025901ee0c0830d053101c605182dc809b01c4026850d00f6022c17682ef05e20b3c16a8239027212d42578f9f0a1a001c0188003025e14fc09184d503e2169c29d859d0bce0f64323859103b214fc2f38549137606b45024139809a01c4286807b01160bbc16e87ab0211022e29f808b011202ce1408256811712d41f58a6505b901ee2868071009a14fc0bf828b00f60bcc25a808b04be0222045c17f05e229aa03dc071051614b408340718116100405182dd02fe04ec03d821b036e06d4038804d065e00c400380030b4e1ba4097812503e20c5c09c82ed059e1f243ac859d0aba02cc256861f0d6608ec1098a0514ba23bc45886c90c4104e629f817f04be02240f1864e811704ec038807b0062001c00180371576022c7ce8a2105e2028c09c81e3124a0f140b5867d025d04e609d807b006e3e741788138827701ec026853f05de017c13f86050273028c3274027806e221c44587b10f0e009c08840b3814600c4003800302720542042c05f010901c603d80b3028201c4042c3ff080226da038c0b30a7e013403d814104fe18141428085000e10b401884d3085201c419783e305ba11040a481110275052617a8031000e000c0d941418166054c03d40b3810a01ec02680030a76017c2ab813f07f6100418b80371f3a0ddc17b859500ce19240ca896b16a10216003804d0a7e10b401884d300e201ec0ce832f02fe000c29d80211576022c042805f0aae04fc7ce837707f6100435882f105ee0b5c2ca80670c9206543278613047624943c082070336303c6b28d5d1a3e1d34699408580f600840a6407b809a0cbc018853f000e05fc001853b007601ec059826505ae17b405181490852057c1f88401010a020c05a82dd027e1e84092813d091e10fc22085630c9a016c02e8647047a25942ce825f0b2a1edc1358883137608240b4825301ee0b0c3dc87d10f62050419d415f829202cc03d804d031a07942b1815e83cb017c09f8257059622420afc04d000e14fc0a484290166028c0bf826500f600ec1e682dd0c9a167421f825f0a56071c0af418d816605fc03d803b0062056c041825f00be158c2ce82e0829302cc051817f00f600ec026832f076e00c4003818d02923d740ad825f00be158c1e682dd0b3a12dc295842f16ae2bcc5288b60829301ec0518148831b028c018800700060fc40418151825e05261ec84d4816701ec036803b009a0cbc018810d0a7e02cc20080830eb205440b487a510561fe424a8149031a1814051813f0f920bca0c6c04d107a20bc197817f031a17bc422813f13b906366ba83391ac10546026807b0166020c3ac8085080201b401d832f02fe158c0f18151031a04fc0f282310d92250a11bc29d1af9079641e87c70056232a09fc53f000e01c409f41518eb205fc5778ae702a2138a0f1c61905e505460bf8ae715d200c4086811115ee20ac43888b31012117413c81e502a208da059c0b30b3a1582059c3f100f600ec02680310a7e000c4c885a7011a057428d86050b3a249416e8615047a1b3c4438827111621bc21888a080f7167401d80b307e20134197856106da0e3c02f80a300f614b41fd862d062e078c2ff82078a2e1d620f1c3f100760aac57789a915d901ee01d80b307e215841c7836d009a0cbc29f800705ba12b421485170b0a1f24088807a816701341978031000e05fc001840101660bc416b80a305ba0f8c0b5812f0c9e134c3e440a38062001c00185010a1e04ba026c0310a7e001c0bf80030a76141c02680a305260b7425384a90946158c01d839f0fae02cc1b482f105ee085c16b80bf0a5605ac51a85e7071e04bc323818d03c6164410389ba873f0134051850705260b74254803b094e158c35583f106da16841c78a47134e05fc087c10f03ce2adc00f8abc871f071c5a1436d87e200ec2b182e1873e2f32149c0a308021aac29686f107e200e414989ec85930e3c5b142938072440a0b6c96b01f1028e0b680a283371dcc4e7884c832b14ec2ca857b24e1028e051804d0a0e00c4003817f0006065416e83ff07f6100401b879b157629342ae806700be066c17882f702d61c9a0cac4a7032a054e0a98a20851329b418a887b019221ba0f1cfa108ca07c20cac1950946129c29680a3033a0134355850708a20edc018853f000e05fc001853b08ce11ac28b85a70b3a15740dc8715006e0bd41428a39024a179c02d805d0c8e281452e859510621eec27b857b0afa203c52d88d68147067402686ab0a0e11441db80310a8214fc003817f0006090c56e916b04ca)) (q (ReplayFast.packedGroup 6 0x10047d7804f032a1e0203fc07f010902765588b5107222d7203fc07100de01fc283803d094e0b74200803707f60ffc02f803102fe14ec17b813d05760afc0da8595032a1584038806f080200dc0bf8abb07e2165c5928b0f03422d8a042c07100de01fc283803d094e0b74200803707f60ffc355805f009a00c429f80070006402c11c8067149a1584316862f0c0211ec075844902ae17a40ea864880ff01c4037803d00be0134018800700f72a1c07785ff141901c609d803c80df01340188007000601c40718125007a12d4038850705ba10041fd83ff009a038c018853f000e000c29d812f00de04f415d82bf056e065403f85950bd21e043dd805080df00f425a80710a0e0b7420083fb00be000c037900b00ce2a64085406f807a017c11c900b0a7600f425a80710a0e0b741ff83fb0b2a07140428579000e00c402680e3000604bc25c840107ca0394355805f076e05fc02581d30216008401c81b70a8a01bc3c587910f2e1e343c383ad092e0274186807b03c205dc747406f8b4e19ac04e881d00de2202038c03d096a01c40268127007a12d402f80310a7e001c0bf800307fe0fec2008317007204dc09c901515023ebc531900b032a0bb417b89130f0201443dd85e90b8a1124130842d023603ca0a0c84f10ae08843df40518f0e2134028888e827304dc093840100720fec1ff804d007a00c4003853b111a165415f851502ae0b3c079409d8fd616cc3a286710dee02743c587910e2e1e3209bc127080200e41fd83ff000614ec0328137111a165415e84c8826f049c00183fb0802019401c831707fe00f4018800702fe076c02781310c920bb417b8913092204b2098c1db032a448a093d14b0079028e0268031000e000c0ac8501024d02161fd83ff007a14ec44685dd24ed020e4be8133112901ae13f8a2080d32254437884d0382176201ec59d00d600f429f80070aba028c29580690072020c1978085024612bc0a18f9f0bce0f7441c8827115e2472042c069007a0212041c03d014601a401c852b0aba01ac254808a80d301ac026800700d212a4237894a80d300f419785a7014601ac296804d0062001c0018083125204c401d91c5150e02bc10b80691f42017409640698062000c29d8385023601a2098c55d0a7e001c0808123095e050c7cf85e707ba152441340838a4e0134018853f000e000c04186e707b2048c095c4d5025d028e01e855d00d60134003817f0372040438a827f01d61364077406b807a0134018853f00d6055c0ac82dd07fe100404280e301c20222042c55d006e2f3455d847e80d700f402680310a7e001c001806b05f60bd40518125025e0b7409583ff080202141b68281050e03cc805807f0bce019c323888d03b101ae01e8031000e000c051812505ba0ffc200855d00d600e4085836c81172f341f881c680d700f4026817f144206dc38a82f7126e402a01ec3fd00e20bf402680cf006204340038003096612ac4a691470dce2a1c0ab85a7026209fc4ab8a7d0bda05d42ce803d11fe1f4447b813903e2046c03286d5029e1fd47bf8137114500f6018804d05fa12cc3738131028224a406784ab150e001c8a3827f14fa055c4ab85ed0a7e16742d3894d02fe000c01e808b03e201940358361036e085405f814f009e179c44a866f0b1501ae25584b315763e741bb814d0a8a02fc3e2866f00d500f638784ab096600c40bf80030a76046c1c2852f029e23d443d87c510ba07fc16182a5007a0b642a288c2829f253425584b3091e14fc0bf814d00420d841ad81b705ee02fc2f386470bb225f414480ec829b253425584b30a7e2aec7ce854506b20bdc05f85e70c8e17644be828903a10506293817f069e11b40dc41398e1e23fc47b8909120a1e641fc8412826301340039147095604c413e824e8263169c2ce8130826725f449885d111ed04c6255853f0bce12cc018804d05fa1b9c4a6848f019e1c3c2af813102661524437889502fe247464985d903421cd2099c4ab000e12cc018804d05fa1b9c0bf800305f20d6c18d812d04a605242978288826320e442187a51046209c0ff817304ea0b0c15180c9233501360bf804d07fa04c413285ed014604cc16e84b30956169c167859d04ae1c3c135827f04fa04e4422883910861e94411882703fe05cc16182a31f6a09da09cc13102fe14fc02680a302660b3c12b82f507fa0b74255827d0bce191c259859d04fe157c2d382d70a7604e4337900b0282052414481d900c216420a4c5f724ad050625584b30cde14fc2f3894d06b600d402d809f051215242ec8894827304e4098817f04ca14fc02682fd014604cc167825705ea0ff416e84ab04fa179c32380070966167413f855f0b4e253424785ed0062000c129802106b600d451b86e9024a216480581c100b6173c0764139826214fc02682fd014604cc167825705ea0ff416e84ab04fa179c32384b30b3a09fc2af826b129a00c4086813902d20d6c01a82130dd2204c44a87c50432241c0a788ee827314fc2f388390f4a209c4be80c918b104c602682fd0a7e04c4302850d026504c60a0804d07fa0bf4018800702fe000c29d8149033a04e40a9852709662534258864f0b3a146c178855f0eb20494097837d02d204c40f8923d07b200d411888cd21161acc36484570bf216546848d2f039235b209cc1490282) (ReplayFast.packedGroup 6 0x2148ac846f0ed2055426a8383049e179c3238643103616242d44085804e03240a882dd0c9e000c0038031009a049402d812d007a14fc29d816b1426021417a81370c92191c04489b102be179c25284d5029e0e0c1d383790b1202d429583f1147a2aba042c1510c9e150429f817f0232097c15c80890bce12940c6405b8a7e05fc25486050502038412f404d82a20b74013853f057e191c02680270192054416e864f057e405409c853f00b601f4255922720ba054c08c87150b7201ac042852b0115054e13f803b2205051601e8837108a20bc41e860d023a1bf43ab405b804e03240a882dd0c9e0afc323815f202a04e401e80310a7e001c00185e702a611bc8a784a5148226c405f8119050a05141bc90ff09aa04bc0b5806d02e6020402d805d146a06040bb8168830320e4417830d106505de185817f04a603dc4d18165086a1aec4634173809615e40bf8a2b07e22f34138852b055606f459141538a7e3f7430241398192054416e80270062001c0018177025a0afc80a86470b9a04e480682390c9e17b4247803d0a7e05fc1358285050e09f41718089179612941bc80f9106e21143d28839105e21041f486530c1a05cc26e84f5224104e600380c90062000c0bb812d057e191c80a802702a20b743278153007a14fc0bf85e70956146482e8181027201f48c484af244e44a403580f90a3a12620c0c03d0a7e14ec0b5846f0c0a1da438981190b7216a41878085025206020bbc18b02a205dc26a418b804e03240a882dd0c9e054c01885410a7e001c0bf894d08ce048c0af84b70c0a191c3218295087e0bdc17a922704ae059c38a8155238a03e43ba4177804e03240a882dd0c9e054c01885410a7e05fc0bb82f705ea0ae40c5815504be022403e84a50952179c0c6c2670c8626c40b3418b82ee0ae417b8003007a14ec1c1914d0192054428f8031004e0b743278153023617b4247853f02fe05ac0fb80cf08de16a430285890e26190c2e185cd0bce15142ba85190ac601ac01080ed19423a8474789d71be503b6076831513a2182c41a417781920544001851f007a14ec1c1802705ba193c0a9853f02fe1924323858d0b1216a40bb816b03ee0844790846f017e083c2de86050bce1c4c2ba81818e2a06020bbc03d0192054429d85a90c9215e4323802705ba193c0a980310a7e05545098081023205dc2f3807d0aea12bc3a99227006e06061f8852b169d05de0bf8285050e09f42af803506ce03e413841538062001c0018127024a0afc323815f02a613520afc53f000e25342338123088212da0a9c2bf202a00f487f900a82a31444072414f88ea272a0a6ce01027f0a74726413b807a3ecc44381dd19b23b841148e2e8273142c2fd41378a7e0bd413e85e70c8d049e0188007000604ba064c2d501920b74072c031000e000c03840df89fe04ba064c2d505da191c324803d0062001c00185270192110406f90ff0255037e16a803105da001c001872681930bb432382ef004e14fc539407b85ba01c6281812e80df14fc026c4af0da1009e072804d0bba009c25882dd00ee24fc03f4027804e12d416e864b004e01bc32489bd00e201ec906407f8062001c001837c80f726f402f803d00fd01de01e8031000614ec9234071a296009e0378649009a01ec80580270c3e0b74038805d00b62c9a038c03d0c9205fc29d80371456037c2b0879b0b51009e07285df000e01342ee806f00f6402c324805f02fe18b438a915b157601dc9358071010a099401383f1022222c406487b481cb013430a81a881bf00f438540a382ba023a042c53b00ba016c2ca407b8bbe01342ee8f9f007a0cb402f803102fe19bc03d86150c260b7438a8abb00ee094c278892708d220dc3d287db1072209c417884307e20fa424f84e9055a1954057804b0ebd01ee2ef804d0bba19bc01e806f0c92017c038862d00f600ec03fc1b10bb6046203dc0310bbe01342ee866f00e20b74493805f0c5a001c7cf806f0c92000c29d807b1f3a086c2ab83771f2616541d984d1025901ee001856106d220542c48065009e04e2038c00700be00f429f817f094e187c93584290e2a2aec1298265107a1e944f5882a80df01342ee85df00be00c4003817f00060afc092812d0a0a0b7425884a7096a185430f866f24d6283438a8abb04a6037c3d2404d8bbe017c01e80310a7e001c001853b0c8e190c17682f7057e0494096850505ba12c425384b5095a10a47cf866f09aa0e0c87f8589061e00f41968715157602d409b403d8062001c026803d00be01c4037807f014601ec093807100de01fc01e80850bbe017c0bf853b07fe0fec20080e50b2a00dc02786430c92177417b866f036a04e61f88aa2824f01c4037807f007a02142ef80a300be013440a82bd229a191c18b85dd0cde049c16e8401006e29342b083f10c5a120c2344127807a0134003817f094e1854935408580fe028c038806f007a017c0268031000e0214093888d00f504de1f88468824f01fc051807100de00f402f804d0062001c0ed80e500f70b74253807a81cb01fc00183fb12650216072888d0109039603f80a300e201bc01e805f009a00c4086800705ba123c25384ad065e2a1c077813f141a186430a8715157608cc11e888b0f62213445287e1112a209c337827900560ac42738fe6810b01fc01883ff07f6))) (q (q (ReplayFast.packedGroup 6 0x1c018800300ee04bc030806b8a220b72030c0070062000c03b812f025a018402a802700be3e5425884ad094e14fc2f480af0a3605fc30c806b04a501de030805500be009c01e803100ee01f408d850505ba12c4256808b0102032c50686150c3208f438a8abb01090206018807d0236015428282dd00ee01840138080810b14fc0bf85e90cde02140578c99033e320a040c4ad09623e7c01e8fb30a7602042d4851b0aae185430c803b047a02bc3f282c6810312b42588f9f00be00f40bf82d1132e020412b8a13006e06d41f88085047a185430f811108d21ed445880c30fc5021629f85e90cde2b7a03ec50300aa01dc0188a8700be021412b875900c20b7403e864e810b00c401e808503ea2cc2042c2f10062015403b8a87007a14ec28182cf05a60b743ac84b10b52155c8e2803b0ef2106a03ec6151af634d414e8d4480ef13fc53d406180aa1734030807d00aa022c03b808519ca329c14e8cb4810b173411e8027114a29d444a803d000610cc0428637016232e464f8caf21fa15bc18d8cb30712052a058c5cd047a009c452808b14ea225421980850c6e00f4001829d0bb232a418d90fd07122a346524085847a017c0bf8ccf193a3e7c25885130c5e209c849819f15c501de02a808b00be173403e8027010a01dc63b8f9f096206a436240778b9a022c4da822b0ff6327c657856f1f3e0c6c258838905ba01dc0a58cb2810b17344da830b086628dc47c801f190e15bc7a78c87007a000c29d838711e6130463d407d8b9a015411e806100fa1f14062889480fb01542e68061011608f421c8437045e0154045805f00fa0214315408b806214fc003842b099e29ec214408580aa06a403ec03d0962129c1968f9f24b23bf2030c05f000e12b403082dd089608d43154061806212b416e84cf08950156013803d006214fc0bf806100fa0b3402a826504be17b413f827d0bca145c0ae82dd091e021404184a3095646242b1803b015e288c129816901ee2784451888b0a9a0322042c53f0bca0214035c01b1c22392c14e8dfe80ab01f4013853f0116096402a85e3049e020c03580b100364262058cadf0022320a035c055004e01f40458259049e020c018806102b20b7407484b70a7e178c1ad8e2080ab018403e803102b203a404582590bda0b74247803d1f66055406780270ca214ec25580b1047a02fc43c8f95236e173428c85a900d6008402a87150a8a03b430587c70f821ee43e980c10f3903b6328803d11d61fd447f88d3121a030627c84ef08c501ae0bf800300d628b41b489e707e2016c4f189ab148e29c40f38968816301f404582590bda00c4030815905ba123c01e80e91f66055416680270a7e05fc2f28a230162206c10885e1025200dc1f8852b0d9e0322058c03d00fa01840748fb3004e14fc2f28a230062056416e848f02aa033c29d85a9016200ec057836904f205c407d86cf0d06224c43787870cbe0fb2058c03d00fa01840748fb3004e14fc2f28a23011609642f6803102b20b742478155019e0b34086817f00d61bfc10e89c7004200dc2a280b1009604f4064883104ea1fb407d80c10d1204d2064c03d24b2224c451888b04f60fa4372408b8a360182042ccab19da0a7465d407d80c2009c29f8085047a178c28882dd00fa146a042c0270a7e1794030851105ba146c302807d01062f2c71040618062001c001812f004e01842ac853f0bc60c6411e80831c410186018853f150e0184042808a816b0bb480540858062001c0bf800301690186013806100622a1c01e8fb30a7e001c0bf8003010a099416b812524ca04f416785751446046413f8563007602bc0b4825301ee006c49140af847a00f47d988270a3a20c2042c031000e000c092853f0c0a1d64013806100622a1c01e8fb3027a140c2ba808905de08e42f280fd007a05fc0ee9259043220ec48381aa80d300f47d989fe80c300c4543853f000e178c21480af00c21d643028085006208f401e8007000614ec281837d0d4a0e0c7a9809500ba29743bc898f0431018629f85e3047a001c214803d006205fc001853b05ae049409e8503059e135408c83831ea6018402e808f1e421de40348133131e309a057c031150e001c0bf8003015e02d6092900b059e0bd412f40af8a7e022e302808520160bb48b840858062001c001812480b72a8400b8ab6809b00f401880af21e62cc2013c0270192054416e864f0006001c018804d024a016c09685ed091e00f429f817f0a760214806807d0bf612ac045816b05ae095c03682f504d609fc324864705c600ec2e6815f028a1354129814907060e9c8a68589016a276c4e8852b07e21a12045c0c902a20b7404284ab231217ec29f864f00fa40340138003000e00c4026812500b604b409c830b007a14ec3b481550116057c26a838301da192491390ff0b121c54057806b07e22f34295846916ae275c58640ed800600f429d80c902a2001c018804d025a009c16e864f0272049402d8085095617ec3b481550116057c26a8383229a1734067900d061617b4247817f05ee206c32085a90b860ed42a289e7004203b48bf408b861600f401885410a7e05fc001853b0c8e190c22682f7057a206c913858f0b521c540b3880306d2279c02783f11269021601380c902a20b743278003000e00c40268125025a00f429f817f0a76) (ReplayFast.packedGroup 6 0x1e3446f8203224d014e5198a30804b00f429d85a905a6009c001802512c2102c203895d043e0cb41c183170142016c3458053032a01ae035882f1066208404e8773054e0cdc5ed406b82fe05b2029c031000e000c80a8124804b009c017852d020a00f429d85a905a600bc013852902fe00944cb8add039e01ac02987a509d6100c1e4406b807a14ec2d4802f004e14a44cb83f1080601aa029c17f007a14ec2d482d3004a073c40d8027006201cc2018faf0b2a192403b4025804e00f4001853b00e200941c1840307e201ca012c071007a000c01380a70a5214ec2d486a505a601ec1f8840300fe077c2af8e3300be04644cc852103b6190c012819500a6013c3b982b70f76223a03fc14902fe0abc03f829d1d1206946f7407f82fe0abc0cf81a3053a391203dc071004e01cc201807b0cfe05944b481a1124501ee01380a70a5200f429d85a90d4a0b4c00181df0abe017c08c89990a42076c3218077832a2d1459b829d16d501ce0178561029205a433f8073053a2da2039c03d065a00bc013852d0a5227540398a2f0b0a1f3c45d80d511f901ce01e832d005e009c296852913aa152c51785850f72229c06a88ca80e3009c053806d007a14ec2d4802f0a5a14a41f288430efa082c03885ab013619a433886f90e8a16bc2bc807308060cb429589b9145e20f2039c06f079101c63be8843004e14ec1f8840310662714012806f0af22724345406f80061b8a026c02703c224940f08027007a12f40264069804e00f485f4061805e009c296810907d60a2c428404d83c200f429d804d0b520176013817f0812103445c80370516271a026c1e1009a05fc0dc802f004e14b401e853b0b521024206810507e101360f08027007a14ec2d48409080a00f4196817f062e043c4d5402f804e00f4018817f005e0134204840d080a0cb418b80370e5a16ec0dc83f100c20174034806f105e1df441b8073157e0cd455e406f80d2009c026840d005e102401b803d00621cb4001853b080a0e0c0bf85bb03720fc4030805d0a6216dc18b832d01f21aec462878b118201cc4f8406980c20174013804d081a00bc204817f006e16ec0dc83f1007a00c43968a49164501862cf804c80bb009c026840d005e10240bf80370b7606e41f885b7000600f429d840507060c5c19687ad104621dc43986230be61aec164405b804e101c29d85a4809b00bc0138529007a00c4003817f000614ec2d481e10d4a0b4c8a1804d00ba05544b08383103607dc0e7840f041e3ebc2ca83330e3219240ca805b01de11ec26a9280804b1ea43bf80251041016e013852904861614428806100b6185c425882080c301845ac80111c5501860bf806124ae399414e8e8a80c31b7c1dd8e35002e2f8a02ec03d004e14a429d85a9005e00c4003817f0806101c39680370f3615841f8805d01de1614170405d804e101c0178403007a00c4396853b0b5205fc01b879b07e2158429486a50bfa0b82026c02f0062001c16f8a86805f009c01e853b009a017407f802f0806101420380390b520b4c38d402f809a017407f80610006009c03489a1005e01ae01e8031000e05fc001853b0b52206c16981cf024a3ebc8054069807a14ec013840f005a16a41698a6480c3009c0bf88b90b76271a02ec04d004e14a401e8031000e000c29d806100d210141c1805d08f604aa02ec003007a14ec0138405070601ac206808f08120c5c19684510a5200c429f85b70b76256432789bd05da16043248faf23d64924041805d0ffa0e4c0e6878480bb00f4196805c80d7009c2949111024d01a6030804d004e14a401e8031000e000c29d85a905a6193c23d80690e5a101c1c1812a80d300f429d85a9004e14b4790810a80c30134013852d000e05f202ec6171475013602680e301c214fc4c28076809b038c018815701c2055402640558b82009a026c03d004e14a4018853f02fe14ec04488c912c216a440d81f7039e083c532840306ae3ebc2ca900b0c9201ea013c031000e0154038806100d6009c07981011731009e035803d00e23ecc0268055006214fc00380030a760fcc30280810a2e039416e864f024612bc259806f004e0bb403f892f1f3e277c09283831062402c297805d03ba28143bc824b0fed009e038853f00d601541f98605004e05fc25784b300de24bc041806902763a341248ef8810301c429f806b00aa0fcc302804d1e42041c29386a480fb092c1248d6880f7013c098406b80aa0a040308031000e05fc00182cf04be0404070807a80c301c402a853f00d601841f58605059e02ca030c06b00e201543b4810b00e2001c29f807d085200f47d98055004e12d4259806080fb01c4035876914360152035c05500fa040c177806a80c3050c49585630bc6018203ec071000e01dc07982cf022501de018815902ae193a038c0550062001c0018070809b0154018800700060134038c4a905ba142c06f404d80aa00c40038003009a12d416e815d00e1013602a803d006214fc003817f000601dc3028281059e097c35f815520461cb42818125023e0b7409e8101009901de01e8031000601ac03b815b012901de169806b8062001c001851b00e2193a030c3dd015d015602a8031000e000c03b812f00c201ac0038031000604bc02f84b10e2a186428d40618a7600f402a805f00c2155c4b38f9c80c3)) (q (ReplayFast.packedGroup 6 0x3160638f45082a03144c540bf8dba3ca433b86bc80c7027c54e82ef05ea454c05f806282cb2f240378ea482bf027c54e415d802e2f020acc01b02af007c14d8ca082a71adc0f44151a0be2a7a0a7cedb017234f20a5c01b19b90526022813a828b005c5e84143803e005c00d8caf00de2e0a0a0cca100de2e0207bc1e701ed043e181810e809b0eec2da81e70ae243dc35386eb038601341ba413b8606002a09cc01b026504de650817b194504d62b480ac80a32ff40288bea82670a6c5f841319e6a195c32d8f4d07ce0ee479484e509da0c94229872081ef03dc7b1412b80363292094c01b17ed049e00d8ae0824b00444ce41238036328a08dcff10236423208fc3050015047600f8ea2823710bc4c6411385f2493a088c01b1895043e05b800a82172b34553800f16f9042629a81078e0e1ab422b8982820b45045d24103982201cc60940fd803e2a3a07dc01700362dc207cc0170036004455140f783063c9a076c017227103ae1d28995140d001e0e4800681d30e9488d858305f20c5a073c01716cd03960088b4081c7007c00b8bc281c30ccc7d8837281bf02e403740d581ce0bfc5d8829d1231033622c9028819740b429a40c999f233d48048cf68187116431d40c1930e413c88440bf838a07847b840b39ba618246eb40ad815a3d32058c30300e502be2608765015b10bc79c831a814f3e7c2228a9e814b045c6c6409b8136306204ec2290445026e0418b9e8007000c210409780063f0a045c00304b502260018fe280af000c02b4085800627ba041c0031e5d02060018ff480ff000c7de407b8006403a03bc0031f5501ce0018fea80e3000c7f2406f8006405a005c003001501ae001854280bb0d2402e4069951a41bc3b2405f80be424a033c003221d01968d28f49071642ba030c0030ae63dba027d20d215a489a01cc457009d00de01b803880bf10bc3b2405b8ada016a02ec32f08a2442202dc457205101361c4804c80ab067c812405381d645d4077405188b2013e1d7906c809b0714593403d86920cbc863847d060100e615990a3068a22fc7d9403788e211942218a7f05b900c66c3801b18d100be23c83308053000c7eb4027800616c2012c35b137d001e2b58f268007009401380030806101c01b802f0a5a0e62001c025005e009c01e817f000600e4014840f000e0d7c2bc8031142601bc03381950c920bd40db8a090e3100c601480070af200f401c853b0b520b4c0bf80031036073c3248067032900a601e80390a7616a4169802514c2009a003c03d007214ec2d482d300060e0c0148025004e00c40bf840f06ae013410681cf00de01b4047868b00a6019408d8051000e0884027878f0f2a0dc4765801f2445013e018803d000605fc01c853b0b520b4c02681cf011e0834037868b00ca046c014806d00a60094010802707ca025c154866911d2240c37c87d4800f14ec01c804d007a16a4106806f0b2214fc018800302fe0b4c0e7808f0d16019408d8007004e0094207834d005e14a40ea805f009e02244d7842b201a01b401488a105521e1a028c03d007214ec2d4804d041a01bc34582d303aa013c0bf81cf00da00a445d82a90f11013e012802f004e0a043a98718809b00e4001853b0052019c2ca87808073009401385bb00b900a60138039009a16ec014404d804a009c01c835f00d21514010802f0a5a14a41f2803d080a101c496804d00da28bc02885ab0f161e3c027879280a30094013835f0a8a00841f2803d11a223a447e804f823a1384066404d804a00e402a817f00a2009c202803d0ec500e60128027007a05fc29d805d0052100c203803700720a2c4b381b68053016c0258025009a009c0bf853b005221dc345804f015a0294028404f809646bc0ed803d0062000c027901511c20184047811b11b618c43b34061a35e013443b802f004e14a401e89970726185a02dc04b007a14ec1c4805b144e076a02dc3890052000c01e853b0706012c0128021004e00c4086859500b6103c0278357202a1dcc436885b0efe21a4030806d011e0d0408d866910ca1c441894061809a2124001803d0a760e241c1802f004e14a43f389970ff9016e29d83890b2a00a4001803d07060094026802702fe102c05680a5062e1dcc424805185a607da014c04b004a00bc01385290062001c001857903b60654324901505da013c09280a502d500960138003004a102420684050b6e16fc18b806f00ce0144014805b072a258a02dc02900a2009c012840d080a16fc2db806f02fe16ec0dc883310ae072c0a44029804e00942068003080a16fc2db806f00ce05fc2dd81b9081214fc29d805b0f1a20cc301802913b1016e0288027004a103400184050b7e16dc037806702fe16ec0dc8409062e00f429d8383065a1e7c429882105d21b1a028c027004a103400184050b7e16dc0378067007a14ec1c1817f0b7606e42048317065a01aa012c02f004e14a41f2803d006205fc001853b0b521a942f6802515761e6c3a9820f0a8a01840368f9d05ea017c142892d0aba102c4d0817500a2012c7d780651502046c2bc805300b616b4154873f0ee246343cc405b8e1e009c1f2803d0f9e23a448483c11205014e46e82a90f190146013855d06aa102c001803d0a7624b41c185450bda0f940eb868b0c9206542e2805300a2066c0a087bd11ba) (ReplayFast.packedGroup 6 0xc2c0c780c90cb614d47a08f870e0e3cec03d80ad098612ec565824d08b641cc8788f3d044a036a03dc01b01922b44064829b00f603520e0c0450d7e087a0dcc0c914bd01ee03d810a833f067c585418f8006063c63e80c91589063e00880c9031d067e0078c7c831f000c56d418d8936032409b417b802e006c5c44175a42a3a8a0b3c57106920c5c7cf842f0712434a064c49b240e032206ec4350ec903260e681a90036031e14e8cce81672bec6f1409b98f600545d540939bee15bc71d4065802a2efa017d1f710aa346a001c065005e01948f08002806f007c688401380363122001c0650006026c009834723da0702009c09b0006019401b834723da34ec0098aea806f026c001803700ca0d1c8f681b903c6000c04d80b300ca0d1c8f6833107be11c406380370ce606e403291ed01920194198845121820f7c1288b73204a3ffc33d8f61033a181c842855f03c2436c04940c980262d2a059c2230006026c141806523da439204dc06500060d1c8f68167000601941a391ed0136071c03f81fa813702cc032833108e2000c1a383df018e0324032806d00fe026a064c0370ce60194198845100da25b406e40c78d4a1912059c0030446063403291ed068e05ea01bc06502ea0f4c914832d08e20d2a001c065000600dc693807f1a920a84679403780ca01fc01b40918ae215bc7754037800600dc4a9822300ca065c00180370166031c775856f0121031e1118065000600dc059857101230f7c04840b39b220a84733409184a23d043a784fa806f000c032833108a2065c11183051c9e3a5c74e8e931b36094474f80c70316131c74790091e7e067c74d4003800600dc04880b3043a01941988451032e253c5ef8571019102ce032807f0166255400140b38006065c0598571053600c2059c003012200dc032833108a202ca063c065018e0cc2059c249053a3ffc14d80b28123019403f8003044625ba01bc00300ca0cc42388451032e2a2c1ef8223060a171c0338673031a00dc0228a530122023c0f081470da61cc47b08193049608da01bc003060a171c0338037031e01920fdc29b12f5063e036809b860a0a7414d8baf173a006462f809a831b019403f896e8193092c14d80c88007019403f8065066211440cb822303f606340018d2d1a6a34dc698920f04964022001c223032e0194198845103f606342388465060a000c0a9d0c705b9000e0a9896d08a201b406e85650006020c0c7418d9caa39646898e571cb606344c941fb80ca25b41988451032e01b418285c700ce19cc11381fb17b233c20fdc0dd02a736a414f8ec681bb09247ff90250a6a3cf432d86530cf23c8c06e8193058a07ec0a942279cba0a7c6c74223a30a019210fc26302b604ba10ec07f00c9084603f80d4841b24546f841e380262cfa032c1e300ca0d0c1084065841a019410cce3b1c12085e14e8df68427005c5de420d832e0832108c32f1f660f3c1b2420d83c6019424d8ad883c70194106819703c5083603281970251082e00d8c5c8413006c66f4207802e2f5a101c5c900d507fe00d8c0083fb114421341f1803e2a420f2c01116bd078e8b18e1883bf0eac16e41dd98ba006c68841db993a007473941d9a2fe07320ebc1d515a6004463a41d580362802085c0f90215074e0e9801b045a37aa0e9cc71045632620e8ca1d039f471c68141cd951e37ca0b8cddf002e2eda032c17100c9060e5488e2282f7440c0c141718b9211dc1828fb30b4601aa03bca5f21910196032831d02e205ec03b4137a066410a03bc1cd00ee035409b82a10536385400f8ed6826f45fc7cb8136839b05ec0e4ca6f210e44b45c2417180ca0dbc0b881c88307060c59741c980ca25cc03b822680cb072424d80650652019450741c980ca07245598ab6839300440078bec838f34a40098ae8838b0714007801515490716564800d16f1070676a8013169106f658c800f191506e659d800f195d06de595800f193906c6595800d177d06ae00c924282cf2d4c00780131999019603281670ffd020614e80810349068e5fa8ae482cf059c0b9cd11053a33fa0b3c01b18ba068c0b3829d02e5068e00d91c881030204880419ba43a388a032c19b00ca068c70a8df10356045a0d1c0110036059c5694065833600dc03281a3032a06c47268e4b1c8a093421141b3854203520d8c29f01aa06ae04081670215068e0cd80370022068c0b38b6f049a2ce45b6857123e9068e00d80170022068c0cd41a5853e03520d1c29f01aa02ec03d849b1545066e0d181a5208606b40cd8a8f053a197478641a58346007c00e8c75003a007c0ca814d0cba31ca0d1c1a32066381400b81ab179d068e0d181a4835b388c14e8df2835702045d741a5975e02045ba81a503530a7471141a5802e038c14e8bdc8347068c21d8ab5249a421a0d1c01f16ea376c92681be833f3a642e3806682a70a8c1398152833715c42b68eac832b15c42b68e02830315a42b68e4882e33efc0b889f282eb149c232834e80cb019412081750b7606020bac0650b7605d20c6c5710ada39720c5c5710ada3a7a0c1c00f1941060621f89a482ff134c5c5417d89a60f5a0bbc3090e45000e1848002812f0c2404b41759eca0f6c0fe824082e70044574417182f60d14590850f05c905b611487fa82d3131c32b4167a362031e1a290c71349)))) (q (q (q (ReplayFast.packedGroup 6 0x1442b481fa81f704a407d41598252006c07d80c917f104a600d801f025232bc016801b0252056410c90dc82b304a400d8017170603246594129825207bc0e4924d02b107260e481ef805a093c09481ef249a03541dd801b05361a1c65641ef849e00b40f78162825308ac016825d04d204a41dd898703e10976115802d04ba099c90090dc84cf3c6414e8eb684bb006c016824f0776261c86e85711959093e115801b19be0a74652415982b20352103c3a9040d08ae00d801f0456333c00f829d039908ae06480ed053a058a10cc571193d081e2c683a3091a0dfa0f9c0bb00ad07be2b690dc83cb0a7457141bb809206ea0dcc3af14d1062e1dd80cb077a195a0bec57700d500b6016815382a6093a0bbc21b1c61054e12d818d005a054c14e81b882a70894016c02d02a642a2029c29704ba014a0a9c153053a00b40914153805a050a090c4431ea503961d284d302fa2c141c040c9804e15dc089402d8192000c0c680e5003e004401680c9032e063459f8069167500b6064818d005903260908197053a03240a981e482d325243b641138002446c1d28113070904860648124823b00c4005811d017202ec09081ef02d207cc0c58177227d062e00580bb03e602e401881ef174a05de1cb81d682d3012c09080170209024689f8104806300c41b7800b023a02ec06a80b9000204840488177031607cc76e89d3059a29e404683b7013e05a40b1418b8242075a0bbc00b023a02e4000812118ea07cc76e801513a62e94166808d013e075208ec12100160c240bb811d01aa020c0ae82a1040d05de0908e151be2047408b412780222b8a090c127024204741bd414b8006048a0a2c01717c1049e08e8ab4824306fc08ec07f001500c6090904d00620484005811d1dba05dc121801b025605b42b78cde823b002c08e80b90062048471c8d0702ee0934093411d8016048408e8e09028a0c24041411d806204840058edd02ee090c093814b0316047400f8a968317006c79e822b19b9052e0908149018e0352093ce371c7637dc2b789f88063048400580310176035482680c7a4760a6c09540318062048476e8243031619cc8fa825e806300c4090814b1c6d00c610c801f0242086476e81f30016171c1848031017201ac4e982ed1fba330c2e38443024e428a018c121001600c434f8eca80630864090801b194a048400d829b0062052406342198242086212fc2171c750486090922c84b706340eb41fb88b214d47ed86ad03f5062e704801f1d9601bc0a240e197fe3892005c00b01c2411c005826701c3002c7208e0b00ef0a746fc4045831a01da005d185001500b60088b4a8017002c0229211005a2a3a04ed211035a3812005c18b0016485c0228bff015e050a005c0450316002c12f80e1013a024455580ad1d25027600580e1053e3b740058ebb021a47e404e8ec681c303541b58edd048604ac2b684c104e2116412d9109028e1c043818a791e521bb41db80e1064109c605b811084bf01140c5800b04be0a6c04882a1155602b4775425f81aa02dc12f809104d72c44057904a84bf07cc14e82090ae2006c62e801115c63cb47f6816283f710bc9108f9e808b002c76e824304be01140fd421b853a37d2022c00b03163b74121825f04360114086811684373b7412180d5016e086c6fb8cff0982096c0a38a9522d1086e06a80b7053a15bc10d8e0884bf38547018e310536321c7bd80c588b203120c5c1210015058e00b801b172104860f98edd056a0f640b181210a221eba048c18b01223a4a005d18500160704005824f0036336c14e8cb0849f38c40fdc13b1be907060918df48287006c66d413b853a381a005c00b01aa050c09d836b053e20a20a1c00b01aa247c14d8142813b115c3b787090d86090c7a58cad013a3a7a09dce03008b0a7c6f8400b808a002c09d81d88017002c022813b005b007c00d8ccf053a32ba005c045001631f409d8a4a8017002c0fd81d8801748b4005802d237607047048e150122086e0668d008383052414e819a805b07cc7c890371dba086c016825f07c20702016c04502aa04bc046824f005a1b9a10dd03703e601146698aa9043641a2005c1f3008a45bc005830300ed099e00d826399ca0a74653416d9e7a2f4c0b6425fa0ce2cc212dc4591ce100f601e90b6838313540e04259802a2e4a09ac4c10269095e080846f0dcd093e27f84d4848348446f9423b810625ca11bc29d1c8108d614e8d10846715c486e410788ae0e8c08342319ea610bc8c5422f8092043a05fc2491422116405f422d886e175a113c00f190d08964fd8c86844700545d1421f8002069c0dd421d96ca36020fdc06f2201041e12a831b066610bc1df832480db01b470a856f1be101b60368e0680e7020c5d4406d9c1207ec82c8c751c2a15dc183806d0002041c10e80731eaa087c708406d8aee01b40148c1e80db14d4356806d002a2e9488d81130d1d041e00085770a6a041c709421f898a44ba10ec5350e0e116479685f1083107ee70590590a6a07ec000821c83f71ab470a857703f62f1210ecc75002a003c5d28b03074a07f656086fa83f7134c2c7911f076e1fcc0fe832683c7321c0e3c015176506e6580800f18e5054e03d81b9158e47540a941278b0e17a203dc01100f60324093407b802206e403d857100360324568407b8036) (ReplayFast.packedGroup 6 0x6c010817f003e01b6398829102e21a5412282470492068403681f9030d01b64b6865b0e4a469c29a86ef0d5a1b3417590410d6a1c34365874703d206540cd819f0aa20fbc24e833d1302032c03684bf08c1067e2a38f768337196c39287310d2a153c2a983f50e6615fc0c3c221030d065608a90d91d6105fe0d08f630e72090c00f81e10a6a1bbc3568ce518ba06540bf80d5208a0edc00b8f31172106566678c0121ba336a0c0c01b06de15c4084417f92ea336a0becd21086e31220bdcbb502f300546444173801e2caa00cc01f003105c614e856f00e5004e0098cfc82df006c64e416b80362dfa0b4c0dd1945045e00d811680e7096c0314019809200640394063a066018a072c083210d018e0b4806301c905a6031815995720122021c3a5008607f2098c0f70ea9039607b8048815f006c0244063815e014c7db85d5227d014e057806301ca014c76440e581ca09ac05740e5815e018c82340af80c6381463a80af0baa2c4a057ce0b1c1202bc70a40539d963b5c5428a831d9a14d43838a8d0982005c7a691090036139422980530261028e26d80a309a9028632d90251e523c8c0ce819324960784199913480a3004400d8ad900a22b22031c1692086018c048c0a1017202ec00082b507b20cfc20f84cd073a0392031c0bb01720004048815903ae018c8254169861205a4041913e82d331d418480831625056606f803f18ea38240ea807f00c5054e0b181e2822b15b40bc40a38082027c1f080a281cb045413640a19ea610fc07283a5078e0e0426580a10a6d0536629800f15e1018e2b8872b0d5245840318389033a407452c8f62827f15bc2b58cea82772b5c0068b8681e303c41c4833e80a713042b88f41151a261c3b083e707721c7437a8053073504e65aa800f19a101460288ae2826700540078aac804b00940ef411da2062a4c6604117815e32b208ac31b1f3e0d6c4d6411398a200545ca40c58492031202bc0b700ad043e0cb8ca2821332b42b68ca4820f000c6b0808b1ab9041630a85e681db483436282e281d7143432240e9a18e1fc40b440b581ca02d204dc17b0135035e0d58170819b03b488040c381ce27f2016c02d0f350296075811280f3002c6f24061823a00b2018c0310059002e005802c80a718dc2b786348093012460e8c29053a307a024c15300c201240cd829d04810126030804900ee018403c809300a60a744c08df680f301e42bb83a5163e446c2c180fb076e12e4619407980c2440414e81e280c30124030406d8776195a030c31d1c1601b44c08e148093000c0248e310436000c703404980c215dc1848203005a02940248ddb053a37ba024c0a5029a01e403080a5018603340728049021e02d2066c0fb0cba10f2061c06100f22c7c103810a814b0184061807880c301e401680cd01ae172403081330149035e06b809304be03a40828e011bfe31cc1259061035e1b02074c4431271035e6ed82331bc5033603c8e09046637c203cc07903b1019e1848066812f15b40c54079819a00b403c85c90612025c06b829d02fa38ea06bc30902fa382204bc0d70776025c14e8e230db2392204bc3bb012d035e0458079800601e47188003027501e603c830901f6035c0748e131c2a383c7f08f2704a2072c08b8d0100e22e92074c0fb0209025e70286d91c1d01e62b9807901d2025c083856f1bde393470a8e4b0496420434d8f3b20c2321a083c5b50ae6196c06b81e7020a43dc70a8e0905ce045a074c0790ae6000c03680e90ade024c6f78e231c9a39140f3824b05360cd46c682e70dbd03a603c800300da03a4082c65d027d03a629a86ad0006377c4888de306460edc87f81aa80f301e402680d79bde0a746ee40798ae20eec001841101963c9439587310a6a195c27984df0cca3d843568f7512220fbc24981e71ec63c9c0c9807904de080415282c102de045406b86d70d260a7453340cd80064142064cd0900063412028c56d019900ce6548567195900b6019903300a200cc0648e091c2a15b40168c1f21ba3812064c0510066032470a8df103e6045a064c03300a241640288033183e37c4705802d019238241dd85710cea3852064c03300a2030e2bb80e9020900ce0288033183a0a74614407780ee3902019d21100a206b40288033012600b4052d0dd0126085c029d0dd1c7500ce0288033019207cc0529100806700b402880c3020e042412a83a30376087c18d8333085e04e473e803300a504e621e81390536362209cc6db0469042601680510192042411781be821303ec8808237053a07ec0ee4107805a01440648109037610f411b810716350426028802d021208bc09c410980a200b407d89790192274c0f081590092042458d82370aee1b8432c81c3053a071c490410981f615dc6fc81091c010566028802d027304e4052c29b014904e607d8e031bf208747004133830238ec2b38e3482530e8c030858d063610741bf40b58aee02ec02484d30b1e0f540bf812d016a05aa07dcfcd1c06159c6fe40c380a2067c085830300a2030c03881be8187014407d802d0186003c099812902e504ce0288c7a82530eec22c832b044903ee064810a8127065404940c3962a2c240618ae480a301440948ab880a304a43aa805101f6493406a8129027101460ac8129003600b407d8bfb02660354020810f17d6)) (q (ReplayFast.packedGroup 6 0xbbc17d81f701d5008e05d85c90046323c7f780bb131210fc64780250169018e0318df0826701cc05941318006030a097c133027504b612680aa811f1164047410580c204140908ddd003604b2082c1050d3e02ec0d2412d80c2322a090c0331059046e01988288233006c6284115816600cc757410580c204040018105028638c2082c1150232082408241198242054a08ac11500663a7a08ac1050822006c34f91f3053602b2082c04900fe246a080cc9d003637ba07fc0331cc101ce07b80ae806700cc03940538066014a031c03300c503de01990dc819700cc06540f38066062a077c0330be90376019873881a700cc08d40d1806603da063c03303d501560198054815700cc8f1409f80663cf2047c0331fb5020e0198f4080fb130484d811480e32bd46f5404b806607ea01fc03323e900160028070805f020c002c15900660654002807d005e0c1c01f80d50096060c063404b805e01f4002803f01aa023c00f830900120c0c025816505423c2a047c02f00fa001401f8309011b390406a82a11bf100fe12b803e800b01f404f802f0612002c04680ff0202034428d830900120c14002808f01e6141c242408d813e0c2400580091f0244a4055838d01de0234068c16304c102ae00281610aaa023a054c0330d31023600480ff04fe03ba03ec08d00f9028e0198f2a81430a7466d408d80660124181813080fb0c0c0ec405b806605b201ac033204900be017830303a100be017805b014201f40248309001214f40028307006a145c54484d5025e02a201ac033005e016c050807d009214f4121827d050209fc01d8517006a0d8425584a50bce028c39c88ae806b0c2418280350a12121a01ac02f050209fc02d807d0a2e09f401a80a300920c24181808d08b209a2046c185107d00d6017805b014201f4024808d048609f4140827f007602ac28b8034815700cc18483030a7a0c141b084ab0bce20c460187390ed6225a01ac07d011a0a0413f8035015600ec13e830906060c141b1914f1ea220c4051c89b100e034c3d9408d8142145c04640a186060c14146828f0c3a186c39d408d85f60bbc184853d060a181454484870952128c1bc83c3050a20c4444880701a21eca03ec3090a7a0c1403e818f0c0a2a242438b29158501f6146828f1f01016e184800b060a1224132807d014601f4184800b04ca016c6b981711a5d016e0198309060a122402d8d3d1a0a092c45a8f3d0452066203ec0dd0612002c1328305091200bc04681191dc238bc12488b500fa061c9208888811b0c241818862805f00cc184800b060a02342448265005e041406e812d1e2a3bb412480a0825b0c0c182886702330c0c22c88b50492285a06ec30906060c1c6be8d531ae235a406e8c5a820b0c24046800b04ca0c142448303060e028c082805b1a7a358c6a58d57049603740cc88b480b70c1c22b88b5049634fc02d8d48820b00cc0178309011a0c146ac88550141028e1848303060a094445a845f08b621d2017c309011a002c13283050912012401788b5020a028c08c845f08b63b6a08cc309060a0c1c6048d3f025a3502082c0330d3201f6184830300fa217c181830508b2189a03ec309060a0c1c6b08c131afa35c44c08d68805f0c241828307020a0464125807d049200bc6b08c130c7635f208cc309060a0c1c08c8251214a215469f812d9a7a2d346a4411986120c141838eed1dc23bec61a89811dd104161848303060a1b2405182491275028e18483051202351a046c13d01460024002819b013e3cc4046815b0c4a04b41e6859d060614f429c83070232057c11c821505e61ca482f83b10b260414323419b827a002400285170c4a04ba09ec0a3027a02a4024413d800a027c1a9808c81530c0c40f40a381460c24005864d03ee02a41078a9c8147066c1848009000a0c1c0f681f501460464096c13d0259066e06a819b05360c1c06a8309060605d411f81838606060c5d7419b80660656181807304190566184800b02b1063e140827f1f01061e14382851f01058e0028162830700cc188416385960b340464159860610ea09fc0330cb50426019853481f7056414f81ff009102be0578bee818310440054093853e3aea023c29b24c100ce01980110066008402480c101260e9c02383d921fa25ca060c033002203ea05ac015177100ce01980c123ce007c019c0c1006602d408440338182073409f80fb003600ca09fc2db019902d600d809280af015c03f80b48183061c09f856f0182007c02483a7233d03060c38163027e15bc060856f040e060a0b1c163030f024c2b8856f0411058e09f856f030e058c71181a70091058e2b78187031e0b6c0b1418f8ade2a420c3c56f243d03060608b14827f03ec00d813e8303007c756415582aa2eea0bfc01d1939055600a8c968283019464e403f813e00fc0aa8a42809f424c1ae9227095a013a08bc00b1bb502b60668081024a02b40bf90dd00961044185808100362fc40a080a1049246f2056cb9b010205fc08b408182fe380c0408df9098202b47a087051be6105c63940818102380a075c0eb0c9d05fe2b6836f1c06006c0844127831a0892060c01b024d01b600d806d018206342b681268183063c0c6801b0a6a1c1c060812680db05fc0d081811ec61ce400d801f002201b4093417f834206047b187390492) (ReplayFast.packedGroup 6 0x3c0048d98807b076c01d80b3006e03dc057802b036100ee64e806502fe021c73940278002009a01cd095180d00de01b818d1cf500de000803181ee02bc017814080570004037400f801e01040d8400f8002047a004cc9d01a605ca000c00100a2003c05a800900a20004007803f005637b403d80b30132084a015c02b00a2003c01b800080570144007803d0001002601f80390012093422d80ee8003003c00080390822004e0058f7c801f00ac01f801b000205dc01f802b0036004c093800f053a2c02015c02b007e002412480348027126c009402b80260624000803104a600ac0d0849b19a900ae000818d18f1004e015803f2422004c114803b213d004e009803e80770004908818d1c2d0006030803b008a000201dc045087500c601d8283006201440258de100a200c4036807100d6012c01d803f00721044004845900be02cc10f807506ba424c5c68de903a608f432184a30c6e282a03ac039082200ec018805100be02cc10f8a7700da01c4035803f00122b3c59290830e9208b202fc06b007600e402f8a77009600c40288afe80db29dc025803b0062014400480cf00922bfc1ae80a7140501ae025803100a237ba025c04b00620144929404b80960a7401f404b80a200c40b7403b80a210ec018c031009600ae000921118ee1dec0c68a5e800300fc004824900d6064c0c88109033a0784004803908b200fc124921100021ab433c832514ae2d1c06d8333076e051c03a80f50056025401d8abc80d73c8c09f404b809600c401f8009049202949088e17031a427a018c06b007e0024018806c80d700fc01c806b001201b405f8283019e012403c8b0706ba424c0a880c280f3003c036c06b050601e40368c7880f300e40048459014501b6036842f21260024141803f0492015456b406d850601b466d803f053a328a035c3331f3e10bc036828300d6493c0614077856a0122035cf9f085e01b414180e100723e7c217806d062e0e24141806b00fa336a036c009011e00e2035cf9f05060024067804b0036301c06181510091012e01f8039018a002201fc03f026d0116004804b007100fe01c8045007d01460608038807f00e4208800b007e398401f818d037901160258008807f00e49088009006600fc0258e8e807f00e4908803f04b63b8c76480691db100fe01992111be23a44747809902b900e6022803f006600e4001882900c500fe01c8051007e0124035809103b101ae01f8051010237da01fc045001209240528039007e04140ab806a807f01ac0228009049200fc919406b808a01440048249007202ec3e6809e80a30a6c01c80bb01a901160308039008a02ec6f78d7f0542376a026c0611bb901160308db9007202ec06a829b24a500e68248263001200e412480a500ed00e603c800b214d00c612480a480270024124809e8013004c00480b70172023400991c30026002405b80b901aa006c14f8ce48027002400980e9006100de00d8011031a2b3a018c045002700dc01880390026494a01bc009017200e408b80318072013402788290072013401b8093007201340279211151e00e40568030809f37dc0408df0809b00e4908804d1be631cc02485d50445013601c803724220134747829f1d59013600b80830e0a006c6568231170100e601b829b0072004c6dc80390026480c14d8ddc807300cc14d8037801202dc06a4031838200c4009829b01fd00c600480b71b0a319a009c0090172002a004c1d1001210440098d2722aa0a846a440138026002405d81050006104401b80311a2634b48d68c4b1a5633c405580f704863b7407d4031801202ec55a4013801202ec06a818902060a6c00480bb01aa06245ec8102801300240888cfe8013002400980bd021a06240818037005a33bc68381351a2100b614e820a8013004c0c48103001234cc14e8d76804b002c0594013801200dc009800b1a4a0a7468940139a7e350c6a081351a91002601c8049006215cc2bc8009020601340128013010a1bcc03585cb0bda00b4036804f0192356a027c04d004a0a0c0dc8112805b00dc08340258072012401b8a9b006e00e40188049009a009404585ed020600b409e806d01a2303460a8c0b00be0142016cd25180a346c1dd817d13810096018804d0072012406e8025009e03b40da802d05e203aa026c1050de615cc0588031020600e40248037009a004c083807b0152371a081c14f1a2901362b985cd007200c4004804d015e0464081404d807200c402485730162041406e8037009a34646928d1b169a348a026c573016200dc08c813d009a372a08cc0390152012206ec037023203dc0578c0d1826429406e4119820e02ca01cc0390062004c09d8119029f00cc693413b9a0a06340d141198af200e40188013010a02f4086803702320a0c06481079ad605c469640c9831a01ec2f6806d21de315a042c41100060414083814f0192357c029c24b007d00c6018808b001500e603080130276014c01c80851a1d00e601c8d0901762f1c0d14053806e0c2c18e813b00a602a44a08085928e44f4255800901160214225413d815a34b2029c0531a4d04ee09d9149172504ee00b9144814b08a404f4037806e02940248c470baa0962052c0370aee029400d8ba6806f073c7b380371f72340201bc13b053e00da09dc29f1aa902d60c69076804b))) (q (q (ReplayFast.packedGroup 5 0xb407b80b32166015c0218b96805b018421d40038042006c03080028047010c05940038006323a010c0490003008c066800100a200ca000c02300c200040aa806124aa01840108023005a00bc0808061174204141028070805f008c030802d1742072c010810500e202cc0788100805b008c030816a804301840104023861200ac0078030803b003c5ba4009977205c45f0400180460074004803b009e00040d44023803a000c031804c803b0074011803300122452011c01d0012008c00f80670b8e172475480531d55008e00e8171001207c200ec01d00c20024522829d0201007603092510013018400e8207004600b40048e4f016603dc0578047006e0352004c061005a002400e82070166008c07b80af006e06ca016c02d005e00cc006801b01a20a740a980df180100be011801d005a20a410380ad0255008e01680030246000c016806100820c24212829d005e051200ec061005a000c01a801d1efa000c0a580d10e790076025803500c200b401e801d0045012e01a8061005a010408d803d825204ca01ac02d005603e2016c061000600b4031804900fe06fa016c02d040e3774004829d009d00b6024802b0215008e52a801b0022079200ec0d102490036030802d001a00740118035037d008e269803500ed007600e8022807700a4024402382020a740bd401d804e003601d800d000600f40168c8f003a39a40828071004604b473c403b801a000c01e803b0536364a01ec03b001a00f4001801b02e2336a01ec03d001a000c01cc039009100f60068130807700340018e53000637d40168249014a328a006c03d005a0154025800d162e003c05980af0076172472d845f019500ee00780af007602ca025c055007a2ed402a8179007b0154006802d009e016c082804b00be06040278249014a016c2e3803d15a2003c5f8405f805a015402d810501c6013a02dc24900b6013a02ac02d00aa00d4028804880ab10ec05980f7015e014614d8210801b00b400680110492089c14e8055009d00b602f8051005a053202fc02d004e0712016c05f00a22f7c02f8029005a012202fc0511a5a33fc06c804301990146028836f0222013a028c051003608d2028c29d18b9012e0828174808b007c000401980323a82020c00301fe3a4201ac249013e061401a400180920c24000403f801e428201cc00f0071008683b800f01ad00360108011001a41dc024802b1741000600080e48033000400c403d8002025a01dc00101e500de00081488063000411d402f80020222014c0010051003e000802e801300040db8009000639ec01d80310165002601d80b31d0a076c01b803d1cf6) (ReplayFast.packedGroup 4 0x440c001c1cd0002012401580cc800303340008b9b01fa001c001800901ee006c0438ca48013295401580fc800f03f418e801b195a020c382810f194a017409240058876006c0088005001202cc92980070006059c5674009800e065c001400782d600ac05780f7004e02ca002c001214d000e06180010006001c758800500d23ad2003c00702e2050c01c40038012000c70b4009800e002400f8021001e4312004c001000a3ac475a81691d41001e0008012800b001409c800706de0014043812e800f0dbc08e8005800a001c0e0803300120034714400982e2062471880170012031c0078c3e800f00040128001001643347348c8f002a021c5dc4005800a001c03090ce800f001c02480050032007c010c04901a230da00cc0051d5e0c1c00c400780c2001c0148114800f003c002800701c637d2003c029000d003600d80a0800f0a74789400580b200140148037022a2ad4757400580920164002800d2266001a006c0e70091001e75780b3187a001c78840059f9e0e8c423809a800700fc0244001800200844148001001a0014001800106f60082002c001024a0082001c005019900060018021000205c40ff800301a20082001c0210002018402280170022000c0168e51176a2c5c0398022805b0084001801700c2000405781010542)) (q (ReplayFast.packedGroup 1 0x4001801f00360a740688c010056333a004c00700020a740a94007824200160308005000702740248037063d000600380030616000400e8048800f) (ReplayFast.packedGroup 0 0x48007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28888 : (runProg 6 (evenMask 217) (s28888,get4 s28888 0) p28888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h29 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h115 h119 h125 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s28888 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4198,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1212 32),Z5491,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),(R (R Z7052 u74 74) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,(R (R Z7510 u82 82) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨(R u96 Z1445 96),(R (R Z6490 u85 85) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2234,(R (R Z7210 u74 74) u82 82),Z2234,Z2234⟩,⟨Z3434,Z7615,Z3434,Z3434⟩⟩,⟨⟨Z600,Z4686,Z600,Z600⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6794 u82 82) u85 85),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2429 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3699,Z7739,Z3699,Z3699⟩⟩,⟨⟨Z894,Z5067,Z894,Z894⟩,⟨Z1919,(R (R Z6905 u74 74) u85 85),Z1919,Z1919⟩,⟨Z2754,(R (R Z7399 u82 82) u85 85),Z2754,Z2754⟩,Z3992⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨(R u29 Z1255 29),(R Z6034 u74 74),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2125,(R Z7085 u82 82),Z2125,Z2125⟩,⟨Z3093,(R Z7528 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z383,Z4454,Z383,Z383⟩,⟨(R u29 Z1486 29),Z6713,(R u29 Z1486 29),(R u29 Z1486 29)⟩,⟨(R u48 Z2261 48),(R (R Z7228 u74 74) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3509,(R Z7643 u85 85),Z3509,Z3509⟩⟩,⟨⟨Z657,Z4754,Z657,Z657⟩,⟨(R (R Z1787 u3 3) u33 33),Z6811,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2467 48),Z7329,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3762⟩,⟨⟨Z993,Z5183,Z993,Z993⟩,⟨Z1954,(R Z6946 u82 82),Z1954,Z1954⟩,⟨(R u119 Z2823 119),(R Z7426 u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4294,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6194 u74 74),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2165,Z7147,Z2165,Z2165⟩,⟨Z3202,(R (R Z7551 u82 82) u125 125),Z3202,Z3202⟩⟩,⟨⟨Z471,Z4554,Z471,Z471⟩,⟨(R u32 (R u29 Z1573 29) 32),Z6740,(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨Z2312,(R Z7248 u74 74),Z2312,Z2312⟩,⟨Z3560,(R Z7676 u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4904,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1844,(R Z6832 u89 89),Z1844,Z1844⟩,⟨(R u113 Z2520 113),(R Z7346 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3829⟩,⟨⟨(R u29 Z1044 29),Z5217,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2001 u55 55),(R (R Z6971 u85 85) u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2885,(R Z7452 u125 125),Z2885,Z2885⟩,Z4090⟩⟩,⟨⟨⟨Z293,Z4346,Z293,Z293⟩,⟨(R Z1408 u89 89),(R Z6351 u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2212,(R (R Z7190 u74 74) u85 85),Z2212,Z2212⟩,⟨Z3337,(R Z7579 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z544,Z4614,Z544,Z544⟩,⟨(R u32 Z1634 32),(R Z6762 u74 74),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2351 48),(R Z7273 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3651,(R Z7703 u89 89),Z3651,Z3651⟩⟩,⟨⟨Z768,Z4929,Z768,Z768⟩,⟨Z1864,Z6863,Z1864,Z1864⟩,⟨(R (R Z2677 u114 114) u115 115),Z7368,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3870⟩,⟨⟨Z1148,Z5253,Z1148,Z1148⟩,⟨(R u119 Z2023 119),(R Z7008 u125 125),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2991,(R Z7492 u82 82),Z2991,Z2991⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1219 32),Z5592,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),(R Z7057 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,(R (R Z7514 u82 82) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z341,Z4424,Z341,Z341⟩,⟨(R u96 Z1452 96),(R Z6501 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,(R (R Z7215 u74 74) u85 85),Z2239,Z2239⟩,⟨Z3452,(R Z7622 u125 125),Z3452,Z3452⟩⟩,⟨⟨Z616,Z4710,Z616,Z616⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6798 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7313 u82 82),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3706,Z7752,Z3706,Z3706⟩⟩,⟨⟨Z936,Z5071,Z936,Z936⟩,⟨Z1924,(R Z6909 u74 74),Z1924,Z1924⟩,⟨Z2774,(R Z7404 u82 82),Z2774,Z2774⟩,Z4002⟩⟩,⟨⟨⟨Z160,Z4264,Z160,Z160⟩,⟨Z1315,Z6065,Z1315,Z1315⟩,⟨Z2133,(R (R Z7094 u82 82) u125 125),Z2133,Z2133⟩,⟨(R Z3100 u128 128),(R Z7533 u82 82),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z391,Z4476,Z391,Z391⟩,⟨(R u32 (R u29 Z1523 29) 32),Z6718,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨(R u112 Z2275 112),(R (R Z7233 u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3521,(R Z7649 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R Z667 u93 93),Z4762,(R Z667 u93 93),(R Z667 u93 93)⟩,⟨Z1796,Z6816,Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R Z7333 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3767⟩,⟨⟨Z1014,Z5198,Z1014,Z1014⟩,⟨Z1962,(R Z6950 u82 82),Z1962,Z1962⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7432 u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4314,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1374,(R Z6227 u74 74),Z1374,Z1374⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7175 u74 74),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R Z7560 u82 82) u125 125),(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z475,Z4564,Z475,Z475⟩,⟨(R u32 Z1578 32),(R Z6748 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2318,(R Z7252 u74 74),Z2318,Z2318⟩,⟨Z3572,(R Z7688 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z735,Z4911,Z735,Z735⟩,⟨Z1848,(R Z6837 u89 89),Z1848,Z1848⟩,⟨Z2646,(R (R Z7352 u89 89) u125 125),Z2646,Z2646⟩,Z3848⟩,⟨⟨Z1102,Z5225,Z1102,Z1102⟩,⟨(R u119 Z2009 119),(R Z6975 u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2933 113),(R Z7460 u125 125),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4100⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4354,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1412 u89 89),(R Z6362 u82 82),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2219,(R Z7194 u74 74),Z2219,Z2219⟩,⟨Z3392,Z7588,Z3392,Z3392⟩⟩,⟨⟨Z557,Z4634,Z557,Z557⟩,⟨(R u32 Z1640 32),(R Z6767 u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),(R Z7284 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3660,(R Z7710 u89 89),Z3660,Z3660⟩⟩,⟨⟨Z774,Z4962,Z774,Z774⟩,⟨Z1868,(R Z6873 u125 125),Z1868,Z1868⟩,⟨(R u49 Z2687 49),Z7375,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3877⟩,⟨⟨(R Z1172 u55 55),Z5287,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u48 Z2035 48),(R Z7030 u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2997 u114 114),(R Z7496 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4222,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1235 96),Z5883,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z7065,Z2083,Z2083⟩,⟨Z3078,(R (R Z7519 u82 82) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z349 u67 67),Z4436,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u29 Z1473 29),Z6557,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u48 Z2243 48),(R Z7219 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3465,(R (R Z7634 u85 85) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z622,Z4734,Z622,Z622⟩,⟨(R u2 Z1730 2),(R Z6803 u82 82),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7319 u82 82) u125 125),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3733,Z7771,Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5110,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1931,(R (R Z6916 u74 74) u125 125),Z1931,Z1931⟩,⟨(R Z2781 u114 114),(R Z7412 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4022⟩⟩,⟨⟨⟨Z186,Z4276,Z186,Z186⟩,⟨Z1328,Z6137,Z1328,Z1328⟩,⟨Z2138,(R (R Z7117 u85 85) u125 125),Z2138,Z2138⟩,⟨(R u29 Z3115 29),(R (R Z7538 u82 82) u125 125),(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨Z403,Z4486,Z403,Z403⟩,⟨(R u32 Z1534 32),Z6726,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3533,(R Z7653 u85 85),Z3533,Z3533⟩⟩,⟨⟨Z671,Z4770,Z671,Z671⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6820 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),(R Z7337 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3774⟩,⟨⟨Z1034,Z5203,Z1034,Z1034⟩,⟨(R Z1971 u110 110),(R Z6957 u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2865 u55 55),(R Z7437 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4070⟩⟩,⟨⟨⟨Z263,Z4324,Z263,Z263⟩,⟨Z1380,(R Z6290 u125 125),Z1380,Z1380⟩,⟨Z2189,(R Z7179 u74 74),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7568 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z518,Z4574,Z518,Z518⟩,⟨(R u96 Z1606 96),(R (R Z6752 u74 74) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,(R Z7257 u74 74),Z2336,Z2336⟩,⟨Z3616,(R Z7692 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z748,Z4916,Z748,Z748⟩,⟨Z1853,Z6843,Z1853,Z1853⟩,⟨(R (R Z2651 u50 50) u51 51),Z7359,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3858⟩,⟨⟨Z1121,Z5233,Z1121,Z1121⟩,⟨(R u119 Z2015 119),(R Z6984 u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2959,(R Z7473 u125 125),Z2959,Z2959⟩,Z4110⟩⟩,⟨⟨⟨Z309,Z4374,Z309,Z309⟩,⟨(R u32 Z1419 32),(R Z6381 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R (R Z7202 u74 74) u82 82),Z2226,Z2226⟩,⟨Z3397,Z7594,Z3397,Z3397⟩⟩,⟨⟨(R Z563 u67 67),Z4652,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1645 96),Z6771,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,(R Z7295 u85 85),Z2401,Z2401⟩,⟨Z3672,(R Z7720 u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5057,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,(R Z6884 u74 74),Z1873,Z1873⟩,⟨(R u49 Z2700 49),Z7381,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3974⟩,⟨⟨(R u119 Z1192 119),Z5303,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2044 48),(R (R Z7041 u74 74) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4234,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1242 96),(R Z5987 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7081 u125 125),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3086,(R Z7523 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z377,Z4446,Z377,Z377⟩,⟨(R u29 Z1482 29),Z6641,(R u29 Z1482 29),(R u29 Z1482 29)⟩,⟨(R u48 Z2254 48),(R Z7224 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3500,(R (R Z7638 u85 85) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z646,Z4738,Z646,Z646⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6807 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2460 48),Z7324,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3758,(R Z7802 u125 125),Z3758,Z3758⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5160,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1948,(R Z6934 u85 85),Z1948,Z1948⟩,⟨(R Z2786 u114 114),(R Z7422 u125 125),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4286,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6178 u74 74) u82 82),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2156,Z7131,Z2156,Z2156⟩,⟨Z3166,(R Z7544 u82 82),Z3166,Z3166⟩⟩,⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1558 96),Z6735,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,(R (R Z7243 u74 74) u89 89),Z2295,Z2295⟩,⟨Z3542,(R Z7662 u85 85),Z3542,Z3542⟩⟩,⟨⟨Z695,Z4777,Z695,Z695⟩,⟨Z1828,(R (R Z6828 u85 85) u125 125),Z1828,Z1828⟩,⟨(R u113 Z2516 113),(R (R Z7342 u85 85) u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨(R Z1038 u82 82),Z5213,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1988,Z6962,Z1988,Z1988⟩,⟨(R u119 Z2870 119),(R (R Z7443 u89 89) u125 125),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4082⟩⟩,⟨⟨⟨Z277,Z4336,Z277,Z277⟩,⟨Z1396,(R Z6306 u89 89),Z1396,Z1396⟩,⟨Z2204,(R Z7185 u74 74),Z2204,Z2204⟩,⟨Z3328,(R Z7575 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4598,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6756 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7263 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3620,(R Z7697 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z763,Z4922,Z763,Z763⟩,⟨Z1858,Z6851,Z1858,Z1858⟩,⟨Z2673,Z7363,Z2673,Z2673⟩,Z3863⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5240,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u119 Z2019 119),Z6994,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2973,(R Z7488 u125 125),Z2973,Z2973⟩,Z4124⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4390,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z6413,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R (R Z7206 u74 74) u82 82),Z2230,Z2230⟩,⟨Z3428,Z7603,Z3428,Z3428⟩⟩,⟨⟨Z588,Z4666,Z588,Z588⟩,⟨(R u96 Z1650 96),(R Z6781 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z7305,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3680,(R Z7730 u89 89),Z3680,Z3680⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5063,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6901 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2734,Z7395,Z2734,Z2734⟩,Z3982⟩,⟨⟨(R u32 Z1203 32),Z5436,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),(R Z7045 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3028,(R (R Z7505 u82 82) u85 85),Z3028,Z3028⟩,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1215 32),Z5492,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z7053,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u127 Z3044 127),(R (R (R Z7511 u82 82) u85 85) u125 125),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z335,Z4410,Z335,Z335⟩,⟨(R u96 Z1446 96),(R Z6493 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R (R Z7212 u74 74) u82 82),Z2235,Z2235⟩,⟨Z3436,Z7616,Z3436,Z3436⟩⟩,⟨⟨(R Z612 u74 74),Z4694,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6795 u82 82) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7310 u82 82),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3701,(R Z7740 u125 125),Z3701,Z3701⟩⟩,⟨⟨(R u2 Z895 2),Z5068,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1920,(R (R Z6906 u74 74) u89 89),Z1920,Z1920⟩,⟨(R Z2759 u50 50),(R (R Z7400 u82 82) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3994⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4258,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6035 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2128,(R Z7089 u82 82),Z2128,Z2128⟩,⟨Z3094,(R (R Z7530 u82 82) u125 125),Z3094,Z3094⟩⟩,⟨⟨Z385,Z4458,Z385,Z385⟩,⟨(R u32 (R u29 Z1520 29) 32),(R Z6714 u74 74),(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨(R u112 Z2269 112),(R (R Z7229 u74 74) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3510,(R Z7644 u85 85),Z3510,Z3510⟩⟩,⟨⟨Z659,Z4758,Z659,Z659⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6812,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z7330,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3763⟩,⟨⟨Z999,Z5184,Z999,Z999⟩,⟨Z1956,(R (R Z6947 u82 82) u85 85),Z1956,Z1956⟩,⟨(R u127 (R u119 Z2827 119) 127),(R Z7427 u85 85),(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4298,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R Z6201 u74 74),Z1360,Z1360⟩,⟨Z2170,Z7155,Z2170,Z2170⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),(R Z7555 u82 82),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z472,Z4556,Z472,Z472⟩,⟨(R u32 (R u29 Z1574 29) 32),Z6742,(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨Z2313,(R Z7249 u74 74),Z2313,Z2313⟩,⟨Z3561,(R (R Z7677 u85 85) u125 125),Z3561,Z3561⟩⟩,⟨⟨(R Z721 u110 110),Z4906,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1845,(R Z6833 u89 89),Z1845,Z1845⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7348 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3830⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5218,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z2002 u55 55),(R Z6972 u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2892 u128 128),Z7453,(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4092⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4348,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1409 u89 89),(R (R Z6353 u82 82) u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2214,(R (R Z7191 u74 74) u89 89),Z2214,Z2214⟩,⟨Z3339,(R Z7582 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z545,Z4622,Z545,Z545⟩,⟨(R u32 Z1636 32),(R (R Z6763 u74 74) u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),(R Z7275 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3654,(R (R Z7704 u89 89) u125 125),Z3654,Z3654⟩⟩,⟨⟨Z771,Z4932,Z771,Z771⟩,⟨Z1865,Z6869,Z1865,Z1865⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7369 u125 125),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3874⟩,⟨⟨Z1149,Z5271,Z1149,Z1149⟩,⟨Z2025,Z7011,Z2025,Z2025⟩,⟨(R Z2993 u114 114),(R Z7493 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4214,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5641,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z7061,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3073,(R (R Z7515 u82 82) u89 89),Z3073,Z3073⟩⟩,⟨⟨Z346,Z4430,Z346,Z346⟩,⟨(R u96 Z1456 96),Z6533,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,(R (R Z7216 u74 74) u89 89),Z2240,Z2240⟩,⟨Z3454,(R Z7626 u125 125),Z3454,Z3454⟩⟩,⟨⟨(R Z617 u74 74),Z4714,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1712,(R Z6799 u82 82),Z1712,Z1712⟩,⟨(R u112 Z2434 112),(R Z7314 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3708,(R Z7753 u125 125),Z3708,Z3708⟩⟩,⟨⟨Z941,Z5083,Z941,Z941⟩,⟨Z1925,(R Z6910 u74 74),Z1925,Z1925⟩,⟨Z2775,(R Z7408 u82 82),Z2775,Z2775⟩,Z4010⟩⟩,⟨⟨⟨Z161,Z4266,Z161,Z161⟩,⟨Z1316,Z6081,Z1316,Z1316⟩,⟨Z2134,(R Z7096 u89 89),Z2134,Z2134⟩,⟨(R Z3101 u128 128),(R Z7534 u82 82),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z392,Z4478,Z392,Z392⟩,⟨(R u32 Z1530 32),Z6721,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),(R (R Z7235 u74 74) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3524,(R Z7650 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R Z668 u93 93),Z4763,(R Z668 u93 93),(R Z668 u93 93)⟩,⟨(R Z1812 u115 115),(R Z6817 u125 125),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2476 112),(R Z7334 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3769⟩,⟨⟨Z1015,Z5200,Z1015,Z1015⟩,⟨Z1963,(R Z6951 u82 82),Z1963,Z1963⟩,⟨Z2840,(R (R Z7433 u85 85) u125 125),Z2840,Z2840⟩,Z4064⟩⟩,⟨⟨⟨Z247,Z4316,Z247,Z247⟩,⟨Z1375,(R Z6246 u85 85),Z1375,Z1375⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7176 u74 74) u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u127 (R u119 Z3254 119) 127),(R (R Z7565 u82 82) u125 125),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z478,Z4566,Z478,Z478⟩,⟨(R u96 Z1603 96),(R Z6749 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2319,(R Z7254 u74 74),Z2319,Z2319⟩,⟨Z3613,(R Z7689 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z737,Z4912,Z737,Z737⟩,⟨Z1850,(R (R Z6838 u89 89) u125 125),Z1850,Z1850⟩,⟨Z2647,Z7353,Z2647,Z2647⟩,Z3852⟩,⟨⟨Z1105,Z5226,Z1105,Z1105⟩,⟨Z2010,(R Z6977 u85 85),Z2010,Z2010⟩,⟨(R (R Z2942 u89 89) u125 125),Z7466,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,Z4102⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4358,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1413,(R Z6365 u82 82),Z1413,Z1413⟩,⟨Z2223,(R Z7196 u74 74),Z2223,Z2223⟩,⟨Z3393,Z7589,Z3393,Z3393⟩⟩,⟨⟨(R Z559 u67 67),Z4638,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1642 32),(R Z6768 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R (R Z7286 u74 74) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3663,(R (R Z7711 u89 89) u125 125),Z3663,Z3663⟩⟩,⟨⟨Z775,Z4979,Z775,Z775⟩,⟨Z1869,(R Z6877 u125 125),Z1869,Z1869⟩,⟨(R u49 Z2688 49),(R Z7376 u125 125),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3878⟩,⟨⟨(R Z1173 u55 55),Z5292,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2038 48),(R Z7037 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2998 u114 114),(R Z7498 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4226,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1236 96),(R Z5962 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z7066,Z2084,Z2084⟩,⟨Z3080,(R (R Z7520 u82 82) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z351 u67 67),Z4438,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u29 Z1475 29),Z6569,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u48 Z2247 48),(R Z7220 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3467,(R (R Z7635 u85 85) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u29 Z628 29),Z4735,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨Z1749,(R Z6804 u82 82),Z1749,Z1749⟩,⟨(R u48 Z2456 48),(R Z7320 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3739,(R Z7775 u125 125),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5122,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1934,(R Z6918 u82 82),Z1934,Z1934⟩,⟨(R Z2782 u114 114),Z7414,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4026⟩⟩,⟨⟨⟨Z187,Z4278,Z187,Z187⟩,⟨Z1329,Z6145,Z1329,Z1329⟩,⟨Z2144,(R Z7125 u89 89),Z2144,Z2144⟩,⟨(R u29 Z3125 29),(R Z7539 u82 82),(R u29 Z3125 29),(R u29 Z3125 29)⟩⟩,⟨⟨Z404,Z4490,Z404,Z404⟩,⟨(R u32 Z1535 32),(R Z6731 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3534,(R Z7655 u85 85),Z3534,Z3534⟩⟩,⟨⟨Z676,Z4771,Z676,Z676⟩,⟨Z1818,(R Z6821 u85 85),Z1818,Z1818⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),(R Z7338 u85 85),(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,Z3793⟩,⟨⟨Z1035,Z5206,Z1035,Z1035⟩,⟨(R Z1972 u110 110),(R (R Z6958 u82 82) u125 125),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2866,(R Z7439 u89 89),Z2866,Z2866⟩,Z4072⟩⟩,⟨⟨⟨Z267,Z4330,Z267,Z267⟩,⟨Z1383,(R Z6293 u82 82),Z1383,Z1383⟩,⟨Z2191,(R Z7180 u74 74),Z2191,Z2191⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7569 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z519,Z4578,Z519,Z519⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z6753 u74 74) u89 89),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2339,(R Z7258 u74 74),Z2339,Z2339⟩,⟨Z3617,(R Z7694 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z749,Z4918,Z749,Z749⟩,⟨Z1854,Z6846,Z1854,Z1854⟩,⟨(R (R Z2652 u50 50) u51 51),Z7360,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3860⟩,⟨⟨Z1137,Z5235,Z1137,Z1137⟩,⟨Z2016,(R Z6987 u89 89),Z2016,Z2016⟩,⟨Z2962,(R Z7478 u125 125),Z2962,Z2962⟩,Z4114⟩⟩,⟨⟨⟨Z310,Z4382,Z310,Z310⟩,⟨(R u32 Z1424 32),(R Z6393 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2227,(R (R (R Z7203 u74 74) u82 82) u85 85),Z2227,Z2227⟩,⟨Z3399,(R Z7596 u125 125),Z3399,Z3399⟩⟩,⟨⟨(R Z564 u67 67),Z4654,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1646 96),Z6773,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),(R Z7296 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3674,(R Z7721 u89 89),Z3674,Z3674⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5058,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1892 u33 33),(R Z6887 u82 82),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7382 u125 125),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3976⟩,⟨⟨(R u119 Z1193 119),Z5304,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2045 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7502 u82 82) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4236,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u96 Z1244 96),Z6005,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z7082 u82 82),Z2110,Z2110⟩,⟨Z3087,(R Z7524 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z378,Z4448,Z378,Z378⟩,⟨(R u29 Z1483 29),(R Z6649 u125 125),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u48 Z2255 48),(R Z7225 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3503,(R (R Z7640 u85 85) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z648,Z4746,Z648,Z648⟩,⟨(R (R Z1763 u66 66) u114 114),Z6808,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2462 48),Z7325,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3759,(R Z7811 u125 125),Z3759,Z3759⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5167,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1950,(R Z6935 u89 89),Z1950,Z1950⟩,⟨(R u119 Z2816 119),(R (R Z7423 u85 85) u89 89),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z4042⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4288,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6183 u74 74),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2158,Z7132,Z2158,Z2158⟩,⟨Z3181,(R (R Z7545 u82 82) u125 125),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z450 65),Z4498,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1559 96),(R Z6737 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2300,(R (R Z7245 u74 74) u89 89),Z2300,Z2300⟩,⟨Z3543,(R (R Z7666 u85 85) u125 125),Z3543,Z3543⟩⟩,⟨⟨Z697,Z4778,Z697,Z697⟩,⟨Z1834,(R Z6829 u89 89),Z1834,Z1834⟩,⟨(R u113 Z2517 113),(R Z7343 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3826⟩,⟨⟨(R Z1039 u82 82),Z5214,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1990,Z6966,Z1990,Z1990⟩,⟨(R u119 Z2872 119),Z7445,(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z4084⟩⟩,⟨⟨⟨Z287,Z4338,Z287,Z287⟩,⟨Z1404,Z6313,Z1404,Z1404⟩,⟨Z2205,(R Z7186 u74 74),Z2205,Z2205⟩,⟨Z3331,(R Z7576 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4602,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),(R Z6757 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7264 u74 74) u125 125),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3644,(R Z7698 u89 89),Z3644,Z3644⟩⟩,⟨⟨Z764,Z4923,Z764,Z764⟩,⟨Z1859,Z6857,Z1859,Z1859⟩,⟨Z2674,Z7364,Z2674,Z2674⟩,Z3864⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5241,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u119 Z2020 119),Z6996,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2978,(R (R Z7489 u82 82) u85 85),Z2978,Z2978⟩,Z4126⟩⟩,⟨⟨⟨Z328,Z4394,Z328,Z328⟩,⟨(R u32 Z1432 32),Z6425,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R (R Z7207 u74 74) u82 82),Z2231,Z2231⟩,⟨Z3430,(R Z7604 u125 125),Z3430,Z3430⟩⟩,⟨⟨Z590,Z4674,Z590,Z590⟩,⟨(R u96 Z1652 96),Z6787,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),(R Z7306 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3683,(R (R Z7732 u89 89) u125 125),Z3683,Z3683⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5064,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,(R Z6902 u74 74),Z1899,Z1899⟩,⟨Z2748,(R Z7396 u125 125),Z2748,Z2748⟩,Z3984⟩,⟨⟨(R u32 Z1206 32),Z5440,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),(R Z7046 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3029,(R (R Z7506 u82 82) u85 85),Z3029,Z3029⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1216 32),Z5495,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z7055,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3049 u115 115),(R (R Z7512 u82 82) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z336,Z4414,Z336,Z336⟩,⟨(R u96 Z1450 96),(R Z6495 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R (R Z7213 u74 74) u82 82),Z2236,Z2236⟩,⟨Z3437,(R Z7617 u125 125),Z3437,Z3437⟩⟩,⟨⟨(R Z613 u74 74),Z4698,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6796 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),(R Z7311 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3703,Z7741,Z3703,Z3703⟩⟩,⟨⟨(R u2 Z897 2),Z5069,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1922,(R Z6907 u74 74),Z1922,Z1922⟩,⟨Z2762,(R Z7402 u82 82),Z2762,Z2762⟩,Z3996⟩⟩,⟨⟨⟨Z158,Z4260,Z158,Z158⟩,⟨Z1309,(R Z6045 u82 82),Z1309,Z1309⟩,⟨Z2130,(R Z7090 u82 82),Z2130,Z2130⟩,⟨Z3098,(R Z7531 u82 82),Z3098,Z3098⟩⟩,⟨⟨Z386,Z4462,Z386,Z386⟩,⟨(R u32 (R u29 Z1521 29) 32),Z6715,(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨(R u112 Z2273 112),(R (R Z7230 u74 74) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3515,(R Z7645 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R Z665 u93 93),Z4760,(R Z665 u93 93),(R Z665 u93 93)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6813,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R Z7331 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3764⟩,⟨⟨Z1005,Z5185,Z1005,Z1005⟩,⟨Z1957,(R (R Z6948 u82 82) u89 89),Z1957,Z1957⟩,⟨(R u127 (R u119 Z2828 119) 127),(R Z7428 u85 85),(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4302,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1362,(R Z6205 u74 74),Z1362,Z1362⟩,⟨Z2176,Z7161,Z2176,Z2176⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7556 u82 82) u125 125),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u2 Z473 2),Z4558,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 (R u29 Z1575 29) 32),Z6743,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨Z2314,(R Z7250 u74 74),Z2314,Z2314⟩,⟨Z3564,(R (R Z7681 u85 85) u125 125),Z3564,Z3564⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4907,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1846,(R Z6834 u89 89),Z1846,Z1846⟩,⟨Z2628,(R Z7350 u89 89),Z2628,Z2628⟩,Z3831⟩,⟨⟨Z1095,Z5220,Z1095,Z1095⟩,⟨(R u119 Z2006 119),(R Z6973 u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2921 113),Z7454,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4094⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4350,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1410 u89 89),(R (R Z6357 u82 82) u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2217,(R Z7192 u74 74),Z2217,Z2217⟩,⟨Z3385,(R Z7583 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z548,Z4626,Z548,Z548⟩,⟨(R u32 Z1637 32),(R Z6765 u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2359 48),(R (R Z7277 u74 74) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3656,(R Z7705 u89 89),Z3656,Z3656⟩⟩,⟨⟨Z772,Z4933,Z772,Z772⟩,⟨Z1866,Z6871,Z1866,Z1866⟩,⟨Z2681,Z7372,Z2681,Z2681⟩,Z3875⟩,⟨⟨Z1159,Z5272,Z1159,Z1159⟩,⟨Z2030,Z7028,Z2030,Z2030⟩,⟨(R Z2994 u114 114),(R Z7494 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4216,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1229 96),Z5666,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z7062,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3075,(R (R Z7516 u82 82) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R Z347 u67 67),Z4432,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1457 96),Z6541,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,(R Z7217 u74 74),Z2241,Z2241⟩,⟨Z3456,Z7630,Z3456,Z3456⟩⟩,⟨⟨Z618,Z4722,Z618,Z618⟩,⟨Z1723,(R Z6800 u82 82),Z1723,Z1723⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7317 u82 82),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3716,(R Z7768 u125 125),Z3716,Z3716⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5097,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1929,(R Z6912 u74 74),Z1929,Z1929⟩,⟨Z2776,(R (R Z7410 u82 82) u125 125),Z2776,Z2776⟩,Z4014⟩⟩,⟨⟨⟨Z184,Z4268,Z184,Z184⟩,⟨Z1317,Z6129,Z1317,Z1317⟩,⟨Z2135,Z7101,Z2135,Z2135⟩,⟨(R Z3103 u128 128),(R Z7536 u82 82),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z398,Z4482,Z398,Z398⟩,⟨(R u32 Z1531 32),Z6722,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7237 u74 74) u85 85) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3525,(R (R Z7651 u85 85) u125 125),Z3525,Z3525⟩⟩,⟨⟨(R Z669 u93 93),Z4768,(R Z669 u93 93),(R Z669 u93 93)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6818 u85 85) u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),(R Z7335 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3771⟩,⟨⟨Z1021,Z5201,Z1021,Z1021⟩,⟨Z1966,(R Z6954 u82 82),Z1966,Z1966⟩,⟨(R Z2861 u55 55),(R Z7434 u89 89),(R Z2861 u55 55),(R Z2861 u55 55)⟩,Z4066⟩⟩,⟨⟨⟨Z261,Z4318,Z261,Z261⟩,⟨Z1376,Z6253,Z1376,Z1376⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7177 u74 74) u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u127 (R u119 Z3255 119) 127),(R (R Z7566 u82 82) u125 125),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u2 Z479 2),Z4568,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1604 96),(R (R Z6750 u74 74) u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,(R Z7255 u74 74),Z2332,Z2332⟩,⟨Z3614,(R Z7690 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z745,Z4913,Z745,Z745⟩,⟨Z1851,Z6839,Z1851,Z1851⟩,⟨Z2648,Z7355,Z2648,Z2648⟩,Z3854⟩,⟨⟨Z1114,Z5228,Z1114,Z1114⟩,⟨(R u119 Z2013 119),(R (R Z6981 u85 85) u125 125),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2946,(R Z7467 u125 125),Z2946,Z2946⟩,Z4104⟩⟩,⟨⟨⟨Z300,Z4362,Z300,Z300⟩,⟨(R u32 Z1414 32),(R Z6369 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,(R Z7199 u74 74),Z2224,Z2224⟩,⟨Z3394,Z7590,Z3394,Z3394⟩⟩,⟨⟨(R Z560 u67 67),Z4642,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1643 96),Z6769,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R (R Z7291 u74 74) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3665,(R Z7716 u89 89),Z3665,Z3665⟩⟩,⟨⟨Z777,Z4985,Z777,Z777⟩,⟨Z1870,(R Z6882 u125 125),Z1870,Z1870⟩,⟨(R u49 Z2698 49),Z7378,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3879⟩,⟨⟨(R u119 Z1184 119),Z5293,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2039 48),(R (R Z7039 u74 74) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R Z7499 u82 82),Z2999,Z2999⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4228,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1238 96),(R Z5974 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7067 u125 125),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3081,(R (R (R Z7521 u82 82) u89 89) u125 125),Z3081,Z3081⟩⟩,⟨⟨(R Z352 u67 67),Z4442,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u29 Z1476 29),Z6581,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u48 Z2249 48),(R Z7221 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3496,(R (R Z7636 u85 85) u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u29 Z634 29),Z4736,(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R Z1759 u114 114),(R (R Z6805 u82 82) u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2457 48),(R Z7321 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3741,Z7780,Z3741,Z3741⟩⟩,⟨⟨Z967,Z5133,Z967,Z967⟩,⟨Z1943,Z6923,Z1943,Z1943⟩,⟨(R Z2783 u114 114),Z7415,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4030⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4280,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1330,Z6149,Z1330,Z1330⟩,⟨Z2145,(R Z7126 u89 89),Z2145,Z2145⟩,⟨(R (R Z3126 u57 57) u63 63),(R Z7541 u82 82),(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩⟩,⟨⟨Z405,Z4492,Z405,Z405⟩,⟨(R u96 Z1556 96),Z6732,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3536,(R (R Z7659 u85 85) u125 125),Z3536,Z3536⟩⟩,⟨⟨Z692,Z4774,Z692,Z692⟩,⟨Z1821,(R Z6823 u85 85),Z1821,Z1821⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7340 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3794⟩,⟨⟨(R Z1036 u82 82),Z5208,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1976 u110 110),(R Z6959 u85 85),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u119 Z2867 119),(R Z7441 u89 89),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4074⟩⟩,⟨⟨⟨Z275,Z4332,Z275,Z275⟩,⟨Z1394,(R Z6294 u82 82),Z1394,Z1394⟩,⟨Z2200,(R Z7181 u74 74),Z2200,Z2200⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7570 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z522,Z4590,Z522,Z522⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6754 u74 74),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7259 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3618,(R Z7695 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z761,Z4919,Z761,Z761⟩,⟨Z1856,Z6848,Z1856,Z1856⟩,⟨Z2671,(R Z7361 u125 125),Z2671,Z2671⟩,Z3861⟩,⟨⟨Z1141,Z5237,Z1141,Z1141⟩,⟨(R u119 Z2017 119),(R Z6989 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2965,(R Z7482 u125 125),Z2965,Z2965⟩,Z4116⟩⟩,⟨⟨⟨Z320,Z4384,Z320,Z320⟩,⟨(R u32 Z1425 32),(R (R Z6397 u82 82) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2228,Z2228⟩,⟨Z3424,Z7598,Z3424,Z3424⟩⟩,⟨⟨Z565,Z4658,Z565,Z565⟩,⟨(R u96 Z1648 96),Z6776,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z7301,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3675,(R Z7724 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5059,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6889 u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2713 113),Z7386,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3978⟩,⟨⟨(R u119 Z1194 119),Z5305,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2047 48),(R Z7043 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7503 u82 82) u85 85),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4238,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1245 96),(R Z6026 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2115,(R (R Z7083 u82 82) u85 85),Z2115,Z2115⟩,⟨Z3088,(R Z7525 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z379,Z4450,Z379,Z379⟩,⟨(R u29 Z1484 29),(R Z6670 u125 125),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u48 Z2259 48),(R (R Z7226 u74 74) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3505,(R (R Z7641 u85 85) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z651,Z4749,Z651,Z651⟩,⟨Z1765,Z6809,Z1765,Z1765⟩,⟨(R u48 Z2463 48),Z7326,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3760,Z7820,Z3760,Z3760⟩⟩,⟨⟨Z989,Z5173,Z989,Z989⟩,⟨Z1951,Z6936,Z1951,Z1951⟩,⟨(R u127 (R u119 Z2821 119) 127),(R Z7424 u85 85),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩,Z4050⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4290,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6185 u74 74) u85 85),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2162,Z7137,Z2162,Z2162⟩,⟨Z3182,(R Z7549 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4502,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1560 96),Z6738,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2304,(R (R Z7246 u74 74) u89 89),Z2304,Z2304⟩,⟨Z3555,(R Z7670 u85 85),Z3555,Z3555⟩⟩,⟨⟨Z705,Z4779,Z705,Z705⟩,⟨Z1840,(R Z6830 u89 89),Z1840,Z1840⟩,⟨(R u113 Z2518 113),(R Z7344 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3827⟩,⟨⟨Z1040,Z5215,Z1040,Z1040⟩,⟨Z1992,Z6969,Z1992,Z1992⟩,⟨(R u119 Z2873 119),Z7446,(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z4086⟩⟩,⟨⟨⟨Z288,Z4342,Z288,Z288⟩,⟨Z1406,Z6317,Z1406,Z1406⟩,⟨Z2206,(R (R Z7187 u74 74) u125 125),Z2206,Z2206⟩,⟨Z3333,(R (R Z7577 u85 85) u125 125),Z3333,Z3333⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4606,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1630 32),(R Z6758 u74 74),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2349 48),(R Z7269 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3647,(R Z7699 u89 89),Z3647,Z3647⟩⟩,⟨⟨Z765,Z4924,Z765,Z765⟩,⟨Z1860,Z6858,Z1860,Z1860⟩,⟨(R (R Z2675 u114 114) u115 115),Z7365,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3866⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5242,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2021,(R Z7000 u125 125),Z2021,Z2021⟩,⟨Z2984,(R (R Z7490 u82 82) u89 89),Z2984,Z2984⟩,Z4130⟩⟩,⟨⟨⟨Z329,Z4398,Z329,Z329⟩,⟨(R u96 Z1440 96),Z6429,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R Z7208 u74 74) u82 82),Z2232,Z2232⟩,⟨Z3432,Z7605,Z3432,Z3432⟩⟩,⟨⟨Z591,Z4678,Z591,Z591⟩,⟨(R u96 Z1653 96),(R Z6792 u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R Z7307 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3684,Z7734,Z3684,Z3684⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5065,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1911,(R (R Z6903 u74 74) u82 82),Z1911,Z1911⟩,⟨Z2749,(R Z7397 u125 125),Z2749,Z2749⟩,Z3986⟩,⟨⟨(R u32 Z1209 32),Z5441,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z7048 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u127 Z3031 127),(R (R Z7507 u82 82) u85 85),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1218 32),Z5506,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z7056 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,(R (R Z7513 u82 82) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z340,Z4422,Z340,Z340⟩,⟨(R u96 Z1451 96),(R Z6497 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,(R (R (R Z7214 u74 74) u82 82) u125 125),Z2237,Z2237⟩,⟨Z3451,Z7621,Z3451,Z3451⟩⟩,⟨⟨(R Z614 u74 74),Z4702,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6797 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2432 112),(R Z7312 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3704,(R Z7747 u125 125),Z3704,Z3704⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5070,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1923,(R Z6908 u74 74),Z1923,Z1923⟩,⟨Z2768,(R Z7403 u82 82),Z2768,Z2768⟩,Z3998⟩⟩,⟨⟨⟨Z159,Z4262,Z159,Z159⟩,⟨Z1312,(R Z6046 u82 82),Z1312,Z1312⟩,⟨Z2131,(R Z7092 u82 82),Z2131,Z2131⟩,⟨(R Z3099 u128 128),(R Z7532 u82 82),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z389,Z4474,Z389,Z389⟩,⟨(R u32 (R u29 Z1522 29) 32),(R Z6717 u82 82),(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨(R u112 Z2274 112),(R (R Z7231 u74 74) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3519,(R Z7647 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z666,Z4761,Z666,Z666⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6815,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z7332 u85 85) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3765⟩,⟨⟨Z1010,Z5194,Z1010,Z1010⟩,⟨Z1960,(R Z6949 u82 82),Z1960,Z1960⟩,⟨(R u127 (R u119 Z2833 119) 127),(R Z7429 u85 85),(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4306,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,(R Z6221 u74 74),Z1371,Z1371⟩,⟨(R Z2183 u110 110),(R (R Z7174 u74 74) u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R (R Z3207 u110 110) u125 125) u128 128),(R Z7558 u82 82),(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u2 Z474 2),Z4562,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1577 32),Z6745,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2315,(R Z7251 u74 74),Z2315,Z2315⟩,⟨Z3566,(R (R Z7687 u85 85) u125 125),Z3566,Z3566⟩⟩,⟨⟨Z724,Z4908,Z724,Z724⟩,⟨Z1847,(R Z6836 u89 89),Z1847,Z1847⟩,⟨Z2645,(R Z7351 u89 89),Z2645,Z2645⟩,Z3832⟩,⟨⟨Z1101,Z5222,Z1101,Z1101⟩,⟨Z2007,(R Z6974 u85 85),Z2007,Z2007⟩,⟨(R u113 Z2927 113),Z7459,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4098⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4352,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1411,(R (R Z6359 u82 82) u89 89),Z1411,Z1411⟩,⟨Z2218,(R Z7193 u74 74),Z2218,Z2218⟩,⟨Z3386,(R (R Z7587 u89 89) u125 125),Z3386,Z3386⟩⟩,⟨⟨Z550,Z4630,Z550,Z550⟩,⟨(R u32 Z1639 32),Z6766,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2360 48),(R Z7280 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3658,(R Z7707 u89 89),Z3658,Z3658⟩⟩,⟨⟨Z773,Z4935,Z773,Z773⟩,⟨Z1867,Z6872,Z1867,Z1867⟩,⟨(R u49 Z2686 49),Z7374,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3876⟩,⟨⟨Z1160,Z5280,Z1160,Z1160⟩,⟨(R u48 Z2032 48),Z7029,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2996 u114 114),(R Z7495 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4218,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u96 Z1232 96),Z5879,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2079,Z7063,Z2079,Z2079⟩,⟨Z3077,(R (R Z7517 u82 82) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z348 u67 67),Z4434,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1458 96),Z6543,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z7218 u74 74),Z2242,Z2242⟩,⟨Z3460,(R (R Z7633 u85 85) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u29 Z621 29),Z4733,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨(R u2 Z1725 2),(R Z6801 u82 82),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2436 112),(R Z7318 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3719,Z7769,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5103,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1930,(R Z6914 u74 74),Z1930,Z1930⟩,⟨Z2780,(R Z7411 u85 85),Z2780,Z2780⟩,Z4018⟩⟩,⟨⟨⟨Z185,Z4274,Z185,Z185⟩,⟨Z1327,Z6133,Z1327,Z1327⟩,⟨Z2136,(R Z7113 u85 85),Z2136,Z2136⟩,⟨(R Z3104 u128 128),(R Z7537 u82 82),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z401,Z4484,Z401,Z401⟩,⟨(R u32 Z1532 32),Z6725,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3528,(R Z7652 u85 85),Z3528,Z3528⟩⟩,⟨⟨(R Z670 u93 93),Z4769,(R Z670 u93 93),(R Z670 u93 93)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6819 u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),(R Z7336 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3773⟩,⟨⟨Z1025,Z5202,Z1025,Z1025⟩,⟨Z1969,(R Z6956 u82 82),Z1969,Z1969⟩,⟨(R Z2864 u55 55),(R Z7435 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4068⟩⟩,⟨⟨⟨Z262,Z4322,Z262,Z262⟩,⟨Z1377,Z6257,Z1377,Z1377⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7178 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7567 u85 85) u89 89),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z512,Z4570,Z512,Z512⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6751 u74 74),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2334,(R (R Z7256 u74 74) u125 125),Z2334,Z2334⟩,⟨Z3615,(R Z7691 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z747,Z4915,Z747,Z747⟩,⟨Z1852,Z6842,Z1852,Z1852⟩,⟨(R (R Z2650 u50 50) u51 51),Z7356,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3855⟩,⟨⟨Z1119,Z5230,Z1119,Z1119⟩,⟨Z2014,(R Z6982 u89 89),Z2014,Z2014⟩,⟨Z2958,Z7471,Z2958,Z2958⟩,Z4106⟩⟩,⟨⟨⟨Z308,Z4370,Z308,Z308⟩,⟨(R u32 Z1418 32),(R Z6373 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2225,(R (R Z7201 u74 74) u125 125),Z2225,Z2225⟩,⟨Z3395,Z7591,Z3395,Z3395⟩⟩,⟨⟨(R Z562 u67 67),Z4650,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1644 96),Z6770,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z7293 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3668,(R (R Z7717 u89 89) u125 125),Z3668,Z3668⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4996,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R Z6883 u125 125),Z1871,Z1871⟩,⟨(R u49 Z2699 49),Z7380,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3881⟩,⟨⟨Z1191,Z5298,Z1191,Z1191⟩,⟨(R u48 Z2041 48),(R Z7040 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,(R (R Z7500 u82 82) u125 125),Z3009,Z3009⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4230,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1241 96),Z5977,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7070 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3082,(R Z7522 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z375,Z4444,Z375,Z375⟩,⟨(R u29 Z1480 29),Z6609,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u48 Z2253 48),(R Z7222 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3498,(R (R Z7637 u85 85) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z645,Z4737,Z645,Z645⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6806 u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2458 48),Z7323,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3756,(R Z7781 u125 125),Z3756,Z3756⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5152,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1945,Z6933,Z1945,Z1945⟩,⟨(R Z2785 u114 114),Z7416,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4034⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4282,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1333,(R Z6174 u74 74),Z1333,Z1333⟩,⟨Z2146,Z7128,Z2146,Z2146⟩,⟨Z3163,(R Z7543 u82 82),Z3163,Z3163⟩⟩,⟨⟨(R u65 Z443 65),Z4494,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1557 96),(R Z6734 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,(R (R Z7242 u74 74) u89 89),Z2292,Z2292⟩,⟨Z3540,(R Z7660 u85 85),Z3540,Z3540⟩⟩,⟨⟨Z694,Z4775,Z694,Z694⟩,⟨Z1822,(R Z6824 u85 85),Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z7341 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3810⟩,⟨⟨(R Z1037 u82 82),Z5212,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1977,Z6961,Z1977,Z1977⟩,⟨(R u119 Z2869 119),(R Z7442 u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4076⟩⟩,⟨⟨⟨Z276,Z4334,Z276,Z276⟩,⟨Z1395,(R Z6302 u85 85),Z1395,Z1395⟩,⟨Z2203,(R Z7182 u74 74),Z2203,Z2203⟩,⟨Z3322,(R Z7572 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z531,Z4594,Z531,Z531⟩,⟨(R u32 Z1627 32),(R Z6755 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7262 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3619,(R (R Z7696 u89 89) u125 125),Z3619,Z3619⟩⟩,⟨⟨Z762,Z4921,Z762,Z762⟩,⟨Z1857,Z6850,Z1857,Z1857⟩,⟨Z2672,Z7362,Z2672,Z2672⟩,Z3862⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5239,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2018,(R (R Z6991 u89 89) u125 125),Z2018,Z2018⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7487 u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4122⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4386,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z6409,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,(R (R Z7205 u74 74) u82 82),Z2229,Z2229⟩,⟨Z3427,Z7599,Z3427,Z3427⟩⟩,⟨⟨Z567,Z4662,Z567,Z567⟩,⟨(R u96 Z1649 96),Z6777,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z7304,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3677,(R (R Z7726 u89 89) u125 125),Z3677,Z3677⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5060,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6896,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7391 u125 125),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3980⟩,⟨⟨(R Z1195 u85 85),Z5376,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2048 48),(R Z7044 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z3026 127),(R (R Z7504 u82 82) u85 85),(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4246,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1247 96),Z6029,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2116,(R (R Z7084 u82 82) u89 89),Z2116,Z2116⟩,⟨Z3092,(R Z7526 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z380,Z4452,Z380,Z380⟩,⟨(R u29 Z1485 29),(R Z6686 u125 125),(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨(R u48 Z2260 48),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3506,(R (R (R Z7642 u85 85) u89 89) u125 125),Z3506,Z3506⟩⟩,⟨⟨Z653,Z4751,Z653,Z653⟩,⟨Z1770,Z6810,Z1770,Z1770⟩,⟨(R u48 Z2464 48),Z7327,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3761⟩,⟨⟨Z992,Z5178,Z992,Z992⟩,⟨Z1953,(R Z6945 u125 125),Z1953,Z1953⟩,⟨(R u127 (R u119 Z2822 119) 127),(R Z7425 u85 85),(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4292,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6193 u74 74),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2164,(R Z7144 u125 125),Z2164,Z2164⟩,⟨Z3184,(R Z7550 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u2 Z470 2),Z4506,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1561 96),Z6739,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2309,(R (R (R Z7247 u74 74) u89 89) u125 125),Z2309,Z2309⟩,⟨Z3559,(R (R Z7672 u85 85) u125 125),Z3559,Z3559⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4782,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1843,(R Z6831 u89 89),Z1843,Z1843⟩,⟨(R u113 Z2519 113),(R Z7345 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3828⟩,⟨⟨(R Z1041 u82 82),Z5216,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1999,(R Z6970 u125 125),Z1999,Z1999⟩,⟨(R u119 Z2876 119),Z7450,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4088⟩⟩,⟨⟨⟨Z289,Z4344,Z289,Z289⟩,⟨(R Z1407 u89 89),(R Z6346 u125 125),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2209,(R (R Z7188 u74 74) u82 82),Z2209,Z2209⟩,⟨Z3335,(R Z7578 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z541,Z4610,Z541,Z541⟩,⟨(R u32 Z1633 32),(R Z6761 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),(R (R Z7271 u74 74) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3649,(R Z7702 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z767,Z4928,Z767,Z767⟩,⟨Z1863,(R Z6862 u125 125),Z1863,Z1863⟩,⟨(R (R Z2676 u114 114) u115 115),Z7367,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3868⟩,⟨⟨(R Z1147 u82 82),Z5248,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u119 Z2022 119),Z7004,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2985,(R Z7491 u82 82),Z2985,Z2985⟩,Z4134⟩⟩,⟨⟨⟨Z330,Z4402,Z330,Z330⟩,⟨(R u96 Z1444 96),(R Z6474 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R (R Z7209 u74 74) u82 82),Z2233,Z2233⟩,⟨Z3433,(R Z7611 u125 125),Z3433,Z3433⟩⟩,⟨⟨Z599,Z4682,Z599,Z599⟩,⟨(R u96 Z1655 96),(R Z6793 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R (R Z7308 u82 82) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3688,Z7735,Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5066,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1918,(R Z6904 u74 74),Z1918,Z1918⟩,⟨Z2750,(R Z7398 u82 82),Z2750,Z2750⟩,Z3990⟩,⟨⟨(R u32 Z1210 32),Z5450,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),(R Z7050 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3032 127),(R (R Z7509 u82 82) u85 85),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z4196⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28888 ok28888)
