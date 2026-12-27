import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s16793 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 137452510462026) (lf 90117) (lf 90117)) (lf 135252279746726) (lf 8523604055) (lf 1080943082922860560)) (node (lf 9961593105864873598986) (lf 1630279) (lf 200119438377004) (lf 1135019264605519939)) (node (lf 1279072875734867980) (lf 122609439694991) (lf 1144052860663513274) (lf 7748542312855034740744)) (node (lf 128105521160357) (lf 999917878962176198) (lf 3506487) (lf 1261594))) (node (node (lf 11074084997) (lf 8254873627) (lf 1827033) (lf 900812289283219496)) (node (lf 79724190736521) (lf 57729259986953) (lf 16846348531) (lf 1135026961187029059)) (node (lf 999903581552459918) (lf 14027448521) (lf 140204578889919) (lf 6051225687487578062860)) (node (lf 11879686309) (lf 14564368537) (lf 3227987) (lf 1622086))) (node (node (lf 84122371432583) (lf 12684992669) (lf 16443547813) (lf 1135001672419401772)) (node (lf 14295474309) (lf 12175256455500821782594) (lf 69826975031351) (lf 7896125290236420390952)) (node (lf 1026919682362613892) (lf 8929206034056162730178) (lf 3547567) (lf 9224263826554996965388)) (node (lf 7583703057) (lf 138003676356819) (lf 3260771) (lf 137455329034356))) (node (node (lf 5033385995) (lf 9371806279240076607646) (lf 1621361843598065704) (lf 1135007169977540662)) (node (lf 50031738740763) (lf 120960038027404) (lf 136905775325369) (lf 111059801817096)) (node (lf 22542605918217) (lf 16443449557) (lf 3178789) (lf 90169483231246)) (node (lf 3825639461) (lf 6241820749) (lf 3277175) (lf 115459861659686)))) (node (node (node (node (lf 1204357) (lf 137453047332946) (lf 1204357) (lf 1204357)) (lf 12416639145) (lf 14967070935) (lf 756690503801831452)) (node (lf 96217938927759) (lf 1468220762757849154) (lf 8523472943) (lf 981897981551394894)) (node (lf 103914386186381) (lf 999913480378728590) (lf 2072701) (lf 9002956938666584981512)) (node (lf 8560118009301034123428) (lf 1108007568553951430) (lf 3293511) (lf 1343524))) (node (node (lf 9597689991) (lf 16845889723) (lf 1777873) (lf 963862685005930536)) (node (lf 114908697043081) (lf 128107132035271) (lf 68727597867093) (lf 1117024657037197379)) (node (lf 29139809902597) (lf 16174948557) (lf 1148555360443547838) (lf 90169349013516)) (node (lf 12684992653) (lf 1794139) (lf 3391829) (lf 1998964))) (node (node (lf 92919001391241) (lf 4228309023) (lf 15638257831) (lf 927837185984978990)) (node (lf 954862087519273106) (lf 120410416455883) (lf 140204310421687) (lf 5239505895649074839560)) (node (lf 1324087980348211239) (lf 8929206034056095482002) (lf 3244303) (lf 90169483231246)) (node (lf 16174686383) (lf 138003676356763) (lf 3211625) (lf 115459056353306))) (node (node (lf 112711552868493) (lf 1564849) (lf 9150666052579048063144) (lf 963877535123947578)) (node (lf 10404369013426501148682) (lf 5436465227) (lf 1121530463204868280) (lf 84671522357256)) (node (lf 97318121824421) (lf 48934106587207) (lf 3326245) (lf 115458251046926)) (node (lf 16443187381) (lf 14832853197) (lf 3195259) (lf 137450094542886)))) (node (node (node (node (lf 1597587) (lf 137455329034356) (lf 1597587) (lf 1597587)) (lf 12416622745) (lf 14967038159) (lf 918821190502998046)) (node (lf 783713206245908614) (lf 127008023109831) (lf 925801) (lf 1080980466318344259)) (node (lf 990895282651873420) (lf 5436465229) (lf 139105067245757) (lf 7305550241306580729868)) (node (lf 8560118009301034107016) (lf 5973401625) (lf 3457353) (lf 137449960325156))) (node (node (lf 13355835527) (lf 8389107741) (lf 1990885) (lf 1134999473396146216)) (node (lf 936845489248256136) (lf 128107132035209) (lf 139104664576213) (lf 1144050653250650179)) (node (lf 1315079681447600132) (lf 16174948497) (lf 3195139) (lf 111060070252556)) (node (lf 11879702695) (lf 67626072629275) (lf 3318163) (lf 115462009143366))) (node (node (lf 7379454317793297612932) (lf 12819325087) (lf 1908841) (lf 1116988373153112110)) (node (lf 153937533927449) (lf 119860593516738) (lf 9372063017957968232630) (lf 7748263089678137262088)) (node (lf 96218610196615) (lf 12544308438262711230546) (lf 3408153) (lf 111060204470286)) (node (lf 11879653521) (lf 138003407790235) (lf 3162479) (lf 137449289236506))) (node (node (lf 918820095555379332) (lf 104466222612656) (lf 9150666052578913616040) (lf 1144016568389754938)) (node (lf 120409073868947) (lf 6375989323) (lf 69827243499579) (lf 111059801817096)) (node (lf 97318121824393) (lf 12618104422856315822150) (lf 3260711) (lf 137448483930126)) (node (lf 1499191) (lf 16980353237) (lf 3416479) (lf 127556637229126)))) (node (node (node (node (lf 2483101701) (lf 9003056058540317540434) (lf 2483101701) (lf 2483101701)) (lf 16711622809) (lf 14966972575) (lf 1080950779504255006)) (node (lf 927837191354310790) (lf 8486430125394151096454) (lf 16174940336) (lf 1135024762163740739)) (node (lf 105014032031887) (lf 5436448785) (lf 139104597278908) (lf 90169349013516)) (node (lf 1523884) (lf 16711885015) (lf 3260747) (lf 115459861659686))) (node (node (lf 22541129293829) (lf 16980091067) (lf 1990851) (lf 927836086473351212)) (node (lf 14161240211) (lf 1044949476249747592) (lf 9150688575524852891828) (lf 7600842270470639566876)) (node (lf 125906229502117) (lf 1522263958689046594) (lf 3293443) (lf 135249326424076)) (node (lf 11745419407) (lf 138003542139083) (lf 3514795) (lf 135253487173706))) (node (node (lf 1812045835) (lf 17114325175) (lf 66527500509225) (lf 981891933230809140)) (node (lf 119309428007049) (lf 114912724082829) (lf 2039929) (lf 7748272096877392019464)) (node (lf 1035927981128999046) (lf 14564368595) (lf 3391773) (lf 137448483930126)) (node (lf 20535754804) (lf 9224362949183415074970) (lf 3309935) (lf 108862657576996))) (node (node (lf 43431850270731) (lf 680003) (lf 8389238829) (lf 1135017065582231619)) (node (lf 981886983818403986) (lf 114912858300559) (lf 139105067229371) (lf 135249057988616)) (node (lf 128104447402121) (lf 122609976631495) (lf 3195187) (lf 7748542316153569624078)) (node (lf 135802102669479) (lf 16980353181) (lf 756683906732064784) (lf 115462277578826))))) (node (node (node (node (node (lf 548875) (lf 127557442535506) (lf 548875) (lf 548875)) (lf 135252682399910) (lf 6376054815) (lf 1134986279256612880)) (node (lf 87420906365063) (lf 47834058006599) (lf 8523751503) (lf 1144026463994478659)) (node (lf 10537361549) (lf 122609439662223) (lf 1144052860663316666) (lf 8560199052099731406856)) (node (lf 128104447385737) (lf 1108007568621101266) (lf 3350935) (lf 111061009776666))) (node (node (lf 1155205) (lf 12685107355) (lf 1827025) (lf 918841537642201128)) (node (lf 114908697059469) (lf 12101532535098593321030) (lf 16577880275) (lf 1135026965952036954)) (node (lf 122058542669966) (lf 16174948559) (lf 140204310257855) (lf 84671790792716)) (node (lf 11879686285) (lf 16711885001) (lf 3277139) (lf 1654858))) (node (node (lf 92919001325703) (lf 16980091053) (lf 134155989721252) (lf 1144008871808360492)) (node (lf 14295670941) (lf 12175202411205714526218) (lf 1684412239320891446) (lf 9298077839840896450600)) (node (lf 1026919682631049348) (lf 8043744303020015894674) (lf 3293449) (lf 8560199054298754662412)) (node (lf 11879702701) (lf 122610245066907) (lf 3309923) (lf 137455463252086))) (node (node (lf 1155085) (lf 1441185969646010416) (lf 128108474212521) (lf 1144014369366499382)) (node (lf 50031738707979) (lf 120960239378572) (lf 136905641238745) (lf 134149546344456)) (node (lf 57727112241189) (lf 16443482325) (lf 3195173) (lf 91268994875406)) (node (lf 7852171301) (lf 6241820701) (lf 3309943) (lf 127554489745446)))) (node (node (node (node (lf 1597573) (lf 135255500439656) (lf 1597573) (lf 1597573)) (lf 12416639129) (lf 14967070927) (lf 1144000075715338268)) (node (lf 96217938911367) (lf 118211393167559) (lf 201219084517454) (lf 1080977167783411779)) (node (lf 12684861581) (lf 999913480378695822) (lf 8389615733) (lf 5682236762817187397644)) (node (lf 8560081976655523119240) (lf 1777753) (lf 3342663) (lf 108862657576996))) (node (node (lf 11208302727) (lf 16845856923) (lf 122060556402896) (lf 981891932425502760)) (node (lf 792713258540826760) (lf 128107668906183) (lf 66528305913909) (lf 1135039055815114819)) (node (lf 1315079681447624741) (lf 14027432081) (lf 140204511576254) (lf 7453223273088327909388)) (node (lf 846773498580074636) (lf 67626072694859) (lf 3473749) (lf 2015350))) (node (node (lf 6198790635083801870468) (lf 8523341855) (lf 16577781959) (lf 963865983540813870)) (node (lf 954862087250788484) (lf 981897982156300482) (lf 140204310323415) (lf 76974940848136)) (node (lf 161631296618535) (lf 1744981) (lf 3260687) (lf 91268994875406)) (node (lf 11879686313) (lf 138003407855819) (lf 3178861) (lf 127553684439066))) (node (node (lf 112710479093893) (lf 1548473) (lf 8855486620552901755048) (lf 1080966172667043898)) (node (lf 120409073885339) (lf 52232104534087) (lf 2056315) (lf 90169080578056)) (node (lf 101716168335525) (lf 65426781003847) (lf 3162407) (lf 127552879132686)) (node (lf 12685058213) (lf 16980353243) (lf 3219847) (lf 7453376409769309945894)))) (node (node (node (node (lf 106662426886276) (lf 7748542346939895201862) (lf 106662426886276) (lf 106662426886276)) (lf 16711622837) (lf 17114587351) (lf 927828389891956766)) (node (lf 927828394321764486) (lf 118211393151111) (lf 925777) (lf 1144030862041055299)) (node (lf 1302559) (lf 5436465225) (lf 139105000128732) (lf 7453124193896525578252)) (node (lf 12550791341) (lf 5973385289) (lf 3539273) (lf 1359910))) (node (node (lf 13356032135) (lf 12685107381) (lf 1876163) (lf 1144006672785104936)) (node (lf 936845489248239752) (lf 128107668906121) (lf 139104664461525) (lf 1144052852273938499)) (node (lf 99517413531813) (lf 8855378520966094717072) (lf 3219847) (lf 115458116829196)) (node (lf 11879702671) (lf 121510733439179) (lf 3375457) (lf 135253218738246))) (node (node (lf 7379454317793767399558) (lf 17114325179) (lf 66528037642313) (lf 1135002771931029550)) (node (lf 12416393353) (lf 1679437) (lf 9150697582724241866934) (lf 78074452492296)) (node (lf 819750800968704134) (lf 1531274456747122770) (lf 3277083) (lf 115458251046926)) (node (lf 16174686377) (lf 9224371956933029675210) (lf 3211631) (lf 9076843004048964386842))) (node (node (lf 918828891648401540) (lf 1597507) (lf 8389533773) (lf 927851479636181059)) (node (lf 837756402579759250) (lf 5302214671) (lf 1702429936701104218) (lf 115457848393736)) (node (lf 128104984289447) (lf 119311441748167) (lf 3309863) (lf 7748524301755060109326)) (node (lf 3825655847) (lf 14832803997) (lf 3506557) (lf 134153707094086)))) (node (node (node (node (lf 2483134469) (lf 9076843034835289964626) (lf 2483134469) (lf 2483134469)) (lf 1531963) (lf 17114587295) (lf 1116979577060089886)) (node (lf 1187857) (lf 8486466154191170060422) (lf 16577896691) (lf 1144031961552699459)) (node (lf 122606218076303) (lf 7583965257) (lf 2089087) (lf 1146892)) (node (lf 1523886) (lf 14564384921) (lf 3293515) (lf 134151559610406))) (node (node (lf 40134926016521) (lf 12685058221) (lf 133056343867586) (lf 981879282807103532)) (node (lf 10537345171) (lf 1044953874296258696) (lf 9298262528114529304756) (lf 7527028273677414498334)) (node (lf 810742502202318980) (lf 1522266157712302146) (lf 3318163) (lf 137448349712396)) (node (lf 12819226767) (lf 121510733373595) (lf 3162467) (lf 127557442535506))) (node (node (lf 5033271307) (lf 12819226783) (lf 1621361844068098120) (lf 1144013269854871604)) (node (lf 118759605084296) (lf 121509793849485) (lf 66528440393833) (lf 9076437670186895654920)) (node (lf 1035927981531652230) (lf 134705007206611) (lf 3490077) (lf 6051225688587089690638)) (node (lf 20535787572) (lf 9224371956382669815962) (lf 3482023) (lf 115459727441956))) (node (node (lf 25840603766799) (lf 1630403) (lf 200119438671948) (lf 1144024264971190339)) (node (lf 981886983952621714) (lf 114912858267791) (lf 139105067032763) (lf 137448081276936)) (node (lf 97318121808009) (lf 135804653068499) (lf 3277107) (lf 9002956941965119864846)) (node (lf 135802505322663) (lf 1826911) (lf 783705504496336912) (lf 127556905664586))))) (node (node (node (node (node (lf 141841429250052) (lf 134154512400466) (lf 141841429250052) (lf 141841429250052)) (lf 3825639449) (lf 6375989279) (lf 1143993478645571600)) (node (lf 96216999387271) (lf 1468216364308684866) (lf 8523751471) (lf 963883575726948419)) (node (lf 12684861595) (lf 8191291231262545068174) (lf 1135045111048782010) (lf 9002920909869565952008)) (node (lf 128105521160329) (lf 1108004270019068102) (lf 3408193) (lf 137449289236506))) (node (node (lf 11074117765) (lf 16845873339) (lf 1810649) (lf 927833887450095656)) (node (lf 97316511015049) (lf 12101460473106039095304) (lf 16846315731) (lf 1144034160575987779)) (node (lf 1351717) (lf 14027448465) (lf 140204511772894) (lf 7305604284502109274124)) (node (lf 12684992677) (lf 14564270233) (lf 3293523) (lf 1720402))) (node (node (lf 110511187370119) (lf 16980091037) (lf 16577798375) (lf 819750794189783086)) (node (lf 810733705035399300) (lf 12175256454401242972170) (lf 1684415537855774774) (lf 9298086850338686091310)) (node (lf 1368103) (lf 8929188018558074372242) (lf 3178765) (lf 9224317869750525509644)) (node (lf 11879702697) (lf 138003676356811) (lf 3342691) (lf 108861986488346))) (node (node (lf 81000834017453136196747268) (lf 1564861) (lf 136904835670185) (lf 927843783054745658)) (node (lf 10404368998033204142090) (lf 1695823) (lf 1121531563521802424) (lf 135249057988616)) (node (lf 57727112241161) (lf 1098999269854716114) (lf 3227941) (lf 108861181181966)) (node (lf 12416622757) (lf 8389369885) (lf 3449251) (lf 134151559610406)))) (node (node (node (node (lf 1204359) (lf 137454523727976) (lf 1204359) (lf 1204359)) (lf 16711622839) (lf 17114587355) (lf 756691603313459230)) (node (lf 113810124955783) (lf 127007486189767) (lf 201218144714798) (lf 1135020364117164099)) (node (lf 14832345229) (lf 999912930287337614) (lf 8389615709) (lf 6051171644292049518604)) (node (lf 8560118005452542083208) (lf 5973401685) (lf 3375433) (lf 111061680865316))) (node (node (lf 13355786375) (lf 1126004373065261210) (lf 2900034) (lf 1080956277062393896)) (node (lf 936828446616682632) (lf 119310502125705) (lf 68727329169461) (lf 1144046255204073539)) (node (lf 1315075283132653572) (lf 16174948553) (lf 140204243140798) (lf 91268860657676)) (node (lf 1433647) (lf 50033349713947) (lf 3359063) (lf 2048122))) (node (node (lf 7379382255801213173892) (lf 12819325111) (lf 16577781927) (lf 981891932828155950)) (node (lf 954862087519223940) (lf 113263389532354) (lf 9372063017957968363734) (lf 7305541231908302716936)) (node (lf 161631833489447) (lf 64327403610195) (lf 3522833) (lf 1163278)) (node (lf 11879686289) (lf 120410684874907) (lf 3244397) (lf 134150754304026))) (node (node (lf 112711552966797) (lf 1548465) (lf 9150634525732254580904) (lf 1116994970222878778)) (node (lf 102815008776339) (lf 5302214727) (lf 69827377979483) (lf 91268592222216)) (node (lf 92919941079177) (lf 103367511432038939215151174) (lf 3211559) (lf 134149948997646)) (node (lf 16443154597) (lf 14832853149) (lf 3244411) (lf 111063962566726)))) (node (node (node (node (lf 1089541) (lf 9002956972751445442630) (lf 1089541) (lf 1089541)) (lf 12416524441) (lf 14967038111) (lf 954849988058832926)) (node (lf 927837190414786694) (lf 8486466157489772093634) (lf 16175136976) (lf 1080981565829988419)) (node (lf 1288081174635470874) (lf 7583965263) (lf 1139548161054572732) (lf 7748272099076415275020)) (node (lf 12483674284) (lf 14564384981) (lf 3195211) (lf 108862791794726))) (node (node (lf 891803995215036551) (lf 12685107373) (lf 1990887) (lf 783720897659125804)) (node (lf 1269907) (lf 1044953874766045382) (lf 9298276040563618513108) (lf 7600977371862391160848)) (node (lf 95119098552453) (lf 1728595) (lf 3227907) (lf 127552744914956)) (node (lf 97318524477583) (lf 138003542139091) (lf 3408225) (lf 137452242026566))) (node (node (lf 7379454317793767399556) (lf 12819292335) (lf 66528037642281) (lf 1144009971319988270)) (node (lf 14563877001) (lf 6241755211) (lf 9372063017957162926262) (lf 78074452492296)) (node (lf 1035927981531660455) (lf 1531287651155116117) (lf 3326235) (lf 134149948997646)) (node (lf 16174686353) (lf 9224371956933029675162) (lf 3244399) (lf 9224416956638909235226))) (node (node (lf 918828892453707908) (lf 581699) (lf 8389533741) (lf 1080973869248479299)) (node (lf 981871590655615122) (lf 5302181903) (lf 1702428837122097210) (lf 127552476479496)) (node (lf 101716168335497) (lf 135804250415315) (lf 3326247) (lf 8560181040999756775438)) (node (lf 7986405415) (lf 16980353229) (lf 3383707) (lf 135253218738246)))) (node (node (node (lf 9463472261) (lf 4094124059) (lf 1585318752055656528) (lf 1144001175226966046)) (node (lf 9346855575561) (lf 8486466157489704943750) (lf 16846332147) (lf 1080983764853276739)) (node (lf 122056462254222) (lf 7583965201) (lf 8523833463) (lf 111060070252556)) (node (lf 1417261) (lf 14564368585) (lf 3342667) (lf 135251071254566))) (node (node (lf 9740205152083120300036) (lf 12685058205) (lf 16443580645) (lf 981891932693938220)) (node (lf 14295474329) (lf 1044953874766045320) (lf 69827109511255) (lf 7527082322370501181480)) (node (lf 1026919682631073957) (lf 1522266157846519874) (lf 3326211) (lf 7453376395475658784780)) (node (lf 105015105872015) (lf 138003542139035) (lf 3195235) (lf 135254024044626))) (node (node (lf 1812062219) (lf 17114325167) (lf 1621361844068098088) (lf 963877534855512118)) (node (lf 1269787) (lf 120960239378634) (lf 136905775554793) (lf 90169080578056)) (node (lf 1384489) (lf 14832804051) (lf 3359007) (lf 7305604285601620901902)) (node (lf 20535787574) (lf 1810525) (lf 3277173) (lf 127554355527716))) (node (node (lf 43432789811215) (lf 1663171) (lf 200119438671916) (lf 981896882039767116)) (node (lf 1286173) (lf 122609439695047) (lf 140204578660539) (lf 7453376393276635529224)) (node (lf 128104984289445) (lf 135804116164807) (lf 3309875) (lf 9076743918260092289038)) (node (lf 104465954168998) (lf 6376087639) (lf 927820693310562320) (lf 134153975529546))))) (node (node (node (node (node (lf 1106053) (lf 135254024044626) (lf 1106053) (lf 1106053)) (lf 12416639157) (lf 8523603999) (lf 1143997876692082712)) (node (lf 113809185431687) (lf 1468220762355195970) (lf 7583948847) (lf 981897974504865859)) (node (lf 14832345243) (lf 936862535504150670) (lf 1144052310303523002) (lf 8560235080896750436360)) (node (lf 6789194545579406164104) (lf 1108007568621101254) (lf 3211591) (lf 91270471270436))) (node (node (lf 1351813) (lf 12819325083) (lf 1810641) (lf 954855485616971816)) (node (lf 97316510998665) (lf 12101532530700077023240) (lf 2007157) (lf 1144034165206794330)) (node (lf 29140078370853) (lf 14027432137) (lf 140204511772862) (lf 7748326142271943819276)) (node (lf 11611185293) (lf 16711884953) (lf 3342675) (lf 1900648))) (node (node (lf 92918464454789) (lf 1564735) (lf 15638257863) (lf 900815587818102830)) (node (lf 954848893111255172) (lf 12175256455500754599946) (lf 136905775308983) (lf 8855365009061525962828)) (node (lf 30239724216359) (lf 8929206032956583854226) (lf 3211535) (lf 84671925010446)) (node (lf 11879702673) (lf 122610245001371) (lf 3178857) (lf 111061009776666))) (node (node (lf 95117487743109) (lf 1564857) (lf 9150666052579048063176) (lf 963872580610580538)) (node (lf 10404369013426366930954) (lf 44535523139655) (lf 1121531562716496056) (lf 137448081276936)) (node (lf 57727112224777) (lf 1761367) (lf 3309861) (lf 111060204470286)) (node (lf 134702591025317) (lf 14832853205) (lf 3187075) (lf 135251071254566)))) (node (node (node (node (lf 1597575) (lf 135256305746036) (lf 1597575) (lf 1597575)) (lf 12416622761) (lf 14967070879) (lf 783713201077731358)) (node (lf 113811198828687) (lf 113812943986823) (lf 201219084238894) (lf 1144027563506122819)) (node (lf 14832607389) (lf 1712209) (lf 14020088513050675216444) (lf 78074720927756)) (node (lf 8560118009301034123400) (lf 5973401673) (lf 3408201) (lf 135250937036836))) (node (node (lf 11208351879) (lf 4094074909) (lf 1892581) (lf 1116985074618228776)) (node (lf 936845489248256140) (lf 128106595147913) (lf 1675407239156768820) (lf 1135043453861691459)) (node (lf 1315079681179164676) (lf 14027399313) (lf 3162371) (lf 108861046964236)) (node (lf 3154436111) (lf 67626072694811) (lf 3424599) (lf 111063962566726))) (node (node (lf 7379454313395251101828) (lf 12819325103) (lf 15503777959) (lf 1080959575597277230)) (node (lf 954862087519273092) (lf 119860459299010) (lf 9372063017957968363702) (lf 7453115184498247565320)) (node (lf 161631833538599) (lf 64327672045651) (lf 3375385) (lf 108861181181966)) (node (lf 16174686381) (lf 138003407855771) (lf 3342701) (lf 135250265948186))) (node (node (lf 774704907479523460) (lf 1515697) (lf 9150666052579047833768) (lf 1135009369000796218)) (node (lf 120409073901723) (lf 43435743043599) (lf 69827377979451) (lf 108860778528776)) (node (lf 128104447402149) (lf 12617996333166656897094) (lf 3227943) (lf 135249460641806)) (node (lf 1098981675520925860) (lf 14832804045) (lf 3277179) (lf 115462009143366)))) (node (node (node (node (lf 872488965) (lf 9076743949046417866822) (lf 872488965) (lf 872488965)) (lf 16711622825) (lf 17114587343) (lf 963857187447791646)) (node (lf 927837191354318991) (lf 7896134315035445444742) (lf 16175136944) (lf 1117010363385823299)) (node (lf 1288081174635470862) (lf 5436448841) (lf 139104999932092) (lf 8559928838321111941132)) (node (lf 1425580) (lf 14564384969) (lf 3244363) (lf 111061815083046))) (node (node (lf 1122313) (lf 12685107357) (lf 1892547) (lf 918828887084392492)) (node (lf 1728659) (lf 972891882211819656) (lf 9298276040563618513076) (lf 7527028272577902870556)) (node (lf 125905692598437) (lf 50033618231379) (lf 3252619) (lf 134149814779916)) (node (lf 12819226791) (lf 121510733439131) (lf 3440993) (lf 127556905664586))) (node (node (lf 1006739467) (lf 12819292319) (lf 62129453998121) (lf 963877534721294388)) (node (lf 14564139161) (lf 5167996941) (lf 9372058511608756486326) (lf 7453124191697502322696)) (node (lf 1035923583082487942) (lf 134704738771155) (lf 3375389) (lf 135249460641806)) (node (lf 3959873589) (lf 9224371956933029609626) (lf 3285391) (lf 91270471270436))) (node (node (lf 1171471) (lf 614467) (lf 7583932461) (lf 1117002666804314179)) (node (lf 981886983952629915) (lf 114912858300615) (lf 1702429936633724986) (lf 134149546344456)) (node (lf 128105521160359) (lf 135804250415303) (lf 3162419) (lf 9224263827654508593166)) (node (lf 11437512784544570728486) (lf 14832738461) (lf 711647910458277904) (lf 137452242026566)))) (node (node (node (lf 1122437) (lf 4228341787) (lf 1827037) (lf 783718698635870248)) (node (lf 10035389090457605750792) (lf 1646665) (lf 16443662547) (lf 1080983770423492698)) (node (lf 122058542669978) (lf 14027448525) (lf 8523833439) (lf 135249326424076)) (node (lf 3020201997) (lf 16711885013) (lf 3195219) (lf 137450094542886))) (node (node (lf 9740205152083657170948) (lf 16980091061) (lf 15638241445) (lf 1080958476085649452)) (node (lf 14295670937) (lf 1663051) (lf 66528440148023) (lf 7527091329569755938856)) (node (lf 1026915284316102788) (lf 120410953392339) (lf 3350935) (lf 8560181039900245147660)) (node (lf 855780697969049742) (lf 122610245066955) (lf 3228003) (lf 135256305746036))) (node (node (lf 5033287691) (lf 17114325151) (lf 1621357445551554600) (lf 1116992771199623222)) (node (lf 50029859676187) (lf 114362968260748) (lf 136905775456441) (lf 1114120)) (node (lf 26940786663461) (lf 16443416787) (lf 3490079) (lf 7748326143371455447054)) (node (lf 1482805) (lf 8389369947) (lf 3252619) (lf 111061815083046))) (node (node (lf 9961593105863934074890) (lf 1728707) (lf 200118633070636) (lf 1080976068271767619)) (node (lf 1279072875734867994) (lf 113813078204559) (lf 1144052860663513306) (lf 8560181037701221892104)) (node (lf 101716168319113) (lf 135804653068487) (lf 3326259) (lf 91269800181786)) (node (lf 135252682408119) (lf 6376054863) (lf 981863889644314640) (lf 135253487173706))))))
set_option maxRecDepth 524288 in
private def p16793 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7d40ec492585ba01c2491c2d70e5924860e78498923f077c0a049198892246248ec36b050d246e1918298923305bc0ab491786960ea419d491586561762489c43f03060abc2354911888e0a62487c01d002524361d488ff06ce23b2485c50709fe08e428c423f847e1462101c20d09c9080610182670401242605b835d068d241e1d4836711fd0f061da83c108552416282851904ca14b2481c5cb0b7524062b0887a91ff12941a448fd85de12ce2c4828885870b0c2cb84b291f70ca424c48f98646126247bc2c70b420cea47ac26904de07fa479c49108bd23c624e843d087523be1a5833a90f7058443d48ed85da0a22475c0190a7523a6018874c91cf0e6427248e587520cf2471c0190dd923860f181d88bd717ac28048df82c220da46ec2a1050d0ce619c842c91b708240ff41e783ce05ac42848d9865602c246bc1eb028523560ef813a9177059c43dc0190259219e1b382e50539212e1d6829905360b941b382c70b42175a2f5c2430a3115de0f181d90aee04c22f3c01b0259179608180748673169419c45df816a23522eec2d70585175e1d6833c8b9b0bbc144453f84f214fa2e4c27910cd123613b848c8b73085442545b1803e22ea2c1c20f10f50a1e13a8286858709dc16142c184ee0b02163c277058d157e2dc855e800b160c002457f8b0615fa2aac5830aa9150e2d885428b5f17942d745c78bae17722a9c5d70aa5170e2ef85cc8b6f17ac2e445b38bce171a216c5c3085910762db841c8a7b16cc20e40058a7a0012298c53100090ce613c8338867b09e419e428984ea0a22182c40b0609227e13f889e8ab30e742ac4891841e2242431c02510c521fe107887e90e7009c43942cd84fa0b321a2c27f06890d0e13f8342868309fc1a0429b84f60a6a14bc27b052d0a6613d8298868f09fc1a3434984fe0d22165c27d05950b3e13e82ce9113090444448d5820603e240fc0310539175605a80fa832309d41b58190861b10b440f85d4860f0c34211830690b3017c42c48d3835a066a468c0291135233e4118562919b06ac0cb48cb843623260ce819890ab06e4017809883230eac42a40478322011c04848c7837200bc0ad48c584fa10ea461c22b0335230628e853690d721ac0a744db83c604aa261c4db09850b461e682d0917f069c17145e18bae17822f7c5d70bdd0a1613a82848b7f142c21684f510ca16fa033c0670355217613a885d029d17b62ef85d48a6f13dc29b85ec8a7310b400285390b8522f60d6853290cf13dc433833c8b0f09d414480050b0e17ac298482b8ada0532412c51d091d174e2f585d28b8b171421644b38b7e20aa02ac42d104a0a12029c055000e014a258c4b1096610ea2ecc1cd015d123624682c30b36176245dc0d301950aee19881d501610ae615c842905750c1618f830491730c9c1f4842a819f0cbc05740c9819e002406448ab84de099c45545f5883a17d408b48b787220342447c027111d22d624f827f016e0d7c1a348b38372066a458c49b087a111421d455b8b72156a457c49b087522b622382bc9157113c0df48a984f60bfc16848a78046069c09f48a5804611c2451c023002522860178012913f02dc1a245f58b6615762fa855c913b110425b489b803e004a428c441028115360dc81568a8315042a645db888207b442845bb8b7610b2238c0b5002511be238842f08dd16462ed859091330084413489784ee017c16148958172004a449c417085522460e58133030d0a7613d829c8ab30c9c15b41018ab20402443c41d110e0d52447c43f028122360c9806e860b0b2418245f1892212322dac187032211240ad44d5816a0312268c4d1086a13522acc41d0ab217c42da488b882e0c2a444c3f700da0442443c5b50b5317c42d44871806621c2442c24d0335220e250843a9103127421d487f826621f611d81ee90f708ec0e5827090f30e7419382bc90ef0fd428c48758066004a439c1e502d60502438c44f02b521be1d080da874b0e9406d486d806a004a2d0c5970b41098e118826290d702042b7c56f0a93177c2a4486984fa0b422c2c0b700250a5613d829484c70f9413181010b0a17c42ac48678b4221962ef85ec90c7069c03745ad8bea16b22e5c5e70b9520de2b6814a8b7b16f421645898b6216222bac837058d14d629a80048a7f15d419e853f0b4d21862b0856a8a77001429cc53b0a71217e29f857490bb15d4144853f0b15216e13c88548a8f17ac2a3485984ea0bbc41945338a66053a423c1f5108e210a42bc5890b6215ca42ac289067a161c2f5859e8b2f177c2cb452f8a5e0012429c1a7028515a629f8568867709e419d4829800a20a409845a58b6216922e0c42d067617042d1c5d70b45214601381428adb10b42b685eb0b79213e0d7814e907307d42bcc42d10720772299c56d0a6615e40ee484d804e0332425c04301b521260138012908f053c422c81d0af1210e0fa81dc9083170421645778aee15862f38560907f20f441c842c907b078c0ed45458bce1512418c277106120ee21681db107317042bdc5d70af50b161628837800a165c2ef8534906b02840148094906720b4163459b8b62166a418c82d058920be0188012905b14dc2cb482b84ee10b2414c5610bce14ba413c029002520962de88238bd6161a29bc537104316fc216481f8bbe16fa40ec5eb0ad9) (q (ReplayFast.packedGroup 6 0x256252ec85f0af215762ae814e94b715842bd8a228a7f14fc0cc4a598332295e4c5822c948710c452182ce8bd710c42f58198936f06a44db4a5585b610aa529c3cb131a290e16d890a9367240c1b2486f818a21bc066433984f20ce2425c0611095033e0b680ce821b008c08649a1836e2682438c9b310e1267e0d8899e92ef00744bb4a41888a290a2a6c4451481143e1f2850e831b00bc2a6418b831a09bc0c545e5804617924c1c445130526560308994934710fc4d144fd84a613f24e8c44f13a10e262238388942f097c50b4961889e258250ac2751429263e10c898e84070e64101499387ea264a528c3a906ce0d224fbc15902b605ac0b489f6949f10a41714a4d84860fc428b485d84f6113c21d455185ea06bc42e43db84d209bc0fe43d987b6107c1ec44f9847213e428a4305805a0c1227ec4fd081a14aa1aac3550b521542525c84502992926226843a9393141428184a11391291e1728832948b128c1be8348948710f426e8466948310f426e84688007000c418495b86d6256a51fc00d079626341a083ef147b28442154a3b838606aa51cc2790de528de13c880293ff28ac4ff4a3588120e02519c1cd016528c61d08364945f01740024a2d85ee21a2515c29b06420a72514c3a10681289e167831f10d115d613b82f30ae90b4613e82d0944b06ec0d98270915b1084211829d115a0a5a511c1311337232c0ed48ff863e12944c484a511fe266c1a34a21803a209a50fc1bb014209c4069804a93cf099411489eb13cd287641085ed0be1286e2bf88608bcf067c2f34825835a2092430c14f03ba15760d689808aaf077c29fc21b03b50b0629f814a822b2184096400380060b0207fc0ff022a15742ab450f8462143a50cc43d09ba11b246bc20b02b1083e107820702b110760d288d687130abc0168298870b0e24210838486330c641f0841c942f106c0914a1584ee1fb2509c3af067528461ce83950535283e17f82cc941b11344414a0b83d609c2504c32f0161281e205830a940b040c0794a03865224ea170c15904aa081c49640cf80560084067821104160b840a0495d834e0662067c04b019e2572500c87304e127fe15e829a93fb0fac28b49fb804a079409d49f98332066c0d281a113ef06dc13849d3889205bc21f8213041a274c0a049d7834e275a4fac323092927ce21f89f1888a220a4f7c9eb0a5522be22088ae93af065c0cc898b13ad273e1fa89ce93db107c17149eb84ba094c0cd488584aa22124f4c25d1391279e2818507093a14624e7c993139e145a294c2590a512796166886905320a744ddc4091375277e4c581be93af00940d388a713ae277c0a148f7875623da4f0c3ab067527760a189dd046627821d3c3a701b5060e2238021005a060a4efc23313bd278e11580f893c3093c4efc1c504e127760a1820f027d276e0f289d9804205fc0a049d7834e0094453820f02852676019899c93ab00840b6813f047605024e9c00702b12746019829c939f08e40cc49cd834a065a170c42f02b10b7e170842705bd272e26784d7073213a24e4c4170a59271e1cd80da8b430eac2d049c5889223c24e1c3cb11fd27060cd8235032d073e0d881cf032d26fe20b852a937b088c08280f2866305e44a041d58662075424c44c58a3a13124ddc397117126e617982c68b430b1c2d0833c8bab08ac2ea49b7844a06624d9c44f006626ca4dac197049a08244d249b382ae08240cd824d134f269c0cd49b1882a048a4d7c419024526b620781229357094409149a9835206624d3c197134b072c11a8270934705bc224846c934322140a9499f8342065a480c02f037202422b5c161029624042b5499d889e0a624cdc39513331044215499784a2103c077811e932b0ec41634067839a019a419c2771065131e0e381968407131c10149938486145a4c8c0230189263e1d384e8931b0f2c167498b832e093c0cc498987d20fbc1a3498780ea01c40e680b0821b1094086835d130b0334063821101b5260e0bb81f902b1170613c85c08b031304247455f8abe16024c0c21b033525fe02b853a92fb15fc0ed497b85ca0a12479c5bd0b6e23ca4bcc0b9079e03d24bbc0a1009917ce11581988ab717cc2ad80fe88c30574230497582da229a2a3c54700fd20b603082c6858320b4160430d861a20924b9c03302b125c6420857b03b125be0d6819692db008c08180b5019925ae2b6884e8b9314742e44969805222524b3c02b002525961e682ce92c70b8c08180f488c7012c231804c92c300cc14d495f894a10ea1c1c4a1070521d613d887492bb00ac010816d00a1255e010895692a300b413d895092b707d442e495982c6052a4abc16d027d226e015889a923f057448f4955805a243a4a9c19d02592396472886892a3007c2c2494f8b120a124a6c1ff02b1252e0d7814a929309ec016889a928f0eac19e494585920f4a2b1c563103a05324a1c16d128300ac0ab423d822208f4065493f87ce0f5a49ec19b059a023c090493b83921262090c25b0241240e1ce8395052911fe248890308fd24e625283cf01720d1a49bc027027d24d60e380b2922707c40ac4183887e060c1578913027e0a640e788f8926707d40a64931879e02e447f489584fe2252497c11f013124b611d81c304e108fe283850107d608fa495c1f5029124a60ae88d4924f) (ReplayFast.packedGroup 6 0x280620e8a0095bf07d44274a47885a16942eb83ad00c2291a4cdc1e311d620a42be899a84b3112c12c43718b5a0dc2523c367148e0a722bac05f0ae92b762258adb8022220a2b1c563025904560ce81ad022902ee0b180ba95b3104c295495392a606522eac3d10ba9136e26d85c4948302dc3de482585ca2092271c2ab09c6119a26dc57f0ad2003448944c589b6133211dc4dd148211b40e988f8821f21042f084c4819308ec0878a7301912b5e24d84dd097105260d68148949b13740a184b91287293425b491985521262107c227032905664ea894302da255c0ac814103860954107827085c324640b7814105c204fa12cc4d3099a096414e4ad584a614b2569c3f505c52b460dc8870912f0bcc44b4acf94e60d021e0c50903be12ea1adc0b70f610c0e21583c106b60d0217dc30305f610aa51fc00d085e0a74515843105fa28fa566c41501252b2e17988329593169c2ce85d706ce0a74172882c958f0f441674a8583622a12562c1e310752b0e02c8712950b06dc5424ac1885e0034534448d85e6123255ecab1078a0ee454941c98392298a45ec197043622f2558c869138e0b3a556c377055a0a6a534c2ff13c9287e43484630599136e269825984b226fa231c2c9133a26ec4e8446185560ddc14d4443841a13a2173c0a1001a20d4048819b0832094408f405580aa216a16ac22903350156173846300aa09d455a83ad00c20b542538443085a17142de88330b8220c42d2857f0b6e0b5c2eb82830f4e118438d405580aa1e8a173c85b05aa078c02a87a3156a2ac42b4857f107620f400d8019043608840cc819b033a070c26d815d156a0eb400680090dbe1c6c3d689b710b2287c3a642d590b602d402a87a30f0201841d68275085a20cc41885c10b4a0b9c17582d50bae0da61b4888690b702dc3d245ab875a0bb442d41cf839e125a2c8c5910b551e0e05b87ba8bc702dc2f144ab816a1e0a230c009034e257410d81db03be12ac230813a92f725ec41a4055816e015250dc85f1435015602a87a48e4f0174393475b8832047a2f1c0b50f91123e02b875a822b058c08a895888b7123c26b405580aa116c231c43f0f11116e55e844104ea10c421784630f521e9c2f187ab092216ec4108a69155a16cc2f6836703e2116a2f1c1f506d6178c26144638f26118c3d34abf888210c41e885f304560b3c0d2887688b7134c26b84d90a36116c141848a957b01543c44abb875e08842df45e394d6178a55cc0591555118e51184630e9921862b9857d10c1015655c801b00aa1c6a55ccab500aa09d455b853b00b21c6a55bc27508592ad605a878095670f2c4344ab184ea1712557c16b04e12ab613a8a5d94ba1712555c2750a71297e1e8886880ab02dc02a87a492df05842b1812e829b0d5c1a040d586d607d406a814c91ab058c2b38573017704b44b7895880ab015405d874d04ea069c4ae81971446086c0d688d50f2502ee23180ba91ab00242e28837111715fc0ae88d503b5015605d82750f12118c3a6805505a611fc2e2819d10be288c0cb8a5f0f25118e17a8275085e00345348a1d06d606b40d787ab0f26056c0ab888503f2269a06aca6b0ae502ee2f5846304ea2aac25380d50f1202ec36f446388c617ae21f87a688c72aac2538077050209d4008800d114a1e243c081e308c61eb444582f5077216f441f85d30436066c2f581ad091f146c2474aab8f5210f43d34aa9814201ba552c05d0a71296e0fc815a8b17162c2d388e4944710bc4dac1b9118e06344da88b2907715a42bf8a22817700640f1884114b616ea02ac74d059a0b9441d843d0176015436f82a10f4d02ee21e800d0012028403880bb12ee012c14f815d04ea23cc3d34aa38372065a41dc0d50f121b7c00c8275108215ec3d485bb0ac2078c511405584ea0152231c22110750356004874d01422aa4050800d086622942218aa308c621a406a8aa4955301c405d846308852a8e1648aa2954f088441f4aa586022952231c00d0012118a551c00d154521de43b850495470284550840f01252a8600680a1106a024c54fc25b023d2a7620f842507012a6e0d181989533102c49f4a9786ce27420e4c033071205e44a081590406072254ac103018d2a4e52a842b05ee0b324aac43312a9109e21383ef130d2a4643482cd08120fa41ea49c785fa295246cc06f11b201d207ec211138d039e07e80e69193158410d88c902612a3e213830a847708ec1198198929b0cac16e4565826212042e1856482e709a4137817312992a3616e8986951709742674a5585b22952544c431085e2a2228ac4fb0a292a261b98a110689145611c8514933321a45138998950b09c40fc8a84950f00ac0ac4a8582ea056208ec40f02392a0612d812283930a2c0e48a809507071c0584a81851623e42374a7f86e60aac4b04a7d84ba14aa0e4c1c908dd29ee2b4857f122529e62b3857d1227244c0974a43886210bc26984cf0736104c1c0491382ba244c0ec488b90d2289c4458a4294ef17142b4816110f625bc41b4a6d801a29b253ac36507420312539c3e707de0b3a538c0d300a129be0f1892694db0d641a24a6b8b1216944724a69908210b42d1858911cb0a2417288e494cf058443d814b12df06744b748ff8796263447f886894cb0f9c2154a63805a0abc14d4a61875a01841624a5f835a))) (q (q (ReplayFast.packedGroup 6 0xb5c02d82c4880f071c4ef430580520c1208bc407022d2ede1bb842a975f2ebc215455b89221bfa287c50f07ca156a5dac5af06dd2ece0fa87bc8a7b0e74065437186e214f25d8c3c908552b562098ad4975f14142068500878b0f144344bad93d614b22fac3ff0be92c5e1f48b168ddb1f7437a81630dd92eae225837d05292ea61e1842a83f307ec0fc827081fb03f41a24ba7803e25a2567c44b04fa128c1be843b147e13145bd83b3159d2dee1be82fd05ee112c2158321073e0a6c0068b7a974b0ca44904ba389460d220bdc17b02752e8601480a10eb52e7e019844f02ad2db6081806e953f0eac42c409381262a7c04a49b184fe2db411588c3002603ec045825b1361153e2d6854e928b10842128944973b258410047dd8dd61f740b287d6862f0c5c1f0840489f713ec4fe4b9b884610a41c04b9980b620c259cc1af143912e60f685db162a2ce425c423d886208f256cc4d3099e094c56c4991820626425cbc3cb116912ce21682f509652e561d485c0972710640478a80972310544d54b8f810e0b325c6c05500252e2e1f98364837b00bc0de4a43931e290a12bc24d04ae03ca5c4c4ad04b603ca4d2c27b13492e1e1798a1c9373017c4dc4b858012001c5c1c44b06fa0d241a28a3d853a28ac20583e714792e062d6836e96ff102c18f842a96fb0e8c2724919888e11b448c8468934f07141378269134d2b5e26e849b15ae0fc425b4b2584f62c9257ac39f15e92dee2518347068a0ecc1ba842a96f3106416843b1876220c25bbc44f12e52c560138b1493bb10cc0cc89dd032d2dd64398b73883a2cfa08ac5f3022a230a5b8c05100960cbc15a4999886224244cc4b6f81ea26ac07c4b6d92720f3c11580c101f12da60cc8197044e088c5b44b6b85da253c58649e387a2278a043c007010d2d9e21883cd16ce0d225b4c1b104e117661db8908847b17641a440c7847a031a07ec0fd018d2d9e21883cd16360d1a043c103010d224e14e8a2b11252d961e583469413071c5044a8580562a120c3c215030d2d8e214839912c20c2a293c1af0a3a1914331825d0a4d29d613f8011001629d40664b6184fe09f420683d296bf08d45aec22904e12d6e24f835f113d10161c98886874f10142fa43a584320e9a022c04507492d661f783270855131e19584c681ff100c07f409f863a027a256c233049e09c219dc57b0b4617bc0ed833b095a13d24e4ca5f07a208ac4e44b3f933e09c411389f8923b09d459f891c96af0c94599448f80b2123a190c3a3064210aa3dfc1e30dc51e663c781e30f7d1e563ca879d06d61e620e0c21b0a09027e0e0809e915b102c4564175889e2744515840b085505c60b8817504e12a661a28a9906912d56157802d009d215e1d588328297052c42b828894cb017c00245d9885e0a742058a2b068a2a2453244c780d228ca057c0af0bb2131a5a9c4a506812d460cf88ba969f0bb44ca4b4d86fa27425a5c0b512912d2613c8538968f21fc02942c587560b125a2c01f1675161600a85849687111c4624b41803620a22eec05b0bb920b6179882c8bc309e42f04b3f904616f22f0c5e1067915be03f856f02952cf600b853a8bc300142d344c3898617844204b3b84fa209a59cc217166f072c0c7439b87360e841a24b3582de223a599c1d101652cc601581fc90a3214428c43f987f21462597c1fd14b607fa596c1a7032904fe0d0817b027d2cae2278158965309e429d4b27818a032c1f98110964b111c21d480187ce103421547c98f921f463e883ad075e20023e8c80907621fe23e4c7d10f920eac3e34b23947a0c2a58dca7316350c8e191893a96430f641ea83e905991d6e048875b01292c7e0178152930f069c09d408780e20c940438986963b10d4167834706920fbc58dc39513312c661f38395162f1024215491b8552246c2334b1583da2142589c2ff14bd2c461fb82e28477111411d4acb80be2b2a542c44d15090c0e2528302957709e455d49578056255a587c2770b892c3613b842c947f28fc4e14b0b84ea14ea0b9c44902e5257e13e895e910709f4441415980560562271c44709c5294e2528a52819f09bc067410d816e04320dec44d03792b9e21e8ae6883b009c20e4b0984fe257a556c44b15591186223846092ef00a44bb4a63888e298a583c01d014200a40274b0584b606fa580cb01078e2ac2581c2ab117107be10881ee8227044c07d4b0195620eec5494aff84fa004a57ec02f002629a621b89b4905f09ec4174a5b889a00bc0dc8a5b14d12bee157846c865b0cb44904af9887a0722170c43f05c1072622481c8938b09f44e24a87889205e45434177889205da57bc0db084a0442578c021028129a60c681b9037a269a40fc2ff103d286e0188a68934b00cc42440e381c60cf20bbc1b9116606340cb822902ee26924eac36b03ea286c2c5495793aa05b44ab81a115e12bd61ca84d2837b07ec0de815a95e7104c53e4af1934209c2577c46d15db074c24c4aeb890e117a2e4c36b0b912ba624d88c485c311241704ae78936137425a43c18af617bc1e081da949305740a943c1878213d246dc49b1491231e463818d110a236a05dc85f017516ae1b585aa83230bb40c84ae5903a158405d482d875a20b2571c49b09ba0962564c3ad15912b8619782bc917b22f40cc455d8aba210a12fc25f0a59) (ReplayFast.packedGroup 6 0x147428f87f506f6128c1ba81d3054e0c3c18f832706a6264c18a850b0a1a0d443f9833f15ce1fc42488675080a1a421a9c63f0c6a18e21a8c4ed0d0e1a7218ac68d0d550a9e13a82790fde2c5c46e41d386522e9458b842b0c760fd42768640813f027c1c1841313dd027e1658643013e2e94356409f87060b2c32189930d6609e413a809f0fee1fbc28587f3116a0e0c165864313261acc13a809f0fee143428582790fde074c31982c913760cfc347867b0d260c5422b8393054616441a8409f8596190c0e9863306a60b244dd84630d1e19ec22b809f006224443d3409f88ae0c5413a89150c0a00ec15385930a82027c03e858f0c3a070c582435387060b2c32189930d66074c319827904ea22a4352891507be181418e8869051619ec58d803b08ae1a4c153839306a50b2e13c8677033a065c501893b07060b2c53e89cf03a609cc0cf8a5514ae20243ed851d100e112c45788050a161aac248868d10060a2c21f846a94af1aa433b819d05960df41c189cf032e29f45018a550a3a1eaa52ac6b308ea1ab249dc677059624ec1b98a550e3524ee33b82cb033a065c13c81d30e660b6416d8a9312760e5c1cc845508de200a346c6b309061a32343c4ed09061a1a47dc4910e7d163e241858e91f311cc31f46358706120c243864315e618d20e9c6770d522f541c182cb13de24d41b9837d179e1eac4e781d30a3a1acc356850b09221ea43d3849f087a2d0a354c3830f5919de13a87a08c43009457f45a98172295a0e9c1d317aa23e447d82cc8597107c21184210812104455882ca8b1f121c32a43538b1e16a41a944598ac2179a22ac4550d5219dc22b862e88ab115431084530c59115622c84550ce928562828ad509fd0e0e5ea8a15172e0e0c49a84a506f20df41e5890592162b54482437f86fe2eda5ebc02315fd2eb60d787e08707107c2128bad094a0e0a5d6ca1507722eb427f82790a0a2f343d24bad87720fd41674a15942a0ed45eb4a1597ae129450a8b97175a242a073c0e701992eb613a827717ae0f2c3f64a1584f209d43f78bdb007228545d6895e97b709dc13a8bd991fe1fb25ebc27904ea1fba5d6c4cb08262eb25eac2770f452f4e011882e947728ec0cd4b9784ee1e8c5cb893584f21e92497c093016624d4134892e97a3111c4784bcf859a0b3c17b8b62876b12941da8908979b0df456a49ab9356066a2ffc27904ee1fe445480af0bfd2c7650783e91151253e55b82f5129d285e50b89de82eb113c1a28175069114462238a2b0a220a6a557c44d148a0df40ba834494af0f3458e47dd877621a2376c10b14ad14a637687dd155e059c3f144c9899214a20b2c7930dbe05943d34bcb8842102415e8294979321a45b1c3bf16c51ca658b8868859710ac171840905951bae394801b002e1baa394c72900321b2a557c1610fb9117e0b2845e8a230aac215416982d22aba25bc49d0a2212da539c36b0b9924b6539839d085506ce0d981bb125a12b40cc470b80c2017c3854bc784e228945e3417b804206840bd4bc780520296052875a82eb00cc0ba48dd921210aa467c8cf11b92f1613b805f0a752e1e00f8b86978700e42198bc18042259a5dfc03900252d1601c8b44977b00e44a44ba186ce2d6a2c5c36b0b152e1e219802908e12d9e1e880fa968b0df411e4b41803a2bfa564c0391689063e0a882950062111c01688ab031d01260248215016210a406d491580d22452263c2431475025e0cb84c7012d25060b88940810f021c452486183ea2182180c301085515760fa855c91af085446b4a6594ca2c3a525c0591681291e56483f9844225f2122c24507f1266e2d6836c853307d4525405584ee2e1a01cc85b156a00e45d0827900aa1d3402e82990f4e10fc21e81c90f121ea44cd86de85332e84523829905ca00e413c882d1439291e5d0800d148e1e8a416c1ad10e100e605a8793174209e402a874d001206bc41088370a92165c0ae878100ba2a9441687a305320b9450e807f0f4e026c01c8b550dbd2b061d68aca80ab216c55a8ac100aa2d9c3d04ac197422b043d14ba180aa1e825c6c0190dbd02ee2b480ba948f09e42178a46971309e4523445b83e2116a5b3c27916cd292e52588e092df07d44b74b41833e2d024cdc01913352e1600680a1174209440484b67885e00345234299885e003414c842f001a0a7443489bb05992b36006829d159a024a577c86910aa265c459446795de119a07ec0fd0199266605b823d06f210bc4f2899905ee2d8e1d9842a891b017c0d7848c92df00644b74801873a2002141c283071e0a92508c19b136e28920bac3e7142205d24b9c16f12e52cf61348b8881ff092407f43eb87d614624d8c3cf136112ce13a84b2876301841d8450f87462d8a11dc43d047508c6118850e940309d459e4175806605d2125c0271401045e1258116932302d44c84945928a2d9a5b6c43317192d960118b6c95af10f456b4b2b894a2d9227dc021165504fe010813e82b300840ac44e3887a138a11cc23909f52dfe2518b8496cf0fa45bf4b5981722d9a28ac39d16b1106e1f5851486631124198425f8836097a556c02d1559298613b8a609403267c5004bbb89a6104c2674bb9805a008457f4b1997362c6208ec0b510d2103c08e8997023e06ec0cd49df89ae133c54e8b9b082a0e6421542c584f2)) (q (ReplayFast.packedGroup 6 0x25941df8a0f131a09e413a82f716c60e2c1b981d30a4a071410d8981127a01f41568321141209b4308861d0c2e185430d85f7080202b2136c27304d902b625e80ad063109b601d827904ea1a6c34986830c0a100c5da831880fb00ec4c6867701be0bdc5b183731302086c0cc81c30766074c5078961037e22143d6874d0f5601f43c941c58076263406f83bf0cee0ecc17b8b6306e6074c2928965141e07144b08273049f04843388655049e08b413681be84e71eac28e87ac838b14941b9812104e60a3414782ab0642071424a843b093e0aec3258651054a195215dc2c9057619c2164c2a7057713e40c98238854f199c33682a5897a1eaa11cc03b04720a9423a84790cfd0a9601d868108ee1aaa141c22103b508f617c8300847300ec32088f90c6d048633b812100762f5416681ad04f221c45078acf050504865ea81ad007609e40908871141e08f411c851d05962634141cbad0ed108e601d8bd5059a0bdc0d682cf033613f40cb86830472248435984730d5908f63b781af0fcd04865ea81ad00760b3c0cd84fd04360ea416682e504f209d43f787f502421fdc28e84f70bd2174c245803b0d0608e423986b2840b0dcc5e741c5807208f20c7c4231795062e01d82cc824300ec4c640df80760b3a04fc44b09462e8c266800d112501f60fa8526807700ec5ea407b87d20fbc1a1403b813e00ec09080df032e245403d86490c1e17ec03e874c80f700ec04f812101be065c48a818b0bfa184c03d874c831700ec49a8ab305a2027c0cd89c1045a27ac0cb8ba50912121c3564121813e00ec13a80df013200c43d040df813e00ec0cd899710d1027e04f8676817b0cac541409f838a00ec04f8935156621a41df8a7d017a10a4193832906560b6414a82971756111c018818f1156139c22a86f50ed61cd404e80de817b24d404f803b10d20efc4e881c505a22d8c05e881f006210bc21a8447052e21e41d1892f007624d455989d7139e14a40c584b50c62189c31784a90f5102f649a809f007621a45b180bd052a0a5c21a8a6c817b00ec04f89d1126a21a41df82d102422d8c1c58ab314fa0fa40e281ad0a2a2c0c1d18a09092a02f410d8199117e070c4448529031606fc2fc862d0c12189c31486250c1a091c18e83e300fa17d205ec2050a661d8c3f18491017908160f884d10f560a8c3d641c5806e00ec04f8935156609d40e282c90fee0a941878423065229f414186850ce60e3c102428384f209d415382bb071e0a0c1ff8b810b190b260168296854b00ec04f8935156609d43fb8a03179209e413a8421071629f410282a706260a942c685ad05760ffc1b742bb8d36120c34a42a78cf6120c33a420584f209d434786850ce61a2c28f851d09260dd415241c5864e00ec49a827510d22d8c15687a0831f07140c740df8bfa18042418604817b1a2c30c807d0c0102b62d7836c807702b420c841707f600ec164809f04ea09e43f780b717461fd405e89c30a3a1fda05ec27504f21fbc05b83430d4a1a6c30e80bd0c1603d406f87c4817b09e413a80c3017a196c3038205072222dc2a7836e815b09d401d82790fde02dc01d827504f21fbc164831f013e270c5d1834906861fdc3fa849f07de1fcc289842b0a160e7c34c86af097e12f433084c90d6500ee01d809f062a13ac17e80ad054e10940e985250f4e1eac1558a7f0a3a2e743c981f50cc5074e22584a316f61312056c03b05fa0b2418f809f08a202b40e9842b057a0fbc1a18341001a10d414d41d3859200ec04f835903a50a8e28e83510d3612fc33140ad815a06b404f803b05920bfc17e831f032e2454151842b07de074a151c02d084a0ab4171829b003a10d4514804c815b0b2418a82fd05a60d4a01dc31505fa0b24169803b105a02b41a98a36815b09e417e809f00760bfc3b4882d00660c5427582c9063e298c2888a3905b60fd4056873280770c5427582ff05fa09e4164831f013e0b4c01d89c708561da43f0873307ea06bc1a9880314c628e4056c0ad013a17fc2fd860314fa13b4302403b862a0bfc17e82790592027c3b487e1035e09e418f82d306a6200c53182ab14720a8c5768a03057617ec323803b0c3d0a8e13c880305560e2c21284eb04ea138c40285130a161a8432986990cf21aac53e83fd06361acc151851d06eb266c2c6435389d60b9422885f1092227d42e8869d0c9e172c53e847b09da1ab21a8c6b10d2e130432f431585920c7c04f82a7126a0c543d6842516a60e741cf8357147e257c22584a510ba0804592849506a227a448543518c8e192c32886450c9e114c25f880a862b109417f82fd059206b416584a5147e2d4c4af83570896066c114852d12150b2e3b881ad035e21c43f442a7813e0b2417e831f08560fbc0e98934851700e421d423b835e211a0e9c0b70685027e35482a704f20c541a882fd05920a2c04f82cb0a3a0d4c403837706fe074c1fa837509da142c34e8805092208ec40143758c821aac350848509e2194c0c9866e86a70df43d54351813e0d4428e86a886a30c54153838304f20d44403837f0fba2a421a8c3730e510c561658383063e0ca41a989930d520ca418f809f0a360b2c1a88353062a120c24284ef0cca064c324435186520c7c04f82cb0d5618fc34584ef0cd6064c244864e854f027c28d82cb070609e413a87f70fde) (ReplayFast.packedGroup 6 0x17342c0884e87a3111450c4389834609c219bc3b3009a1d44181c06106350b6e0d78418855b0b5c530414d84f62f4207bca6f06e1023e030805d158501b647f803912be129406c814d06050136156804d158e297c1e882db0456230c2f9808f00da03da16dc145158e0b6c1e8822b1186279c54d81be86632b1c4f1806d0be50b9e26c84d0859709e409482a2855b0ab4026c04d0f010ab61e8822b118617cc26389c904ba140a139c05706350766150845e81cf112c50d40e3833606640e181bf04ca28ea026c04d0f110366225888281ab016402e870c812b2adc03fc5a50b120dac472404d86261e9403f827d01ba013404a87a701aa058c00c80df0dbe06b41738a2081ab106c3d3409584fa0f7c18a81f501c61eaa026c04d012a1d3401dc03b0f4d0256026809501aa1eac3a6844509420bd40d784b306a60d9c1ef85ed08b5025602680950e9a0174027827d0f5622c43d440d58b1603540fa857f01b1038e36f8ac913e1036609481d881370d2c19b80e680ff01fc38d409587e2162c1b581f510c215fc0ee85a501c501fe02c8330809f0d042be81e3096a20f201dc2f50075013606e87a1009e2af40268a1b08b2112c18a82d90df101361c4804f0f422af41658145005a00742548aad055a02540268145058201a416682e5013609cc02e80d9035e15bc03f81630252152c405857b124d0b06203819684e70b643b74095855a10a4223827314c5013e3d082cb028a013c2298a1b0062283c17f88a9088e0ea42948457064e0cac14b8095035a0d9c1604457963a0b8c5074453809e0e263a6818980ba110c36f404f8f420f1406e802d009e283c17f8b1d031210ac049c32b0125062658e8a4f141d013e3d082cb009e062438784db0ed5062606c845702c6114a06cc05d1691013e1c482f7015e007c1c482f7055e298c13e844711e200b457f8b550072061444188e708cd0136026804f01b2269c0c4445985fe1084550894888af006c39a443b88b20d5a209c41315bd0b2e165831308ae10ea16acbc7144a0b521e2c2fd0789115e22582d9100d10ee18987ee87e30d04430430387962af452982cf08420fc20a6c435079605344348a2705220bf4181414d86e605321f8c52d04ca094c43b4313816e23fa165c27d087623c426683f111060c4c40a82cb102d105e0fa82788627216c50d827d110623c44a484170ef61df418986d887e310ec26687ef14360fc42548769082f017422186f287e309f44788a1b0ed206bc5de83f108321b421f8c01b07c6159c2b98a670e12078c20b43799656270c25283cb148a0de41f8443b899a1fbc50d84570ea6220c13e843b093a06bc21684e289cf006c39944e3903620640fa8adf108a238222bca1b08ae1da226dc01b00b2131222bc05d035e115c25484db12b215cc1c186f289b70174383844380320584221894a88af06bc02e80390f7625642b984570706252436843f1920a0fc42828bcd09fd13364af803911fd13260fa87aa898b0d0446a44c385422daa25fc0b7097d0b661a8881d05b1130602d8722897f0bb410288330b12243225ec05f091512d646583a2895300e44aa449586d61782249c8fd156d122e00c831a890f233c45d433180360c6a15dc2c705761782191c1e300320e0c53c41c987160d5c10d856112a505e60bc833103920abc1c4843d064611aa242c1e308f1120e1a0857c88ff161c48382c688f30db41b7857b0ad2244a23bc1f1067511d60bc8afa88c70bb442b445780360f8a180c30106a111562b4836e88a706bc06f42c7858e165c1ba43c18b4623bc1e04451840a16245d088ec831f0df42518a451532063c1a24443868215ca216c16301bd063e51e893f005a063a20dc35115ca0d5a01dc03b1671106601d88de882f00ec5254413807615b2202c03b14c9100e01d84c2880300ec55343fd807616fa1fdc03b0a6d0fd601d896a87c700ec4bf43df807629721d9c03b15490e8e01d8828873f00ec5174393807628721c8c03b11e50c3601d830c871f00ec23f438b807623021c1c03b11d50dee01d853086ef00ec2974375807614d21b7c03b0b890db601d884086af00ec2dd4353807620821a8c03b0b790d0601d853a800b00ec002433b807615e2190c03b10710c760c2804a863700ec29c4319887a09fc4f84315807629da189c1e312dd0c3e01d883e8603208c47642d9807607d416c42cb80760b2a16cc14f035a260441c42cb908215ec53742c983ea0a8a087c03b173e2ddc0d681f1061a043c15dc2e5152d0a9e0d28a24854b26040ed414b85ea06bc0a542a3807620aa147c03b02c220aa146c03b09b509e601d897084ef09fc05b889a84eb09fc46842738732119a136c4a3155d093e21e8b2484730ea45654205807610b20e9c2cf144e2b4a0e2c8670bc1062e0fa87b88243058437240df807620da056c03b0676210201dc27700761e8a04fc4cd0886135a03ec44b09461334400809e807724d401d8677141e263401d82cf01be048403e867700760efc1668bcf015a0d5c20d8198824301f401d8677059e2f3c0cd83570835037e33b812101be062c17e89ef159e09cc32a40df8cee062c191823905fa02b601d867712ca29f40e182f700fa2f3c1028acf032624b41cf8961037e22143d680ad054e093a056c22105461f3a03ec03b059a00ec06f83b30cee)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce15f807d064e0cdc00a80b704da01ec3c980e10f12069c03940c3977e275a058cb8d0f1101f6193807d010f00b4184407d821a0afc193844b09460df419b8015016e227c1368a4506ba0d64043818f153224fc21f8bab0846103403e84d708ca0f6c0a080b1018624941db4087864e0cdc04383b4821b0cdc1b483370dd60c9c22584a306fa0afc05b810d04da29141e4808707ae103426b81f107e9021e05b84a306fa227c1ac8a45066e005415f827b02060f0c08a807b010e01c41978baa80f70df405b844b00f5101e0fa82a3123e09e21e4c8e30fad0dde38780170da90da636a80190ec10c9e4a88377076e0da419387aa86d30edc031833504f61e4c0198368876f0cdc1dac71b002e1b7a1d3c6fb002e1cea1bbc33706ee1e221d1c22106410dde19a801b003209ec36f885b005a0c621b4c85b06310d3e13d8012867f006c39c4337880a1d32193c1a703ea22f20a1c141166e050a18fc1e5111d0c2605b825e86072704466407b80f60b74193831f05290bae5e184fa843f1084184420d8a160b5c23d41ff978a1d8a0b9c033043e111c0b7815704aa10fc0b981ff041a24620ddc49b037506fe05a81be843b08744cc42c984ce2cf2159c0b515290ac6223891a855f10842874297881222b213acbc312ad097e2518b8282f311240bc424380b61c2a0e8c0b5140901260e8804884830cfc58c421f889225ca005c00b13b9087601c8a8881c3049407041bb887e29320d9c441097103f605b80fc830b078c1ab88c9061d058e223847482531b9c19187c0822b10ac05c83b706860fcc5b7410788462a32070c11500320054070810704fe04a441386de825302dc083c1070f49039605a80e4820f061455a81630366041c030812882c7061455a8107030a06cc3d38163075a01840068b0d161e0d5c41985a510be16cc172833d06ce1e841a682970f560a7c575892a836701340708107030a1edc255816301ba106c00d80190dc21c744db82d501a625dc14f8390830b04540008185043a041c094c7a702c6040406f83ad035a04a20c2c0e1022a006417583a6822b041c10e87a7098a045403087808253230c3c04107820e06cc0948039002227c41658a40825306140d98107007200444f8821d156a04a43d54185836608740838ab5003206120d9c107156a0c0c10e41858f420abc36f410781c2087c08385f3033a230c0d6856b0dbd041e461822b0be623440838185087228940dd89bd0486097c28041858be6230c11588d10872041c51281b30486090428283bd14e9041e00f8029030a034c13a804b05660ac404480f301f6041c5d84275803e061453841bb887a06ec26e8275030a160c25b8a2484eb0f44196854c843f038410f801506d209d413f8827171909d600c801b0e660b24379421f809a1e040708275066e087c13f88d1069d0cde1b4804d0f020c0c3fc42758f020c0c13a804d06d2038419b827b0062004c13d8bd107462dfc0c5837687470c54380427581c20da4026894904ea204a1b4c78106d20e8c1da83ad07910f3e00d871a8793000408043b586d2006400d801501c20e9c413827b05921cba1d3c015105e1bba1d1c369009a038400c801b0e620b243784377917a06742bb856302c21c121b4c21d06061e021adc0590e610d3e18a86f0866f0c5437e431d86d61eaa164c029136e008c05082d501a60c72071c9b716ba2842070c0e10f0202d4071423980be015c398423182060f3c49889791722177a0cfc96d122e177a032c3770a8a00142e782d7033e12041d1806503c608c20dfc22b1186177c50283c91501038e0708781028a08ac46185f301c6070c0df825b140903964d8893081c3039405b80e101ca013419b82c904721d4c1d6806102010b261a7876501ca03843b58163069a0b243ab434f809a0394070833715821e0c1ad8163069a0b24520434d80722b7219bc767035e10b43db40e181ca02dc072804d066e03841a683690ed204a41a74369869a01840708005083201841d68495069f00e41a78756869b1d9c070c34d158200e400880e113e229021a6c7f90072004417a81af12b627c43dc433781ca01343d18337069a00643b28769055e1b521a6c061007200441a68161068215cc49989f10edd0d3e2228ada869b00443b287690daa0eb45318367067a2f442d38ac50ed90cde072804d0f4608e6560885a81cb03943a6421f80c20bb423f41c180c2122a072c3b3171a039410e821f03820cdc3d3816304720d9c0a54239894a08e41a4433781ca087c16584a50f421eac0168b828633228c38d41c180360bac19b84a5076a1eac38d83190f5221644db830f075214640e04337961e0c5e42f857f0ab90bae4a487a0843f08741cf8b0e81c30bbc0fa805d035e14cc435840701c216544dc421d809a1e8a072c4590ed2116419b801901ca1b52094c36b0252175a072c459066e0134072845a82030bb441940e5803600043b383ad062e1db4187883106de1704419821f043a0c442aa834f069a0bac08083a701c90c5e3b384a7050f20c441983510b820c44175882307c20c5c1b4828688b711644a4876488b31e940268ac10f4504a62d3857f0b3e20744998129124d0fae1f58500859707d416542af805a0abc223884a88af112c229c02d17111066587877880e70b040394407835e0bbc411881d0ba6) (ReplayFast.packedGroup 6 0x35606a831a817302e41e682d112ca289c185841f16f2258a14ec0a112010a6e4db8a85033608a44a040d581aa123c3904299859e21a451389ed06150a5627683c08527109421083d284b3015c12c429188162a3c1ea428f85420e42145c2e7095d09b64f784d082270ebc11085c881830d1c1a480c106b209b2040c113010109b61208387082a03d212fcb650106074212cc017013a151c1bd423b8af60a0a0e4c4e91396108453e418987520ff20a4c2710346065a068c2a1129d01f621784ba807f00fc03e82bf005a06243d58031057e00b40e48161126615cc5e288e8807f01f401f82bf005a062413d831b00c2016c12c8780807f0afc016818d00fa0624070827b0292111c11d8161053224cc2b985710a8616945e283410af6018402d89270f02078410e825f13c2251c1c6836705360a7414f82ab05f600fc1ee835501a1097e452873a843b229438741c9843a1b520a4c07d03ea0afc016818d03120514294828f01c21bec1d58b0f0392217c0a44189800200640c486f880fb01f43c941c5838a0b1a03ec1ff0476063400c84470066121412f8b89040a1e045e2803304f6229403e87710e1e043e1d5810e84bf05dc0a684050ed90966452873884770afc01686de83ff0afc016807b079208ec586803103fd08ee15f802d0a520f240c68b0d161e15a411d85e70e5908ee13d88a50f02087e0308b2880f70afc016821f0dd62b440c6823b0066113c15f8b89040a0dbc3c085a5178a15a43b588bb00f606741b385f3128e1dc211dc2bf005a2b4436a821f0d960d4c2cb8174843f00cc0c6844f04f62e240e0c8a50f01063603587db031a0c5410f418d857e00b40c681c0843f01ac15f802d0de506561118194831b01ac13d86f30fc21f6c2278033097a1da40c6815d114a10ec39941c18f0200b403586f303821f6a10ec05f03130b2c18d40f7816a032c5c584d4805b00b45a5878080ab101c3ff402d8f4603dc10e802d04f6015444c818904f6226401c8281075a0184102836d0b8220cc41885a50af60bc417483e1067a0e341b88321124e086c0ef819903362764153418980720eb4030883113ae248a07bc21d005a2b443c983ad00c20a042e08205106620c41f085a506220cf41ff8789071a0db42bd80f7110d015651184fa805b01540c483ad00420184016827b158220c416b80c30e1d062e248848c80ab062c0c4806b0fc2060c035876900d6200c0d7805483170bac0c4c06b03121f440c5821d08ae2b2c3b1876f07461dc2043c2cb010d062e10e844f08a50626016806b031603840c4821d80d61e920c5c7db15821d820c4cb89075a113c565876282eb0b5c44b410f85ae2e62035c06b00620c24087417380c21302049c093125d043e08787aa82c70094429410f85b201ac3c9807d889e231a039c0b7109101b657c816280d7097c0ba806d00e601ac3a3406d80e601f403682210eae0c843a5406d80e601b43b8406b84be01ac1e6896501722d641688a2713ae0bf45888b6e80e7097c0ba87ab00e6104c3c94073821e097c0ba806d00d621c450f817300e606b41728189143e0b9443881ad0066113c09483930fa506261c987d4821f097c087817584f60622087c07d00da1eb43d5822104761e4a036c25f00da0f2c47f898d10d228b401c895f05c60a441f78b5280fb097c035807d021e21c450f8173035a0b94090c121061a0e4c405412187262032087cb7f09460df4225806b00660b845a68961168a096451584fb055e0af2039c03304be02e403940db91ae036a043c221010d01ee019844f00f62742086c2f705522672043c483108501ce2d483cd12ca287c51382fd043d01ae035874900d6021c039810d16fe1d5c0fa828f003e1b4a086c10d16fe1d5a086c10d0e960d5c2b08007002a113c087815d025e078c3aa849f043a2312086c00911fe1d62039c0730ea101ae043806b021a04845bf818a824304845bf878e824304841a885d30f0e001c2278871104a2792090c00911fe1e42086c0730f1901ae0438b7f00d604345bf83f503ea08140048007002a04845a083e30e3d0436039810c80d7021c12f806b16fe1e740ba836d0af609b40d6830d05ca0b44434877f075208841c5426d8336086c1c5883d075222d43cd4175801223fc3cf406b810e002412f8b7f000e113c035826d13ca0bdc17e8175093e1e642278007002a11e2136c44f025321c413689e480d7021c12f844f0012001c43889e517260bdc035800911fe001c22789e505ee0bf40ba849f0f0a017400f812884db06b4172830c84bf01cc3d1421f96de0fdc591842b06e60d0a035c3cd12ca03d41fb806b05c505d60ba8373179e262421541898896128c1458188810f021c3c4418b88261e3a043c0b7010d045641d836e810f062c043811515fe00b43a5835706a20dbc2b0881d0312299c18b86da824306bc1fa80df03ea04820c4c44b06fa128c5228acf068a0efc1668295120622e208ac087022a062c1a7802d0f2606243c04115879a2bfc4348a2705260bf41a183590229063e5be84688317021c05b803315fd021e05b80730f1a021c039875100e6062c12f802d0f2e0b6c370418b80e61e5c086c18b07e9021e05b887480fb0f2c252827b089e00cc42e8b45007228fc5958a1509620de2039c07d00e60eda03ec087064d01ee515821f13fd)) (q (ReplayFast.packedGroup 6 0x9c20d5c03108e106460218b26831b07c410285a50a160ff419e84f303ae0d9c28d828a8303016c500417985ae0ec20bbc19b034205d6113827082e3005c162416780d60a5a0adc0110555029603580a482af01ac4d940c3804a030a01fc125007d01ce13f807282a7008c15940cf819e00f200cc1250031019e033803c808f011c01e414d857e00b2094c181063d01a6034803c82270fbc1714107883e041a080c2231351020621182e2807b1e2400cc74d007a09dc0898081007a0064094814d09ce00043fc82ef02020b0c1d487c905a6177c08685e50446089c21b8193128105363d182ef0002215c3d64129803200f40408113079e04a4226829a82531e8c3d2831d0925044e040803d022600ac13e8584822700f4040814d02520f3c153803904fa236c3d682a70226201420085e28227044c3c08abb0f5104a6040803d00320f3c09482a6829b09f40408015007a00ac00c8aff16da2834094c35110460bd4144831d10b50206040874c8247017402b8722822f0bbc2ee408181020c6c02f87a2810300f4040811384fa043605a889a81b7087c102403d816200f43a6407f80b61c3a03dc2ef00be124c528883280f30c045288100807b036c01e807b003100f620287a301b6006418d86df0f4a09f401e88b1040a01fc3d5403d840a16242a187a702ce0a8401e8079050903a638182f50725036e0c287a881ab003447f40c983c60a0a040c3b30f0101ee5ad8367096501663af80590e29006600c878880db008c15981ef12d9019624f835f01f9013e37688d8803300643d0403781ea2de45b74019809e006401b802d00ca01b4035818d0ef101b63b88033089e01b421e807b09ba2b8c3b3836905620d9c1bf894715ae03a42d3407b807e1d9a036c033089e09ec3b6876706d2078c1d58a470f02087402d82ba80cb01ec3b34037810200dc3b88065019201b43b740c9889e00cc094408180ca05e436a40658066113c3b5887113ca06b417283928033019403580a5010200b402780c9006609ec00c40c98066113c37886fb007e017c17983ab08c223dc2d080db06960d9c15d8ae3002a1bac37b82b303c6291c3c0408180ca00b4019827b0102006600c831b00ba070411c4081828a07fc378406580ca05e4032804f0f5a113c01989e505ca21c40d6830d0f5601b6227803313ca0bf443881b1036e0434230898301b610ac064827080cb113c01989e505ca21c40d68080809f1e2403287a1002200e4506800d089e00fc440804f005a03b424287fc809f113c00689e505ca21c40d6804f00da02061c987a6809f00e4008844f110200340278369022d013e2278011007221c40db83c511021b7c00c804f0102078c146404f8032017402787a881031f3409185d480cb01943ec8761022600b413d80330226228c37580d5118608ac0d6814d00be0dd42a4857505e60ea4040414d84e61caa06ac6eb01a9044e089803315fe008c22789e505ca21c40d682590e31044e4a486dc81e3015c393406580ca1e8413d80330631030611b80c480cb0194060894901e2044c3a64117890a1db2089c44f006627941728871035a096436f40f18066113c3b386f100ae0e0c19185670ffa05345a887fa8183006c3b287ed00ae09f444d86ef0706013c2b387f3138a2d443f840658036051402d8065007e1284060804f03fe093c3b640c180361012032c0c100b6006c27587ef00ca006c15640e983be29ea060c0c100d62f62060c0c101ca1e0400d806b0eca0e7c2ce8174818301ac060802b01d21c440a9840481d301ac118878100c2122c37740c180d61cbc13f88a280cf296c023c069016e019c03480b7008e01a413f88a100d600bc46384351166228c5d380c101de0aa2033c06904fe00bc07281b91166065c4e088a10452019a034cad100d102960c687f880d3045c3c481b900d222cc0cb89c1118608a408980a501e2067407440a5970a02940d5406780ce1d6a0a9c01b00321b3208bc11714b61eaa08bc7a100d206e445982290436230c4e0802f0f1202543c0811702e211dc0a9411782ee0dac0dc8197033a22cc10d802f022e121c2d586f0822f1bd400c82ae822700bc0dc8069032e270453488a100ce230c45982290eb5029601781b5014903c600c86f281db0064378406980d2216c0ab40e9843600bc157406995a201a43d687a102ae1e8c3c48077028a2ad45a780e90b32078411d40e980c208841d78191169e16642a9857b0bde03a40ee84f70492045c2af81f680d3055c01787890372066c0cb821b033a1eb403480f101da1cba078c0690372065c0ce819b0436296c01780b501e2044c076873881e31c8c076c01b055d01a60dc89c1032e066c01781a300d208b413388851342094414e85b480d306e40cb819b01da03c44808069059d055e0e58047805e06e453488a11146011c0ad815711a222140dc802f0eb62d5c599820310a90af6030835a83972bf401181ca855f0d5c19d856103e2292409642a983722154480832505510aae06683e714e909a608d83d2823f047c42a4047837200bc22488b3138208b4133826913420944023418f831e11aa154c02f01222d5c05988f5163d0a9e0158b408407108c08f406d80da298c4e28203150d0a5e01882ff11520a5c590426f87da0f4a0e5c1b9060622cc11381b9032e09bc0e58b2f163d) (ReplayFast.packedGroup 6 0x10dc0ac8068829f1da40a7803d007226920a7c03d0eca1dbc0a786d482cb10a427289a2829f10fc0a7891c82bb2f0401e415b978605620a7c2a10ed5051e0b68af0828b0a843e541438e9a015c38d414193ae019a023c2e3008d04fe43980c2826f054409d412994462dd208ec74100d61d12010c16d178609d40108141019e081c0dc8b1e81ab069c4fd40c3933e0472029c27d01aa030c0294125800a013208ec9f9044a2d7208bc0050f11044e002810581c21e22029c8ff0072014a023c2cf140e0b3200cc0470f26296c00c4047824a011c3c9403782060f3401b40f78206008c5d3806481bf020c0518ba901e9030611b8aa881730d441518823103a05740a78b07035a0a7c4bd40b784aa2a2a04cc2ed000629441804053931a0f2c2528b09144e074c282811316a613fc2658ad4808710c44eb40298dfe005c39f4005800a05f401440058052014c04c80b704fe009c41380050e9a10c401480b700f61e8a002c0050052014c04c80b704fe009c413844100d62d643c080430f521eb41108189035502664eb8053013200a405b827f004e209c102859b0e9a1e8c08b871a8133014c01480b7000a009c59d841d15fe015404c81df06de1eb41fc8780808702dc5ac8a59004e2bfc0f581a50276066402180c08133009c082405380a610fc04c405380a60266014806b0285014e1b7857f083a014c0948a250132058c2ab8b2c813304a40298029004e0dbc2bf841d144a02dc04c803b03be0a9204cc41d0305024e24b83070665015603580b880a700a40a28027016e01ac13f886c80531e940148005088205ec014803900aa252400280270866209c0a2805306de0c5c3d5402993ae1e9402a8093083a276c51280df0052252401682ff023a026206fc055012610744ed8a25026e001406f87ad0e361e040bc87a281bf009c09b8005057e065c0bd813f033a07b458a81bb09361e9c0ae81d881271e9402a809302fe2c540ae836f10be03da049cb4b012600143d0874d0f462a7c3d64093883a276c0bb8299035a0ea415f800506a60db41ef80df10ca171c3d6813f02ba063458a87a880ab01540498027007220bc21f8143828a05943d086df051e1e9a087c1df027214fa049c055087e0dbc04983df10be051c07bc94b0e9901564eb87a5004e056c00280f700aa059c002814281ef03dc08741438f461eb436f81710e35043e00287a30f5a043c38d40f782b603dc15f8005028a05fc0a1813f827e1e820bfc00502f71ea43c08abb0f5903de05a841d030607940138141042a031406583f30696085c10480f706c208f45ca886881ef02d401380cb0696001407b833908420e543d0826d0639056e102874d0e360ed41f14137970e107409b403b80762c9a09bc9db030504160c88140815f07ac09c8a5880a7110421980270026056c0bd8137020a05fc06985b101ee10a41ce8053132202ba082c43f088210c4217810504ba07da082c43f088210c42178b3104e204140d0413782f6009c22089cd032e066c0bb81b1026e034c2d880f708520e74057805282b710fc2208431085e07940f5813902ee066425683db02b5023e04782430f8d06ae43482cf144e22fc20f830a8317098407d80f30a4609ba0c1ca2502ef05dc0cb417395ea03da0adc1c915b1050e0f68b150bb61104013849b0376050c0d982171285036600b86f680772bdc437400580760c4c013818301b2056c0d5803b016e0dbc072843f00d609fc39787f102e60b5c00286ef1132062c3b241ab8076056c03587ec8307069c4ae8197043606b41b7888b01bd056e3d1803b01ca1294013836f0afe056c0d3895d032e086c0d681db1252037a06cc0d9007605f603587a082b705cc03c40d9807603944eb87a302e612fa03cc0b700f1015613d81aa807700ec06c8054829b017c02d871681b3053406c89d7034e10fc0c140d981b206d413d802702fa00c4238817302b506d60a683b481b3053413d8027069a27cc41780d9034e060e0cb81ad0125036606c817d863601fe15f823900fd03660a6837701b21b2c37a82d70315036600b871a812705140b280de80ab00ec3d18055078a09ec50781b500622c4c17f80c30125015601d80550f4605143a681af07be037c0fa81650f560d345dc4055887e275c0c18447025210fc02a8a1b01b210740be82710452066c12d81cb076a056c0f7c1230e99056e1f887aa80ab10fc13d802713e6015201dc7a10f4a056c01d81ed162a05742ed819d0f4e12740ecc357092216cc2e581ee8077056c01d831d0f561e9c3d481f5080504fe3d589d50f4500ee0ad81d900761e9c013874d03ba00a45b6813e83bb130c36f41d982b6076209fc41d03ba04fa0ecc7a700761e8c3a68351036a12442db81d90dbd06d613e8899159206d209fc41d027e276c13841dd894208a429081dc800b005c00241f784aa272a0f7c47d08ba142426c889c83c30c7419e41dd87d6141a0d0c027109a031457a8365131e2a74269415b8252056c2ed81a116be2c540ae88d301bd056e094843f083a05f4138815b004e101c3d5415b8452009c25089f30a42141c11f8501048a056a0e5c0b516cd07060f28a0a836b02d420e89db05a90446388875d02f21dda063c26b018e044410880cc82fb06840be893681e31154097405981e2016200dc01b157106c6113899101a6))) (q (q (ReplayFast.packedGroup 6 0xd940f48010806f107c1f38b6e803b00d400180b5006e003c028890f003a034c0df810100c6024201bc0350006040c01180b5006e06fc0838b6f07a60a4c21389848087000c2ef81d107ce09a201bc0b517a6012c01b804303460e9403a8003008a230c11580e30bbe074410880d7077a022c51a80c11146127421b84d300de04143ca406f8cd2195c0eb865c80db2f4c0518083056e228c21b843308d9011605a8bd3009600dc02181a3030e06a41d280350206008c02282d300e2028c036806f0bbe03d4113808304e2228c06b843708660adc236406f874a000c14982b703aa11ba036c04b006e010c0ce806c808b02d45e9804b006e010c0d18187035206741d28103004601142ef80f5044e046c138821101ae25b403782b708560fbc0388083114610dc219862308da14a2037c0a300e21564194846f00db14a41b78569016204b43c44045806a000c0818023016a01141498984808b010c0d489fd009600dc0d18187074a01d401a80030206037405f83a107ce09041e98423081e0b7415b892108de14a435e86b70d861afc36086bb045e0f9407f4043806a040c01180b50bca010c022404b806a040c01180b5034e1794021801d008b0b7421283ef130900de0018103004602d40348afd133e069c00e88d8806b040c05a8037006a177c07a886904a226ba01ac037078e00d40778a81033500d60e88227016a26f41dd803706622f5c001806d032e06740d381a30f1200f41388045006a2e3c580894501ae054c4c8836102ae077c223804a808b074405a89bd00da065c0d1821b008901b60e8821b016a26f401b819316ca17940e380bd008b06c4020c1df013100de05a833117ae000c081802316762e3c0208945006e074404b8085111900de04589970335000e0818023016a225400183cd006e010607a808d10d1000e03685df0046040c05a889500060d741ac804101be01c44b482d300de0674017835f0456069c02287e507921e240f180b8808b01040818023016a2254001835d06b2037c037835f034e25a40ce80b1008901b60118103016a2254001835d06b2010406f807105a601bc0ce896906be0ea40d38019008a000441880ed0f1101161b785690f1221ec3df81308083000c1ac835d00462254081804500da01c402080a9132210ac0ef83c30bbe031610d809992fa0dba036c003008a0d740368915018a0b742118099135503161af8359020602d40e880f5046a0f0c45c81a3036202fc5a340998132064c0e840999502108c16e406d80060d74032c5e500860b72022c023008a01ac01a889480c7068c0ba404b86de15a4024c52902550116011827f016a057401e800306b20d7408181070856069c021cb6506561792001c04300da00f40118895008601b4025810302a62d6c03288b5008201c418282d3016a127c1cd85b912da0844022840900d60e1c1e8801d127206744e781a30f12040413882470592000c45a83a916b60d9c24f8063009202643b381af0aa20bd40a586b90d8a07cc0af8262809301ac06280490f5d03161c787748093017c4184003916a0ea403587df0ec6012400140438206069c43180430bca17644a640c192da28c44c840b98fd2142c2b240b7884a1084053c3d316dd0286081802300e207342f240918206008c05a85df03a2103c1e9842507ce0fa40a9807100822612036c96d02a6084413f88a501ee01b443e823304bd007605a8b6500820072025c06d016a040c4b682650466012a03ac103016a095c0fe820b040e2642028c00f1441007600e800f0025012e07c89ad01e5003e21989d7001d012617a82f30fd5003e007801980321e22008c271014e068c5b2400f803a012403a80910226099c21c8437001e133c5dd852a801f0074024800f0022081c105820900a214f403a8049003a0244007820b0412014402580a904f610cc21b82b503aa11a2048c00f04f6085c10c84e109be2dc203ac7ab04fe05b410087a504fe09ec1c280910f1607d4070833b04f21ed41b6821b0442077c2d1819f0f01012602487ab04fe01240b6820104f60e1403a87a101230dac0fa865c80eb01d413f804904f61ec45d980b880eb09fc024811302da080413d83850f12132432e827b04fa01d4165809106d60c6c3d7805f0e9d024613f87a480eb09fc13d827d0f661d5c3e187bd153e1ee2024c789016e012413f816d001e10e413d843701c201d40508835012204640fe89bf13bd01d605b827f02da004403a81fd0206095a03ac0e1016e012413f843904f610dc00e8a170182052413f8011087209f421b810901e603d411a807507d20f4c5b0840909ad030613f843904f610dc50b80e1016e0124008827d044e062a05bc11300921e0421c843704f609f413f83d902e2066c4e0822d04a6133c26b8399070210443e8864d0d4e1224344404984fe05b400e80c10226012408080b705822d9205bc27f002210e413d84370386064c138825504b6097405b40c1803a28940d480c10331012613e827f07b210dc3c0843904f601240e181a904e2095412e84d717362a7424c851705ba0314351869f08e619f2024c19914b208dc119806f0f1209f413f83d900921e02062c27f04fa1f42024c27f002209f406280490fa2049a05bc0b709ae03ec1cc8a3482e3066c4e08197049a0e22093c6590c56049c31e416d8866) (ReplayFast.packedGroup 6 0x10bc20e81470075008e00c879302b61e4c00c8013004e011c01d823700a100765348062802700643c981e503be031402840118f2600644cf8011038200640138793003a00ac008824b086200bc21f842f04fe018c035899f001a00a401180c304d605ac0368851009604ec1ac820b02aa064c0098bae804700643c9801d00560044125843f0882001c011402f86ba24241f680fc805300643c98011049610fc220801d0056001c072802380d610c403c83530636170c0148023074e1cbc248820c802300743c98019004e00ac1328267036e0044012c04d0075004600c879304ce06dc0268793036e065c00c813300321e4c13381b70186009c13f8063000e066c1268155086a01e40084021804e01340cb813900750076039801880270b7c05582b901250046035801105e60442005c2df001623ec2ad82d7013a1ad2008c3530b2e01ac19a82c305ae1c944ca811c80170b7c36382d70e5d001e3c980670f2600344cf8007003a002c5118bc30022014404781a7004a013a005c7930042069c01288a702c6002c0ef801302a2031459640218f26001c006808f005e29a4022401d800e1e4c00680c304ce05ac00888a70042023c0178aa303721d6c5198423064a047a008c79302d6001c0068a2301aa023a003c793133e001c224816f003a06940088271036e05540fd8b15002210fc0b78449031e0cb40b28920802310fc00889d3065a268a00ec793000e10fc00e40078f26267c01b8aa300b2001c015803311b2042403881690276077c062819880e306dc107403380b21e4c0158033006e2a8c00680710ece015c3a186cf01a21cf2038c02b0066016c02f814d0d92130c38840598f2600dc02c842f003b2da40cc816b0436007202cc793006e016413589f703e20664037c21b067501663c98b69006f1e4c09481a7001a01fc11c8766801f077c02c400d801a00dc3c940098012003a01dc009007501b600480c680d300244174065801201ea031c00911410166004809a80ab0024468405380122cea025c009164d011e004886e808b002442440438012032a009c009002500de01b8141008601143a689b50b52011a022c06700ee0154025404380ce00dc5ba804300ce00dc0a080210096011c0228204808f00240338021133e09f403240458ee6016438a8a010db1010e0308066806f002403389a500ce00dc5ac8bc3087e014c3f7804190060344379400d80120cd43c9806900820dbc2bf800d0c4200940d3810f00890036004833500d2010421f8063008610bc01b800d1786288c220843105320f1c1dd89ef008e10a45cd8365013e053c01381e5019a03ac0cd81ad02420bd43d0401182d611240084041866a01a45ba8009066a01a44cf827d006e0504010804100cb00bc4508aa3037204d44d08aef0eb60be40594041866a01a401b814100c604fc020406380120cd44d2806880c300244d2405d80122522029ca230ed10136026817680a327e4033403d807a0432021cabf006d00f613f816c807300245e9400d967e088c4fc400980a2003400480050f260b843d3803d0f46010c0ee803912ea0082021c7a10086014601e87a300a200f40068ab500c21e243d080a5005a00fc1d680b108960712028c03d00a21e8c0308ab480a302d40338793007a1e8c3c4885b0f0203841d687ad04420c3c1434043800a1e4c01c8042809b06940ca403d956a00f402887930f42001402687ad0442014c07383210f55014e01e8793000a01343d682210f1201443d0830f0f5200e43a6805d010e1eac2258ae8807b03740298077009600f2029c05101ba00e400680090e9a1e8417f806b089e27444ce8069159a05641cb82e115c1014642d803900a21e4c002804d0f5a0d4c102836d075e088443285a5015a078427b84f50f52126c14a405181ba0cd401c8069040a012c1258a6b0e9a06f418e404b806e275c010807703de01261da831a808721c40db824a80830a6414882cd16420fa40404037807200dc51180430092014c3a689a50f8a0174020831a809300dc511874d006e010c0578bc30072012c03587c500920dba025c037008600e402589a50f89012e01b8043088200e44d287ef0fee2aec3f940438086014c057803714461d341b78bc3087e00e402486e9028a253a024c39f002a2bfc02281a70769011609b8196808717ac01b8bc314461104021874d01a21bcc37b86fb15761ba2021c037040a0dbc061816b0086288c3a6857f1616048c0878025130d010e1408041806e030c00a816b04d6288c220803903ca04ec0d381ab164e0ee406b8365018d00de0028792806b1ffc37c81810e71008e06c8736803b010409e401193a611a2007c00f12cd000e01a80030206008c00e8153132200440df88c3136e08ac51285df03a207a41de808906ca01c421482dc802300744c881df02a600d40818023016a004401b8afd0086088c1138049084a0fbc1f3836300e2179405080f510fe06740d38271042601b40224049806a019401a801d02a600dc02182270446008c05a8afd002226440ef8003020606740d381a3112209c410981e906ca10a41ce829305ba03d40388083114610dc219846d008b0dbc2b480490f1100de008801d02a600d40018103004602d42138107014d004600e899102a600d40018103016a003c028890f020202441138037016e)) (q (ReplayFast.packedGroup 5 0x2e005800706a6219410285a506de000c00083b301c2006c008827d030a02541ef8a6b0012045405d800f03e20d9c3d681df03ae005c1d78a1307f613d41a5851b0a12007400c40118016000400180db0f45003e39c873711621cd2006c0030016036c000c00701c21eb400a80010016000c1d7822106de08142e085550afe16940ed800f0679002e00587a48007002c3d28007001a004400f87a10026000c02e8017004a061437b876d0e6e015c22140138026007c3d0844b0022001c00680e1143601a40188015004220443fe83ab038a016c01c87368043007c3d08069002a004c2258a1b005a001c00681e3004203c200fc0230f46003400f81e30022045400b83ce80471e04006800701c21eb4231805b0045007e3d4801180260044222849b087a2314001c7810006001c00680e10f5a0f3c3d182c50e3500463c0800d00061e9c1e780108027001c0028789000e0b643e78003067e1ce400982730edd004e00f87ff0026002437c401f867e1ce401f805b003d009600286ea803f2aac3d0401d893601f426b4013803e014a005c01d0e9a05f4006801300be002c0038065093e128c18d82cb101d008e001871a803b09fc02a801d001a002c00486e2803b05f42288012801700340be801303c60d5c2b0801d094601940058781004a008a005c00d06da15ec064800a8047001c006800500061bac011812e804b09fc02a874c80470034003802182c21b7a00ec00d03c61eac20b800680331d5c02a86e48027001c002878900322d6c1b3801302fa12cc3a640198f46005c009817d040a050c1e78b0a802f001c092836f0afe1eb43d4800301921e02009c00904fe015436f40118836001a006c117000d002e00381130f59002618a80078f2600640088013004e002400e80cf166a002c003800d00c200840d680170dfa03a436b402180321e4c0088873085e05ac0aa819b03e201ba008c7930032008412581b7004e004c20e801100120092010c0110026002400c80270f26267c0288047046e09c40db8020802f0c6c00b873d0e2603443a140118f2609d400c40098032009c3c9899f0011002e00c80270f26267c00580098012069c001801d11b2042c00881e501862962008c019034e1e4c09d898b02d1002e00c80270f2600743c98019004e008c005844103ce2dca005c0110026008c01480190f26018401e8b350e9a00643c9899f015600340e78307040a1624179800b008229cc01a402980521e4c5ba801880531e4c226801900c22cd4013899f086200a40d281f9148605cc021402980321e4c09d816b16d1008e3c980070046033c02440238026006401387930046) (ReplayFast.packedGroup 1 0xe00143c4800300020ecc00587a1001200b400687670de2122c01c82bc8013002c3d08007000600041d980e101ba017400481670da9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16793 : (runProg 6 (evenMask 217) (s16793,get4 s16793 0) p16793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h9 h11 h34 h50 h51 h53 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6253 u11 11) u34 34) u75 75) u98 98)
  have u80 := (R (R (R (R Z6254 u11 11) u34 34) u75 75) u98 98)
  have u64 := (R (R (R (R Z6255 u11 11) u34 34) u75 75) u98 98)
  have u128 := (R (R (R (R Z6256 u11 11) u34 34) u75 75) u98 98)
  have u25 := (R (R (R (R (R Z7343 u11 11) u34 34) u75 75) u89 89) u98 98)
  have u54 := (R (R (R (R (R Z7357 u11 11) u34 34) u75 75) u98 98) u118 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s16793 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7747 u34 34) u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1410 u75 75) u89 89),(R u48 Z2407 48),Z4035⟩,⟨(R Z326 u3 3),Z1765,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z4615⟩,⟨(R (R Z697 u10 10) u16 16),Z2018,(R Z3153 u117 117),Z6856⟩,⟨Z1030,(R Z2237 u75 75),Z3578,(R (R (R (R Z7297 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨(R u65 Z64 65),(R u25 Z1485 25),(R u112 Z2473 112),Z4275⟩,⟨Z380,Z1828,(R u113 Z2930 113),Z4703⟩,⟨(R Z774 u80 80),(R u112 Z2061 112),Z3250,Z6932⟩,⟨(R u85 Z1122 85),(R u112 Z2281 112),Z3701,(R (R (R (R Z7353 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨Z172,(R u96 Z1559 96),(R u113 Z2557 113),Z4363⟩,⟨(R u74 Z503 74),(R Z1892 u53 53),Z3018,Z5384⟩,⟨(R Z933 u81 81),Z2130,Z3339,Z7008⟩,⟨(R u32 Z1221 32),Z2333,Z3771,(R (R Z7396 u11 11) u75 75)⟩⟩,⟨⟨(R u1 Z212 1),Z1624,(R (R Z2652 u50 50) u51 51),Z4507⟩,⟨Z634,(R (R Z1975 u98 98) u118 118),Z3088,(R (R Z6771 u11 11) u75 75)⟩,⟨Z992,(R u74 Z2178 74),Z3488,(R (R Z7085 u34 34) u98 98)⟩,⟨(R u25 Z1309 25),(R u48 Z2359 48),Z3855,(R (R Z7590 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7753 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1444 96),(R u112 Z2428 112),Z4127⟩,⟨Z334,(R (R Z1791 u3 3) u51 51),(R u55 Z2807 55),Z4632⟩,⟨Z705,(R Z2027 u119 119),Z3158,Z6866⟩,⟨Z1037,(R Z2241 u75 75),Z3649,(R (R (R (R Z7310 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1507 85),(R u112 Z2481 112),Z4291⟩,⟨Z392,Z1850,Z2958,Z4711⟩,⟨Z897,(R u112 Z2070 112),(R Z3260 u128 128),(R (R Z6949 u34 34) u98 98)⟩,⟨(R u85 Z1129 85),Z2295,Z3708,(R (R (R (R Z7359 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨Z184,(R u32 Z1578 32),(R u113 Z2605 113),Z4391⟩,⟨(R u74 Z508 74),Z1899,Z3038,Z6713⟩,⟨(R (R Z958 u17 17) u51 51),Z2135,Z3385,(R (R Z7054 u11 11) u75 75)⟩,⟨(R u96 Z1236 96),Z2337,Z3794,(R (R Z7446 u34 34) u98 98)⟩⟩,⟨⟨Z289,(R u96 Z1645 96),Z2676,Z4532⟩,⟨(R Z644 u9 9),(R u55 Z1980 55),(R Z3104 u128 128),(R (R Z6783 u34 34) u98 98)⟩,⟨Z1016,Z2191,Z3496,(R (R Z7130 u34 34) u98 98)⟩,⟨(R u74 Z1349 74),(R u112 Z2376 112),Z3867,(R (R Z7596 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7767 u34 34) u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1451 96),(R u112 Z2432 112),Z4219⟩,⟨(R Z347 u69 69),Z1808,(R u55 (R u54 Z2841 54) 55),Z4659⟩,⟨(R Z721 u80 80),(R u48 Z2032 48),Z3191,Z6892⟩,⟨Z1041,(R u48 Z2249 48),Z3656,(R (R Z7319 u11 11) u75 75)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1535 32),(R u113 Z2508 113),Z4307⟩,⟨(R Z404 u80 80),Z1863,Z2978,Z4727⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2076 112),Z3319,(R (R Z6993 u34 34) u98 98)⟩,⟨(R u85 Z1175 85),Z2315,Z3756,(R (R Z7363 u11 11) u75 75)⟩⟩,⟨⟨Z191,(R u96 Z1601 96),Z2628,Z4411⟩,⟨(R (R (R Z588 u10 10) u11 11) u16 16),(R (R Z1923 u69 69) u117 117),Z3048,Z6724⟩,⟨Z968,(R Z2157 u34 34),Z3433,(R (R Z7060 u11 11) u75 75)⟩,⟨(R u96 Z1244 96),Z2341,Z3818,(R (R Z7452 u34 34) u98 98)⟩⟩,⟨⟨(R Z295 u69 69),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2680,Z4551⟩,⟨Z663,(R u55 Z1991 55),Z3121,(R (R Z6840 u34 34) u98 98)⟩,⟨Z1021,(R Z2214 u11 11),Z3503,(R (R Z7136 u34 34) u98 98)⟩,⟨Z1360,(R u112 Z2386 112),Z3875,(R (R Z7735 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1458 96),(R u112 Z2436 112),Z4239⟩,⟨(R Z352 u69 69),Z1814,(R (R (R Z2890 u118 118) u119 119) u128 128),Z4687⟩,⟨Z764,(R u48 Z2045 48),(R (R Z3210 u118 118) u128 128),(R (R Z6918 u11 11) u75 75)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2274 112),Z3666,(R (R Z7325 u11 11) u75 75)⟩⟩,⟨⟨Z153,(R u96 Z1549 96),(R u113 Z2518 113),Z4339⟩,⟨(R u65 Z450 65),(R Z1867 u98 98),Z2996,Z5107⟩,⟨Z927,(R (R Z2107 u9 9) u57 57),Z3325,(R (R Z6999 u34 34) u98 98)⟩,⟨(R u85 Z1186 85),Z2329,Z3763,(R (R Z7375 u11 11) u75 75)⟩⟩,⟨⟨(R u1 Z199 1),(R u96 Z1605 96),Z2648,Z4452⟩,⟨Z611,Z1954,Z3052,Z6741⟩,⟨(R Z986 u81 81),(R u74 Z2166 74),Z3452,(R (R Z7067 u11 11) u75 75)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z2346,Z3824,(R (R Z7522 u34 34) u98 98)⟩⟩,⟨⟨Z304,(R u49 (R u1 Z1679 1) 49),(R u54 Z2754 54),Z4583⟩,⟨(R Z669 u69 69),Z2007,Z3138,(R (R Z6846 u34 34) u98 98)⟩,⟨Z1025,Z2226,Z3555,Z7145⟩,⟨Z1395,(R u112 Z2390 112),Z3987,(R (R Z7741 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7748 u34 34) u98 98),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1412 u75 75) u89 89),(R u48 Z2408 48),Z4043⟩,⟨Z331,Z1770,(R u55 Z2795 55),Z4619⟩,⟨(R u74 Z702 74),Z2021,(R Z3155 u117 117),Z6857⟩,⟨Z1031,(R Z2238 u75 75),Z3613,(R (R Z7299 u11 11) u75 75)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u85 Z1500 85),(R u112 Z2474 112),Z4280⟩,⟨Z383,(R Z1839 u34 34),(R u113 Z2933 113),Z4704⟩,⟨(R (R Z775 u75 75) u80 80),(R u112 Z2064 112),Z3256,(R (R Z6936 u34 34) u98 98)⟩,⟨(R u85 Z1124 85),(R u112 Z2285 112),Z3703,(R (R (R (R Z7354 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨Z175,(R u96 Z1560 96),(R (R Z2574 u98 98) u118 118),Z4367⟩,⟨(R u74 Z504 74),(R Z1894 u53 53),(R (R Z3023 u51 51) u57 57),Z5388⟩,⟨(R Z934 u81 81),Z2131,Z3357,Z7010⟩,⟨(R u96 Z1229 96),Z2334,Z3773,(R (R Z7397 u11 11) u75 75)⟩⟩,⟨⟨Z247,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2670,Z4511⟩,⟨Z638,(R (R Z1976 u98 98) u118 118),Z3092,(R (R Z6776 u11 11) u75 75)⟩,⟨Z993,(R u74 Z2181 74),Z3489,(R (R Z7097 u34 34) u98 98)⟩,⟨(R u25 Z1316 25),(R u48 Z2361 48),Z3856,(R (R Z7591 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7757 u34 34) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1445 96),(R u112 Z2429 112),Z4187⟩,⟨Z343,Z1796,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z4635⟩,⟨(R u74 Z714 74),(R Z2028 u119 119),(R u54 Z3163 54),Z6886⟩,⟨Z1038,Z2242,Z3651,(R (R Z7311 u11 11) u75 75)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1512 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4296⟩,⟨(R Z400 u80 80),Z1852,Z2962,Z4715⟩,⟨(R (R Z905 u17 17) u50 50),(R u112 Z2071 112),(R (R Z3261 u119 119) u128 128),Z6951⟩,⟨(R Z1147 u118 118),Z2312,Z3712,(R (R (R (R Z7360 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨Z188,(R u32 Z1582 32),(R u113 Z2615 113),Z4399⟩,⟨(R u74 Z509 74),(R Z1919 u69 69),Z3042,(R (R Z6721 u34 34) u98 98)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2136,Z3386,(R (R Z7055 u11 11) u75 75)⟩,⟨(R u96 Z1238 96),Z2338,Z3810,(R (R Z7447 u34 34) u98 98)⟩⟩,⟨⟨Z291,(R u96 Z1648 96),Z2677,Z4539⟩,⟨Z654,Z1988,Z3105,(R (R Z6796 u34 34) u98 98)⟩,⟨Z1017,Z2203,Z3498,(R (R Z7131 u34 34) u98 98)⟩,⟨(R u74 Z1350 74),(R u112 Z2377 112),Z3868,Z7597⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z7769,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z1452 96),(R u112 Z2433 112),Z4223⟩,⟨(R Z348 u69 69),Z1809,(R u55 (R u54 Z2843 54) 55),Z4671⟩,⟨Z724,(R u48 Z2035 48),(R (R Z3205 u118 118) u128 128),Z6893⟩,⟨(R u85 Z1070 85),(R u48 Z2253 48),Z3660,(R (R (R (R Z7322 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1546 96),(R u113 Z2509 113),Z4311⟩,⟨(R Z405 u80 80),Z1864,Z2989,Z4731⟩,⟨Z920,Z2079,Z3320,(R (R Z6994 u34 34) u98 98)⟩,⟨(R u85 Z1177 85),Z2326,Z3758,(R (R Z7368 u11 11) u75 75)⟩⟩,⟨⟨Z192,(R u96 Z1602 96),Z2645,Z4415⟩,⟨(R u74 Z605 74),Z1924,Z3049,(R (R Z6732 u11 11) u75 75)⟩,⟨(R Z983 u81 81),(R (R Z2158 u10 10) u34 34),Z3446,(R (R Z7061 u11 11) u75 75)⟩,⟨(R u96 Z1245 96),Z2342,Z3820,Z7477⟩⟩,⟨⟨(R Z296 u69 69),Z1659,(R u54 Z2748 54),Z4559⟩,⟨(R Z665 u69 69),(R u55 Z1993 55),(R (R Z3126 u53 53) u57 57),(R (R Z6841 u34 34) u98 98)⟩,⟨Z1022,Z2217,Z3505,Z7138⟩,⟨(R u25 Z1362 25),(R u112 Z2387 112),Z3878,(R (R Z7738 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7821,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1466,(R u112 Z2437 112),Z4243⟩,⟨Z353,Z1815,(R u113 Z2921 113),Z4691⟩,⟨Z765,(R u48 Z2047 48),Z3211,(R (R (R (R Z6922 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2275 112),Z3668,(R (R Z7329 u11 11) u75 75)⟩⟩,⟨⟨Z160,(R u96 Z1556 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4351⟩,⟨(R u74 Z486 74),(R Z1868 u98 98),Z2997,Z5199⟩,⟨(R Z930 u81 81),(R (R Z2108 u9 9) u57 57),Z3326,(R (R Z7000 u34 34) u98 98)⟩,⟨(R u85 Z1188 85),Z2330,Z3765,(R (R Z7377 u11 11) u75 75)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 Z1606 96),(R (R Z2649 u50 50) u51 51),Z4467⟩,⟨(R (R Z616 u75 75) u80 80),Z1959,Z3054,Z6746⟩,⟨(R Z988 u81 81),Z2168,Z3456,Z7068⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z2347,Z3830,(R (R Z7524 u34 34) u98 98)⟩⟩,⟨⟨Z308,(R u113 (R u65 Z1701 65) 113),(R u54 (R (R Z2755 u50 50) u53 53) 54),Z4587⟩,⟨(R Z670 u69 69),Z2010,Z3141,(R (R Z6847 u34 34) u98 98)⟩,⟨Z1027,Z2227,Z3559,Z7155⟩,⟨Z1404,Z2401,Z3995,(R (R Z7742 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R Z7751 u34 34) u98 98),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,(R u32 Z1425 32),(R u48 Z2410 48),Z4047⟩,⟨Z332,(R (R Z1788 u3 3) u51 51),(R u55 Z2796 55),Z4627⟩,⟨(R u74 Z703 74),Z2025,(R Z3156 u117 117),Z6860⟩,⟨Z1035,(R Z2239 u75 75),Z3615,(R (R Z7306 u11 11) u75 75)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1501 85),(R u112 Z2477 112),Z4283⟩,⟨Z385,(R Z1840 u34 34),(R u113 Z2936 113),Z4707⟩,⟨Z883,(R u112 Z2065 112),(R (R Z3258 u119 119) u128 128),Z6937⟩,⟨(R u85 Z1126 85),(R u112 Z2286 112),Z3704,(R (R (R (R Z7355 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨Z176,(R u96 Z1561 96),(R u113 Z2603 113),Z4375⟩,⟨(R u74 Z506 74),(R Z1896 u53 53),(R (R Z3025 u51 51) u57 57),Z5564⟩,⟨Z936,Z2133,Z3372,Z7021⟩,⟨(R u96 Z1232 96),Z2335,Z3774,(R (R Z7444 u34 34) u98 98)⟩⟩,⟨⟨Z272,(R u96 Z1643 96),Z2674,Z4523⟩,⟨(R Z640 u9 9),Z1977,(R Z3101 u128 128),(R (R Z6777 u11 11) u75 75)⟩,⟨Z999,(R Z2183 u98 98),Z3491,(R (R Z7128 u34 34) u98 98)⟩,⟨(R u74 Z1347 74),(R u48 Z2364 48),Z3861,(R (R Z7594 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7758 u34 34) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1446 96),(R u112 Z2430 112),Z4191⟩,⟨Z344,Z1797,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z4643⟩,⟨(R u74 Z715 74),(R Z2029 u119 119),(R u54 Z3166 54),Z6887⟩,⟨Z1039,(R u48 Z2243 48),Z3652,(R (R Z7312 u11 11) u75 75)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1515 u89 89),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z4299⟩,⟨(R Z401 u80 80),Z1853,Z2965,Z4719⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2073 112),(R (R Z3262 u119 119) u128 128),(R (R Z6961 u34 34) u98 98)⟩,⟨Z1148,Z2313,Z3716,(R (R (R (R Z7361 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨Z189,(R u96 Z1599 96),(R u113 Z2616 113),Z4404⟩,⟨(R u74 Z510 74),(R (R Z1920 u69 69) u117 117),Z3046,Z6722⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2139,Z3399,(R (R (R (R Z7058 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R u96 Z1241 96),Z2339,Z3813,(R (R Z7450 u34 34) u98 98)⟩⟩,⟨⟨Z293,(R u96 Z1649 96),Z2678,Z4543⟩,⟨Z656,(R u55 Z1989 55),Z3108,(R (R Z6808 u34 34) u98 98)⟩,⟨Z1018,Z2210,Z3500,(R (R Z7134 u34 34) u98 98)⟩,⟨(R u74 Z1353 74),(R u112 Z2378 112),Z3869,(R (R Z7733 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7779,Z35,Z35⟩,(R u96 Z1456 96),(R u112 Z2434 112),Z4227⟩,⟨(R Z349 u69 69),Z1812,(R (R (R Z2887 u118 118) u119 119) u128 128),Z4679⟩,⟨(R (R Z747 u11 11) u16 16),(R u48 Z2038 48),(R Z3207 u128 128),Z6894⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u112 Z2269 112),Z3663,(R (R Z7323 u11 11) u75 75)⟩⟩,⟨⟨(R Z139 u75 75),(R u96 Z1547 96),(R u113 Z2512 113),Z4315⟩,⟨(R u74 (R u65 Z437 65) 74),(R Z1865 u98 98),Z2993,Z4868⟩,⟨Z921,Z2083,Z3321,(R (R Z6995 u34 34) u98 98)⟩,⟨Z1180,Z2327,Z3759,(R (R Z7369 u11 11) u75 75)⟩⟩,⟨⟨Z193,(R u96 Z1603 96),Z2646,Z4419⟩,⟨(R u74 Z606 74),(R u54 Z1932 54),Z3050,(R (R Z6738 u34 34) u98 98)⟩,⟨(R Z984 u81 81),(R (R Z2162 u10 10) u34 34),Z3449,(R (R Z7065 u11 11) u75 75)⟩,⟨(R u96 Z1247 96),Z2344,Z3821,Z7478⟩⟩,⟨⟨(R Z298 u69 69),(R u49 (R u1 Z1675 1) 49),(R u54 Z2749 54),Z4575⟩,⟨(R Z666 u69 69),(R u55 Z1996 55),(R (R Z3130 u53 53) u57 57),(R (R Z6842 u34 34) u98 98)⟩,⟨Z1023,Z2218,Z3506,Z7139⟩,⟨(R u25 Z1375 25),(R u112 Z2388 112),Z3881,(R (R Z7739 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u25 Z1472 25),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4251⟩,⟨Z354,Z1817,(R u113 Z2924 113),Z4695⟩,⟨(R (R Z772 u75 75) u80 80),(R u48 Z2050 48),(R u55 Z3222 55),(R (R Z6924 u11 11) u75 75)⟩,⟨Z1095,(R u112 Z2279 112),Z3670,(R (R Z7330 u11 11) u75 75)⟩⟩,⟨⟨(R Z164 u3 3),(R u96 Z1557 96),(R u113 Z2550 113),Z4352⟩,⟨(R u74 Z498 74),(R Z1870 u98 98),Z3005,Z5343⟩,⟨(R Z931 u81 81),(R (R Z2109 u9 9) u57 57),Z3327,Z7001⟩,⟨Z1191,Z2331,Z3767,(R (R Z7381 u11 11) u75 75)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1607 96),(R (R Z2650 u50 50) u51 51),Z4492⟩,⟨Z618,(R (R Z1971 u98 98) u118 118),Z3080,(R (R Z6765 u11 11) u75 75)⟩,⟨Z989,(R u74 Z2169 74),Z3460,Z7073⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z2348,Z3847,(R (R Z7525 u34 34) u98 98)⟩⟩,⟨⟨Z309,(R u113 (R u65 Z1704 65) 113),(R u54 (R (R Z2756 u50 50) u53 53) 54),Z4604⟩,⟨Z671,Z2014,Z3147,Z6848⟩,⟨Z1028,Z2229,Z3560,Z7156⟩,⟨(R (R Z1407 u75 75) u89 89),(R u48 Z2402 48),Z4019,(R (R Z7745 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7752 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1440 96),(R u48 Z2411 48),Z4119⟩,⟨Z333,(R (R Z1789 u3 3) u51 51),(R u55 Z2797 55),Z4631⟩,⟨(R u74 Z704 74),(R Z2026 u119 119),(R Z3157 u117 117),Z6863⟩,⟨Z1036,(R Z2240 u75 75),Z3644,(R (R Z7307 u11 11) u75 75)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u85 Z1506 85),(R u112 Z2478 112),Z4287⟩,⟨Z391,(R Z1841 u34 34),Z2946,Z4708⟩,⟨Z894,(R u112 Z2067 112),(R (R Z3259 u119 119) u128 128),Z6939⟩,⟨(R u85 Z1127 85),(R u112 Z2287 112),Z3706,(R (R (R (R Z7356 u11 11) u34 34) u75 75) u98 98)⟩⟩,⟨⟨Z179,Z1572,(R u113 Z2604 113),Z4383⟩,⟨(R u74 Z507 74),(R Z1897 u53 53),Z3035,Z5792⟩,⟨Z941,Z2134,Z3384,(R (R Z7053 u11 11) u75 75)⟩,⟨(R u96 Z1235 96),Z2336,Z3793,(R (R Z7445 u34 34) u98 98)⟩⟩,⟨⟨Z285,(R u96 Z1644 96),Z2675,Z4531⟩,⟨(R Z643 u9 9),Z1978,(R Z3103 u128 128),(R (R Z6778 u11 11) u75 75)⟩,⟨Z1005,Z2189,Z3495,(R (R Z7129 u34 34) u98 98)⟩,⟨Z1348,(R u112 Z2375 112),Z3866,(R (R Z7595 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7766 u34 34) u98 98),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1450 96),(R u112 Z2431 112),Z4199⟩,⟨Z346,Z1798,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z4647⟩,⟨(R u74 Z716 74),Z2030,(R Z3181 u64 64),(R (R Z6891 u34 34) u98 98)⟩,⟨Z1040,(R u48 Z2247 48),Z3653,(R (R Z7318 u11 11) u75 75)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1531 32),(R u113 Z2506 113),Z4303⟩,⟨(R Z403 u80 80),Z1854,(R (R Z2968 u50 50) u57 57),Z4723⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2074 112),Z3317,(R (R Z6992 u34 34) u98 98)⟩,⟨(R u55 Z1167 55),Z2314,Z3719,(R (R Z7362 u11 11) u75 75)⟩⟩,⟨⟨Z190,(R u96 Z1600 96),(R u113 Z2617 113),Z4407⟩,⟨(R u74 Z511 74),(R (R Z1922 u69 69) u117 117),Z3047,Z6723⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2142,Z3432,(R (R Z7059 u11 11) u75 75)⟩,⟨(R u96 Z1242 96),Z2340,Z3817,(R (R Z7451 u34 34) u98 98)⟩⟩,⟨⟨(R Z294 u69 69),(R u96 Z1652 96),Z2679,Z4547⟩,⟨Z660,Z1990,Z3109,(R (R Z6839 u34 34) u98 98)⟩,⟨Z1019,(R Z2211 u11 11),Z3501,(R (R Z7135 u34 34) u98 98)⟩,⟨(R Z1355 u89 89),(R u112 Z2385 112),Z3870,(R (R Z7734 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7780,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1457 96),(R u112 Z2435 112),Z4231⟩,⟨(R Z350 u69 69),Z1813,(R (R (R Z2888 u118 118) u119 119) u128 128),Z4683⟩,⟨(R (R Z749 u11 11) u16 16),(R u48 Z2041 48),(R (R Z3208 u118 118) u128 128),Z6895⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2273 112),Z3665,(R (R Z7324 u11 11) u75 75)⟩⟩,⟨⟨Z141,(R u96 Z1548 96),(R u113 Z2513 113),Z4335⟩,⟨(R u74 (R u65 Z441 65) 74),(R Z1866 u98 98),Z2994,Z5079⟩,⟨Z922,Z2084,Z3322,(R (R Z6998 u34 34) u98 98)⟩,⟨(R u85 Z1185 85),Z2328,Z3760,(R (R Z7371 u11 11) u75 75)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1604 96),Z2647,Z4448⟩,⟨(R u74 Z607 74),(R u54 Z1934 54),Z3051,Z6740⟩,⟨(R Z985 u81 81),Z2165,Z3451,(R (R Z7066 u11 11) u75 75)⟩,⟨(R u25 Z1255 25),Z2345,Z3823,(R (R Z7491 u34 34) u98 98)⟩⟩,⟨⟨Z300,(R u49 (R u1 Z1678 1) 49),(R u54 Z2750 54),Z4579⟩,⟨(R Z668 u69 69),Z2004,(R (R Z3131 u53 53) u57 57),(R (R Z6845 u34 34) u98 98)⟩,⟨Z1024,Z2223,Z3553,Z7144⟩,⟨(R Z1385 u11 11),(R u112 Z2389 112),Z3983,(R (R Z7740 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u25 Z1478 25),(R u112 Z2472 112),Z4259⟩,⟨(R Z378 u16 16),Z1818,(R u113 Z2927 113),Z4696⟩,⟨(R (R Z773 u75 75) u80 80),(R u112 Z2058 112),(R u55 Z3225 55),(R (R Z6930 u11 11) u75 75)⟩,⟨(R u54 Z1114 54),(R u112 Z2280 112),Z3699,(R (R Z7331 u11 11) u75 75)⟩⟩,⟨⟨(R Z165 u3 3),(R u96 Z1558 96),(R u113 Z2552 113),Z4355⟩,⟨(R u74 Z501 74),Z1871,Z3009,Z5354⟩,⟨(R Z932 u81 81),Z2110,Z3328,Z7003⟩,⟨(R Z1199 u119 119),Z2332,Z3769,(R (R Z7395 u11 11) u75 75)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1608 96),(R (R Z2651 u50 50) u51 51),Z4503⟩,⟨Z622,(R (R Z1973 u98 98) u118 118),Z3087,(R (R (R (R Z6769 u11 11) u34 34) u75 75) u98 98)⟩,⟨Z990,(R u74 Z2172 74),Z3465,Z7075⟩,⟨Z1307,(R u48 Z2351 48),Z3854,(R (R Z7589 u34 34) u98 98)⟩⟩,⟨⟨(R Z323 u3 3),(R u113 (R u65 Z1705 65) 113),(R u54 (R (R Z2757 u50 50) u53 53) 54),Z4607⟩,⟨(R (R Z694 u10 10) u16 16),Z2016,(R Z3152 u117 117),Z6850⟩,⟨Z1029,Z2232,Z3561,(R (R Z7294 u11 11) u75 75)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u48 Z2406 48),Z4031,(R (R Z7746 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16793 ok16793)
