import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24831 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 117660831432790) (lf 1204363) (lf 1204363)) (node (lf 11879702673) (lf 141296371073032) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 945847186716147724) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393817) (lf 9076897056040585953322) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 82209907429036952849072140) (lf 7379535382582227583000) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949035) (lf 16375513121) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 9002893891570336563214) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 8043618172539944263826) (lf 7379535385880762466334) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564857) (lf 909835987185123398) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 111063962566726) (lf 8523604055) (lf 8523604055)) (lf 3375425)) (node (node (lf 15637749927) (lf 9150548930943806783542) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443753096) (lf 7453232278088559411208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16174915757) (lf 9224254827052323602458) (lf 16174915757) (lf 16174915757)) (lf 3539313))) (node (node (node (lf 110512261177481) (lf 6346391609265000529936) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136882) (lf 1098966828892192776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 127550328553484) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 8560199085085080240196) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004372998013082) (lf 1125988427595989014) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 67626206978075) (lf 127553416003606) (lf 67626206978075) (lf 67626206978075)) (lf 3473689)) (node (node (lf 52228882915351) (lf 9298140884738121613342) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630403) (lf 1157552661676752978) (lf 1630403) (lf 1630403)) (node (lf 761889) (lf 135256305746036) (lf 761889) (lf 761889)) (lf 3490121)) (node (node (lf 1342130966965354539) (lf 8043744288718243676218) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1679437) (lf 9076680864566774104072) (lf 1679437) (lf 1679437)) (node (lf 13577380161131920359472) (lf 909818389160411174) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342715))) (node (node (node (lf 24740957921293) (lf 8043618164838932889616) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322663) (lf 141301337702412) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854716100) (lf 1108019656671526924) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2072701)) (node (node (lf 963870386017198226) (lf 7896026204447548293148) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12684992669) (lf 1125991174495322145) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 107763280150566) (lf 138003407855819) (lf 138003407855819)) (lf 3211559)) (node (node (lf 270367) (lf 1116985075021316136) (lf 270367) (lf 270367)) (node (lf 179225630408775) (lf 1044909887320064008) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 9076545764274534137878) (lf 1777873) (lf 1777873)) (lf 3277139)) (node (node (lf 12684992683) (lf 8855401035659521736776) (lf 12684992683) (lf 12684992683)) (node (lf 12322848423588720590862) (lf 78068681129996) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727329169461) (lf 9076707902657212792870) (lf 68727329169461) (lf 68727329169461)) (lf 878288798956634136))) (node (node (node (lf 113811198713999) (lf 8043483061248158040088) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 11141390374) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 7305604285601620901902) (lf 135804116164807) (lf 135804116164807)) (lf 1056895)) (node (node (lf 50031738740763) (lf 9150566931048665137180) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 141302814277682) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 137450362978346) (lf 8389369933) (lf 8389369933)) (lf 3506477)) (node (node (lf 161631296618535) (lf 981883683269722164) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485861384) (lf 107761266884616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 9224281846451064619030) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162467)) (node (node (lf 11745452199) (lf 9150666042126304673878) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 16375513100) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 9002893906963499352106) (lf 2023543) (lf 2023543)) (lf 981891931754414110)))) (node (node (node (node (lf 106505) (lf 5829855753602429288464) (lf 106505) (lf 106505)) (node (lf 16174686381) (lf 1157516372826439688) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 1125991174495322124) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950812216) (lf 945863679390810162) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 936836693155233928) (lf 1080947481909264408) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399583387) (lf 16778215457) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901657) (lf 9076689875064563744782) (lf 8120901657) (lf 8120901657)) (lf 3375377)) (node (node (lf 51129237069837) (lf 7896044219945569435678) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 1044943972181000225) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 137452242026566) (lf 14967070935) (lf 14967070935)) (lf 3506497)) (node (node (lf 128104447402121) (lf 1116992771602710582) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486237360290627659) (lf 9076545756577952743432) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16107798700) (lf 9224480007033692536858) (lf 16107798700) (lf 16107798700)) (lf 3252619))) (node (node (node (lf 109962438246537) (lf 6862900443329807499280) (lf 109962438246537) (lf 109962438246537)) (node (lf 134153036562613) (lf 1056780) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158341) (lf 891820483057057804) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243630683) (lf 9076743947946906239044) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1252047979033116695) (lf 711654511487467548) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107771) (lf 1157536165243994138) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 93468823470106) (lf 67626072694811) (lf 67626072694811)) (lf 3277083)) (node (node (lf 86441664369572614550798350) (lf 8043618178033072422952) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 1126015363751493665) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056849) (lf 7231817313704694988822) (lf 1056849) (lf 1056849)) (lf 3260747)) (node (node (lf 102816082649227) (lf 9150566947541339553850) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912724082885) (lf 9076689871766028861448) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974449) (lf 7305793449980110340134) (lf 1974449) (lf 1974449)) (lf 3441021))) (node (node (node (lf 5167620109) (lf 1080943083862753296) (lf 5167620109) (lf 5167620109)) (node (lf 1107989974287311014) (lf 141303753916428) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003847) (lf 93468018163726) (lf 65426781003847) (lf 65426781003847)) (lf 14020102025499227422780)) (node (node (lf 10330573028833030774806) (lf 7527109337371195686940) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341815) (lf 1157532867782803498) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 127554489745446) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408169)) (node (node (lf 1319071) (lf 1135001672554086444) (lf 1319071) (lf 1319071)) (node (lf 963883583378350274) (lf 78074452492296) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1712289) (lf 8560054944608236683286) (lf 1712289) (lf 1712289)) (lf 3424597)) (node (node (lf 1548461) (lf 9298276015816687157320) (lf 1548461) (lf 1548461)) (node (lf 14027448519) (lf 1098956382188716044) (lf 14027448519) (lf 14027448519)) (node (lf 136905641320629) (lf 9076897053841562697766) (lf 136905641320629) (lf 136905641320629)) (lf 900827138058944536))) (node (node (node (lf 113811198828687) (lf 6420178589958019465240) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 2105394) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 7453232281387094294542) (lf 122609976533143) (lf 122609976533143)) (lf 2105597)) (node (node (lf 87421711769739) (lf 1116978477951549468) (lf 87421711769739) (lf 87421711769739)) (node (lf 516153) (lf 891820489163980868) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 14093533234) (lf 14832853197) (lf 14832853197)) (lf 3195187)) (node (node (lf 100067236446375) (lf 8043618185729653817398) (lf 100067236446375) (lf 100067236446375)) (node (lf 110514274869385) (lf 127552476479496) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 7305658335394219212826) (lf 132506789159081) (lf 132506789159081)) (lf 3309923)) (node (node (lf 12819226791) (lf 1080983765792981082) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 909809593067159564) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 8560181056392919564330) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 954870335063883822)))) (node (node (node (node (lf 1677860873) (lf 6862873421732043227152) (lf 1677860873) (lf 1677860873)) (node (lf 32439284441139) (lf 891801246032773128) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211795902611) (lf 909820588183601164) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854497302812360920) (lf 1126007667169984562) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403111059) (lf 6346391615862070296604) (lf 10403111059) (lf 10403111059)) (node (lf 138001528610987) (lf 1157516373765963798) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384921) (lf 84672461881366) (lf 14564384921) (lf 14564384921)) (lf 3490065)) (node (node (lf 103364831715482) (lf 9297996769550045495326) (lf 103364831715482) (lf 103364831715482)) (node (lf 1515697) (lf 1157562556476244038) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 135253487173706) (lf 14967038111) (lf 14967038111)) (lf 3162439)) (node (node (lf 15637749897) (lf 8043681238323460374586) (lf 15637749897) (lf 15637749897)) (node (lf 120410416455883) (lf 7748398197666958622728) (lf 120410416455883) (lf 120410416455883)) (node (lf 1966286) (lf 7453250308979743342630) (lf 1966286) (lf 1966286)) (lf 3408249))) (node (node (node (lf 11476787339) (lf 7822131135164449013776) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 141298384551948) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 1098987168514752524) (lf 121510330785989) (lf 121510330785989)) (node (lf 13946306041455445753914) (lf 9002920943954426413126) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 100615985504407) (lf 6862963500321660567580) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 1157562553523453978) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 111061009776666) (lf 138003542139091) (lf 138003542139091)) (lf 3440925)) (node (node (lf 105014032031887) (lf 7896107275837910876200) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459212463857270853) (lf 1157562558757945448) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 6272640665065582018582) (lf 1827033) (lf 1827033)) (lf 3457357)) (node (node (lf 102266125508746) (lf 1080966173606936634) (lf 102266125508746) (lf 102266125508746)) (node (lf 14832738507) (lf 9076707886164538376200) (lf 14832738507) (lf 14832738507)) (node (lf 16846348531) (lf 9076680881059448520742) (lf 16846348531) (lf 16846348531)) (lf 3359103))) (node (node (node (lf 43433863667727) (lf 6198808653873847435288) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 1157509776159227918) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 111060204470286) (lf 65426780905495) (lf 65426780905495)) (lf 16980598973)) (node (node (lf 972865490711134344) (lf 9150422815860589019164) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309023) (lf 1157540564364312618) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 11408916522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522857)) (node (node (lf 12148121769) (lf 981880384734838830) (lf 12148121769) (lf 12148121769)) (node (lf 1646665) (lf 7748272096877392019464) (lf 1646665) (lf 1646665)) (node (lf 1982658) (lf 882787994900512790) (lf 1982658) (lf 1982658)) (lf 3318163)) (node (node (lf 11142112670088899641358) (lf 1080977168723214414) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972619) (lf 11140382732) (lf 14966972619) (lf 14966972619)) (node (lf 139104933028021) (lf 945849385739501610) (lf 139104933028021) (lf 139104933028021)) (lf 878288799225069596))) (node (node (node (lf 927837191354318991) (lf 7526983234382605828120) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 17248600134) (lf 12416524441) (lf 12416524441)) (node (lf 8191327264458147414166) (lf 882783596854001678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3252619)) (node (node (lf 102814874558603) (lf 6862963501421172195358) (lf 102814874558603) (lf 102814874558603)) (node (lf 499761) (lf 1157540566109143108) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 16778215474) (lf 14832803997) (lf 14832803997)) (lf 3326259)) (node (node (lf 12215238823) (lf 7527172402059630149686) (lf 12215238823) (lf 12215238823)) (node (lf 128106595147913) (lf 7453160220494521352200) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033337000) (lf 9076563780872066908186) (lf 131957033337000) (lf 131957033337000)) (lf 3309929)) (node (node (lf 3288719377) (lf 1117024657439916144) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 84665750994956) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 8560199070791429079082) (lf 136905775308983) (lf 136905775308983)) (lf 981891933633462330)))) (node (node (node (node (lf 40133852274697) (lf 5829873768000938803216) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 945844441561317384) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1107978974740693004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445854496202495295672) (lf 1126010965704917042) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 7526983236581629083676) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261226) (lf 945844442500841494) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885001) (lf 107762206408726) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 120958896832669) (lf 8043735266125826129950) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105521) (lf 1157559258209747018) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 135254024044626) (lf 778321) (lf 778321)) (lf 3293511)) (node (node (lf 58827831894059) (lf 8043699252721969889338) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 909801896485994504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1687726) (lf 9076563787469136674854) (lf 1687726) (lf 1687726)) (lf 3506553))) (node (node (node (lf 13624500363) (lf 756683910691487760) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 141300398063628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 1044946171204288524) (lf 134705007206597) (lf 134705007206597)) (node (lf 138555311407290) (lf 9224416983027188301898) (lf 138555311407290) (lf 138555311407290))) (node (node (lf 118208171532435) (lf 783712105525526556) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107357) (lf 1157536166049300518) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 135250265948186) (lf 138003676356819) (lf 138003676356819)) (lf 3408159)) (node (node (lf 8191210140627843104918) (lf 9150548923247225389096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 116561655931074) (lf 9126903816) (lf 116561655931074) (lf 116561655931074)) (node (lf 1810649) (lf 7453232285785140805654) (lf 1810649) (lf 1810649)) (lf 3457359)) (node (node (lf 11068316686594672508940) (lf 7896161336625625464904) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1695823) (lf 9224479997138087886856) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 9076689888258703278118) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 87420906365067) (lf 7379400274593406222360) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639449) (lf 10805755926) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 135249460641806) (lf 119311441649815) (lf 119311441649815)) (lf 115457138711704186634616894)) (node (node (lf 1269787) (lf 8043699236229295472668) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 1157562554597195818) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 115460130095146) (lf 6241869853) (lf 6241869853)) (lf 3309867)) (node (node (lf 1474732) (lf 8043618184630142189620) (lf 1474732) (lf 1474732)) (node (lf 57729259986953) (lf 84671522357256) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 7748515298953851863062) (lf 62129453998121) (lf 62129453998121)) (lf 3473761)) (node (node (lf 97318524477583) (lf 1117009264277127252) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 13288128524) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863540) (lf 1125993373518676010) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 900827138461597726))) (node (node (node (lf 26939175854093) (lf 9297870665461944008728) (lf 26939175854093) (lf 26939175854093)) (node (lf 33539064487963) (lf 14094180434) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798001593970114710) (lf 1125977980355887118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3416479)) (node (node (lf 102815008776331) (lf 8043591150937750011934) (lf 102815008776331) (lf 102815008776331)) (node (lf 1056825) (lf 1107993268392067105) (lf 1056825) (lf 1056825)) (node (lf 6376087639) (lf 127556503011396) (lf 6376087639) (lf 6376087639)) (lf 3506487)) (node (node (lf 10920940896786848227336) (lf 7896125297933001785398) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 128106595131529) (lf 7231817306008113594376) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255266859) (lf 1098962979258777626) (lf 8255266859) (lf 8255266859)) (lf 3441009)) (node (node (lf 7583703081) (lf 141302814277665) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 765703198936973324) (lf 14027432137) (lf 14027432137)) (node (lf 136356019486902) (lf 8560235099588448108586) (lf 136356019486902) (lf 136356019486902)) (lf 112163273293900))))) (node (node (node (node (node (lf 1597579) (lf 131954482593904) (lf 1597579) (lf 1597579)) (node (lf 16174686383) (lf 10805641224) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1044926379994693644) (lf 16174948497) (lf 16174948497)) (node (lf 66528440295481) (lf 9224471008630530801706) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 82209907429036952849072136) (lf 8043618169236979400728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 17248977012) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 9076680867865308987406) (lf 5973385241) (lf 5973385241)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 7527109338470707314718) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 1157536168196784198) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 115462009143366) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 97318121824393) (lf 9150566945342316298294) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 7748380183268449107976) (lf 1663051) (lf 1663051)) (node (lf 16980222125) (lf 9224317877447106904090) (lf 16980222125) (lf 16980222125)) (lf 3178869))) (node (node (node (lf 110512261243017) (lf 6420178585559972954128) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387172460931514421) (lf 1125988426656464904) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 48933972369477) (lf 134148203626508) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727732002907) (lf 9002920942854914785348) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1252030385236410391) (lf 8855148809891132719132) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124085) (lf 1157518573057687578) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 135249997512726) (lf 52232909905947) (lf 52232909905947)) (lf 3490073)) (node (node (lf 52228882915343) (lf 981871588641816606) (lf 52228882915343) (lf 52228882915343)) (node (lf 1663171) (lf 1098993765584617505) (lf 1663171) (lf 1663171)) (node (lf 729169) (lf 137455329034356) (lf 729169) (lf 729169)) (lf 3539273)) (node (node (lf 1342130966965370923) (lf 9298122885732774887482) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 42336231399437) (lf 9224254817156718952456) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161131920359472) (lf 945847186716246054) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 837748703984304144) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322647) (lf 141302814277644) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 82472901722126) (lf 1761367) (lf 1761367)) (lf 14020102025499227619420)) (node (node (lf 963870386419859607) (lf 8043600157037493141532) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 93469293297706) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 108862791794726) (lf 138003407855771) (lf 138003407855771)) (lf 3260711)) (node (node (lf 270365) (lf 1134999473530830888) (lf 270365) (lf 270365)) (node (lf 179226167279687) (lf 1098953083653816328) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 9224119716864478986262) (lf 2105561) (lf 2105561)) (lf 3293523)) (node (node (lf 1417387) (lf 9150548940839411433544) (lf 1417387) (lf 1417387)) (node (lf 114912858300615) (lf 882783596853706764) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407239156768820) (lf 9224281855247157641254) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 878296495538143256))) (node (node (node (lf 96217938911371) (lf 9150287705672744402968) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 11408850977) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 8559982882616152113166) (lf 118211661586583) (lf 118211661586583)) (lf 1056893)) (node (node (lf 1270064576834273307) (lf 9298140883638609985564) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292319) (lf 141303619682354) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 13153894450) (lf 6241755165) (lf 6241755165)) (lf 3457327)) (node (node (lf 161631833489447) (lf 1080962875072053300) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614661) (lf 108860778528776) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361843598065704) (lf 9224480004834669281302) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195235)) (node (node (lf 12819226795) (lf 1080981566769725526) (lf 12819226795) (lf 12819226795)) (node (lf 5436465169) (lf 16509747212) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 9076680883258471776298) (lf 69827109511255) (lf 69827109511255)) (lf 1135014319085289502)))) (node (node (node (node (lf 565257) (lf 6346364587667236257808) (lf 565257) (lf 565257)) (node (lf 11879653521) (lf 1157518571849728008) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 93461844148236) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445145505848) (lf 1044942872669356082) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 936845490254913678) (lf 1116976278928293912) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 138001394393259) (lf 16778535034) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384981) (lf 9224281842053018107918) (lf 14564384981) (lf 14564384981)) (lf 3408145)) (node (node (lf 10478164998020239958042) (lf 8043618172535514284062) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548465) (lf 1044943976006484038) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 115462277578826) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 11879653513) (lf 1135007170112225334) (lf 11879653513) (lf 11879653513)) (node (lf 1486246156383649867) (lf 9224119709167897591816) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16913105068) (lf 765703199473877030) (lf 16913105068) (lf 16913105068)) (lf 3277175))) (node (node (node (lf 109962438312073) (lf 7379409277394614468624) (lf 109962438312073) (lf 109962438312073)) (node (lf 1499191) (lf 2105356) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 1044942872669356044) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827243630651) (lf 9224317900536851087428) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 87421443301523) (lf 6862945485923151052828) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 945844442769276954) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 10335174682) (lf 67626072629275) (lf 67626072629275)) (lf 3293467)) (node (node (lf 86441664369572614550765582) (lf 9297996775047603634216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5167980613) (lf 1157562557281550418) (lf 5167980613) (lf 5167980613)) (node (lf 663585) (lf 8559982887014198624278) (lf 663585) (lf 663585)) (lf 3293515)) (node (node (lf 837765199746654346) (lf 9298140900131284402234) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432139) (lf 9224263824355973709832) (lf 14027432139) (lf 14027432139)) (node (lf 16577896691) (lf 7748515307749944885286) (lf 16577896691) (lf 16577896691)) (lf 3473789))) (node (node (node (lf 1171471) (lf 1116971880881782800) (lf 1171471) (lf 1171471)) (node (lf 1107989974287310998) (lf 137449758998540) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 47834326425623) (lf 9529868302) (lf 47834326425623) (lf 47834326425623)) (lf 14020102025498824769596)) (node (node (lf 84628054252200188107210760) (lf 7822257242551085383708) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 1157533967294447658) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 134151559610406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424553)) (node (node (lf 1319069) (lf 819750798149206062) (lf 1319069) (lf 1319069)) (node (lf 113263121064130) (lf 639585917232857096) (lf 113263121064130) (lf 113263121064130)) (node (lf 9445732885817342951584) (lf 9002776802378071228438) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539285)) (node (node (lf 1433647) (lf 1117002667207360584) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 1125977980355592204) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664576181) (lf 9224480013630762303526) (lf 139104664576181) (lf 139104664576181)) (lf 918841536568459288))) (node (node (node (lf 783713206245908618) (lf 6641539518842936737816) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416622761) (lf 13153894433) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 7453250295785603809294) (lf 135804653068439) (lf 135804653068439)) (lf 2105593)) (node (node (lf 102815008792731) (lf 1134992876461064220) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 1157533969039278148) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 15570108466) (lf 14832853149) (lf 14832853149)) (lf 3227955)) (node (node (lf 100067236446375) (lf 9150422830154240180278) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107132035271) (lf 134149546344456) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 9076545766473557393434) (lf 136904835670185) (lf 136904835670185)) (lf 3342691)) (node (node (lf 11745419407) (lf 9298276025712291807322) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 1125982378402168844) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 9076689890457726533674) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 954870335600754742)))) (node (node (node (node (lf 4899086345) (lf 7895891089861657165840) (lf 4899086345) (lf 4899086345)) (node (lf 168228903354419) (lf 1157533965012746248) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410819158163) (lf 945849385739436044) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812360888) (lf 909835981346619442) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 6715326497336932417564) (lf 14161207443) (lf 14161207443)) (node (lf 138001528610971) (lf 141297310908438) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 91269531746326) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 120957017759898) (lf 837756400565698590) (lf 120957017759898) (lf 120957017759898)) (node (lf 1515681) (lf 945866977925742625) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 137452510462026) (lf 14966972575) (lf 14966972575)) (lf 3211591)) (node (node (lf 8560118009301034123400) (lf 9150485882748046737466) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813212455051) (lf 9224137723566407106568) (lf 113813212455051) (lf 113813212455051)) (node (lf 1966254) (lf 7748398214159633039398) (lf 1966254) (lf 1966254)) (lf 3424633))) (node (node (node (lf 13624270987) (lf 7895918111459421437968) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 141298653020172) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 1107994367903711244) (lf 134705007206611) (lf 134705007206611)) (node (lf 13946297033705294348346) (lf 9076707920249398837318) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 118208171548823) (lf 8043555121041219354652) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 765703206922960934) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 115459056353306) (lf 138003542139083) (lf 138003542139083)) (lf 3473693)) (node (node (lf 122606218043535) (lf 900812292907139112) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 1157560360539963508) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 747680004871340054) (lf 1827025) (lf 1827025)) (lf 3490125)) (node (node (lf 102266259726474) (lf 9298276008120105762874) (lf 102266259726474) (lf 102266259726474)) (node (lf 14027432133) (lf 9224281838754483224584) (lf 14027432133) (lf 14027432133)) (node (lf 16577880275) (lf 9224254833649393369126) (lf 16577880275) (lf 16577880275)) (lf 3383707))) (node (node (node (lf 1216014782356914191) (lf 6346382606463792283672) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3825655833) (lf 1157552657113350158) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 115458251046926) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513900345000124)) (node (node (lf 972878685320454294) (lf 9297996768450533867548) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341879) (lf 1157552658992398378) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 107763548586026) (lf 6241869909) (lf 6241869909)) (lf 3195179)) (node (node (lf 12081004712) (lf 1080959576537169966) (lf 12081004712) (lf 12081004712)) (node (lf 48933166964805) (lf 8559928836122088685576) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 909809593067388950) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 97318524510375) (lf 1135020364251758670) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439694991) (lf 11408850956) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641074869) (lf 1044928579018047530) (lf 136905641074869) (lf 136905641074869)) (lf 981891931620196380))) (node (node (node (lf 927837191354310794) (lf 7600770210677578252312) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622825) (lf 13556596769) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 945833992576712718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3285391)) (node (node (lf 120407060603019) (lf 8043555122140730982430) (lf 120407060603019) (lf 120407060603019)) (node (lf 499745) (lf 1044942876494856260) (lf 499745) (lf 499745)) (node (lf 16980353229) (lf 108864805060676) (lf 16980353229) (lf 16980353229)) (lf 3391797)) (node (node (lf 1384489) (lf 7822320307239519846454) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 9224047651573859532808) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355079848104) (lf 882790193923768346) (lf 136355079848104) (lf 136355079848104)) (lf 3342697)) (node (node (lf 3288702993) (lf 1135039055949430896) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 882790193923571724) (lf 14027448521) (lf 14027448521)) (node (lf 135805995245751) (lf 9002920928561263624234) (lf 135805995245751) (lf 135805995245751)) (lf 963880284506996808)))) (node (node (node (node (lf 40134926082057) (lf 6862891436130552741904) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864371) (lf 1157540562082611208) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 1125993373518610444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 1126015363751493682) (lf 2056315) (lf 2056315))) (node (node (lf 30238650343447) (lf 7600770212876601507868) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 1157540563022135318) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 108861718052886) (lf 14564270233) (lf 14564270233)) (lf 3375385)) (node (node (lf 1302559) (lf 8043744273325080887326) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 1157560357721391178) (lf 2105505) (lf 2105505)) (node (lf 778273) (lf 137453047332946) (lf 778273) (lf 778273)) (lf 3342663)) (node (node (lf 1342104577880981547) (lf 8043708259921224646714) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 927853687049044106) (lf 945830694041829384) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 9224137740059081523238) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 909820593553129611) (lf 7896026197850478526480) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107859607) (lf 141300532297740) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 1098989367538040844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135045111048782010) (lf 9076897073632771997770) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 118209782210711) (lf 6862999529118679597084) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 945847192018108454) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 137449289236506) (lf 122610245066907) (lf 122610245066907)) (lf 3490079)) (node (node (lf 8191210140627843104910) (lf 9298140890235679752232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 116561924366530) (lf 693629111150673928) (lf 116561924366530) (lf 116561924366530)) (node (lf 1810641) (lf 7748380190965030502422) (lf 1810641) (lf 1810641)) (lf 3162451)) (node (node (lf 1351112876781576204) (lf 8855392028460266979400) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 44535523106831) (lf 9529573388) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867093) (lf 9224263840848648126502) (lf 68727597867093) (lf 68727597867093)) (lf 878285499884830736))) (node (node (node (lf 96216999387275) (lf 7526974227183351070744) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639541) (lf 17248206870) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 137448483930126) (lf 135804250415255) (lf 135804250415255)) (lf 14093889002893577273406)) (node (node (lf 32437673631771) (lf 8043708243428550230044) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 141300532297778) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 127554758180906) (lf 6241820749) (lf 6241820749)) (lf 3326251)) (node (node (lf 1368103) (lf 900818889976905780) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 9076680872263355498518) (lf 66527500509225) (lf 66527500509225)) (lf 3490145)) (node (node (lf 11879702695) (lf 1135023662786642004) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 13556596748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117027414004367540) (lf 7453367404769078444074) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 918841536971112478))) (node (node (node (lf 26939175854089) (lf 711652312464211992) (lf 26939175854089) (lf 26939175854089)) (node (lf 67624059232283) (lf 17248698450) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 7453367389375915655182) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 120407194820747) (lf 6863008537417445982238) (lf 120407194820747) (lf 120407194820747)) (node (lf 401441) (lf 1157560357318737988) (lf 401441) (lf 401441)) (node (lf 6376087631) (lf 134153572876356) (lf 6376087631) (lf 6376087631)) (lf 3440955)) (node (node (lf 11879653543) (lf 7896161326730020814902) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 7748326140072920563720) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 1107970178647736346) (lf 7181262891) (lf 7181262891)) (lf 3457393)) (node (node (lf 7583703057) (lf 134151224172660) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 91262820859916) (lf 16174948557) (lf 16174948557)) (node (lf 135805928128694) (lf 9002956957358282653738) (lf 135805928128694) (lf 135805928128694)) (lf 963886881576763476))))) (node (node (node (node (node (lf 1597587) (lf 138551552360572) (lf 1597587) (lf 1597587)) (node (lf 11879686313) (lf 17248092168) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1098969576328445964) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 9224480015829785559082) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907429036952849055752) (lf 837753102030815256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924883483) (lf 16510099574) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 9224254820455253835790) (lf 8120901705) (lf 8120901705)) (lf 3244303)) (node (node (lf 8043618172539877081226) (lf 7600896314765679738910) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564833) (lf 945864784204152902) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 134153707094086) (lf 6375989279) (lf 6375989279)) (lf 3440961)) (node (node (lf 101716168335497) (lf 9298140897932261146678) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 8560036922513145774088) (lf 50033081294923) (lf 50033081294923)) (node (lf 16913400012) (lf 9224416956638909235226) (lf 16913400012) (lf 16913400012)) (lf 3309941))) (node (node (node (lf 92369178460297) (lf 6641539514444890226704) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443187381) (lf 88520215609356) (lf 16443187381) (lf 16443187381)) (node (lf 51132995625029) (lf 135247849472012) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727732002875) (lf 9076707919149887209540) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1252047977422454807) (lf 9150296715071022415900) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124077) (lf 141297579343898) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 137449020801046) (lf 67626072694859) (lf 67626072694859)) (lf 3522841)) (node (node (lf 52231030431771) (lf 1080950780444147742) (lf 52231030431771) (lf 52231030431771)) (node (lf 1728707) (lf 1157559258746617938) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 137455463252086) (lf 1056857) (lf 1056857)) (lf 3195211)) (node (node (lf 102816082665643) (lf 963872583295090746) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493458444) (lf 8560181037701221892104) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974505) (lf 1107976775717503014) (lf 1974505) (lf 1974505)) (lf 3391869))) (node (node (node (lf 42334217707533) (lf 900799098767605776) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 134151224066060) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 84671925010446) (lf 48934106587207) (lf 48934106587207)) (lf 14020102025499227619388)) (node (node (lf 963870386419851410) (lf 819740902544556060) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 141298653085738) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 111061815083046) (lf 138003407790235) (lf 138003407790235)) (lf 3309863)) (node (node (lf 270361) (lf 8043618180232095678508) (lf 270361) (lf 270361)) (node (lf 179226167328839) (lf 1107960283042775048) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 765694403380854806) (lf 1777825) (lf 1777825)) (lf 3342675)) (node (node (lf 12684992683) (lf 9150666034429723279432) (lf 12684992683) (lf 12684992683)) (node (lf 14027448523) (lf 909805195020582924) (lf 14027448523) (lf 14027448523)) (node (lf 1675405039931916340) (lf 8560235097389424853030) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 878297595049787416))) (node (node (node (lf 113810124955787) (lf 702645113209454616) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639145) (lf 17248370730) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 9002704740385986658318) (lf 135804116164759) (lf 135804116164759)) (lf 1056889)) (node (node (lf 1270064576834289691) (lf 981870489130188828) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819226783) (lf 141303753916466) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 13288128562) (lf 8389369885) (lf 8389369885)) (lf 3522863)) (node (node (lf 161631833538599) (lf 1116991672091082804) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125765) (lf 111059801817096) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803273) (lf 747682203894595610) (lf 136905372803273) (lf 136905372803273)) (lf 3228003)) (node (node (lf 11745452175) (lf 1135024762298269782) (lf 11745452175) (lf 11745452175)) (node (lf 5436448841) (lf 16778215436) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 9224254835848416624682) (lf 69827109511223) (lf 69827109511223)) (lf 107212987940894)))) (node (node (node (node (lf 565261) (lf 6420151563962208682000) (lf 565261) (lf 565261)) (node (lf 16174686377) (lf 882794046778015752) (lf 16174686377) (lf 16174686377)) (node (lf 185823505596499) (lf 882798990016725004) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955257345633878072) (lf 1098986069003108402) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850312) (lf 1134990677437808664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001394393243) (lf 17249026170) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 8560235084195285319694) (lf 14564384969) (lf 14564384969)) (lf 3440913)) (node (node (lf 85837127663781805736280076) (lf 8855274911780210950174) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 1157552660871446598) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 127556905664586) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 15637815465) (lf 7600959380553625829434) (lf 15637815465) (lf 15637815465)) (node (lf 1486246157188956235) (lf 7231889363602151653384) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 138554572898476) (lf 7231889380094826070054) (lf 138554572898476) (lf 138554572898476)) (lf 3309943))) (node (node (node (lf 900812294652559497) (lf 7526983229984559317008) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772796967) (lf 141297310679052) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230532) (lf 1098986069003108364) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827243499579) (lf 9224480030123436720196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100615582834835) (lf 8043537106642709839900) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 1157540563290570778) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 107762474844186) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326235)) (node (node (lf 87421577519247) (lf 837761898123837480) (lf 87421577519247) (lf 87421577519247)) (node (lf 5704851525) (lf 1157559260223012968) (lf 5704851525) (lf 5704851525)) (node (lf 106390194915959185433296928) (lf 9002704744784033169430) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342667)) (node (node (lf 102266259734699) (lf 981886981804605498) (lf 102266259734699) (lf 102266259734699)) (node (lf 121509793849541) (lf 7748542312855034740744) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 8560172046994641551398) (lf 16846332147) (lf 16846332147)) (lf 3506557))) (node (node (node (lf 25840603766799) (lf 1134986279391297552) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107986675685179542) (lf 141304022384652) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426781003799) (lf 107761669537806) (lf 65426781003799) (lf 65426781003799)) (lf 16980599029)) (node (node (lf 10330573028833030774792) (lf 8043618171436002656284) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 1157536166317735978) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 135251071254566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457321)) (node (node (lf 1319065) (lf 8043618181331607306286) (lf 1319065) (lf 1319065)) (node (lf 117661167575234) (lf 7231763262812585050120) (lf 117661167575234) (lf 117661167575234)) (node (lf 2900074) (lf 9076563778673043652630) (lf 2900074) (lf 2900074)) (lf 3359067)) (node (node (lf 25841409253391) (lf 1135017065716875336) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 10066509836) (lf 13893198023) (lf 13893198023)) (node (lf 134706483601589) (lf 882798990016790570) (lf 134706483601589) (lf 134706483601589)) (lf 954870333587488792))) (node (node (node (lf 927828394321764490) (lf 6862900447727854010392) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622745) (lf 13154656324) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 7748398200965493506062) (lf 135804116066455) (lf 135804116066455)) (lf 2105585)) (node (node (lf 102814874558611) (lf 6862945487022662680606) (lf 102814874558611) (lf 102814874558611)) (node (lf 516129) (lf 945863679390810145) (lf 516129) (lf 516129)) (node (lf 14832804045) (lf 16375513138) (lf 14832804045) (lf 14832804045)) (lf 3277107)) (node (node (lf 11678318759) (lf 9297996782744185028662) (lf 11678318759) (lf 11678318759)) (node (lf 114912455614601) (lf 135249057988616) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355549880520) (lf 9224119719063502241818) (lf 136355549880520) (lf 136355549880520)) (lf 3178857)) (node (node (lf 7010555477762724118670) (lf 1117012562812010586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436416017) (lf 747682203089190924) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538391) (lf 9224263843047671382058) (lf 136905775538391) (lf 136905775538391)) (lf 963877534855512118)))) (node (node (node (node (lf 4899151881) (lf 9150269686876188377104) (lf 4899151881) (lf 4899151881)) (node (lf 168229171789875) (lf 909815644542287880) (lf 168229171789875) (lf 168229171789875)) (node (lf 133604958691475) (lf 1044928579017981964) (lf 133604958691475) (lf 133604958691475)) (node (lf 9445854497302812229816) (lf 945866977925742642) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161240211) (lf 6862900449926877265948) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 882787998994300950) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885013) (lf 93468555034646) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 990895282853224602) (lf 8043681222930297585694) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 1157540566511796298) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 127557442535506) (lf 778333) (lf 778333)) (lf 3227975)) (node (node (lf 1400875) (lf 9298059835337991585850) (lf 1400875) (lf 1400875)) (node (lf 120410282221707) (lf 882780298319118344) (lf 120410282221707) (lf 120410282221707)) (node (lf 16107815086) (lf 8560054953404329705510) (lf 16107815086) (lf 16107815086)) (lf 3449251))) (node (node (node (lf 11476885643) (lf 8043492064049366286352) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258007) (lf 10804936716) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 1126008766681628684) (lf 134704470319301) (lf 134704470319301)) (node (lf 138005018534075) (lf 9224281872839343685702) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 118209782161559) (lf 9297933718055750565916) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 1157518573862993958) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 127553684439066) (lf 121510733373595) (lf 121510733373595)) (lf 3490077)) (node (node (lf 7010483411371519295630) (lf 9150539916047970631720) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 954875284611965122) (lf 1157562559563251828) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105567) (lf 7231871356900223533078) (lf 2105567) (lf 2105567)) (lf 3359055)) (node (node (lf 1417261) (lf 1116994970625966138) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 9224416946743304585224) (lf 14832738501) (lf 14832738501)) (node (lf 16846315731) (lf 7453376409769309945894) (lf 16846315731) (lf 16846315731)) (lf 3441023))) (node (node (node (lf 1216014783430656015) (lf 6420169582758764707864) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639543) (lf 1157559254183215118) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 127552879132686) (lf 119311441748119) (lf 119311441748119)) (lf 14093889002893577470046)) (node (node (lf 7969822190145161576584) (lf 837755301054070812) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 1157559256062263338) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 108863060230186) (lf 6241869901) (lf 6241869901)) (lf 3244331)) (node (node (lf 1409192) (lf 1135002772065714222) (lf 1409192) (lf 1409192)) (node (lf 57729259987013) (lf 9002650693891923230728) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 1125982378402398230) (lf 66528037642313) (lf 66528037642313)) (lf 3408225)) (node (node (lf 97318524510351) (lf 9150666041026793046100) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197967) (lf 409612) (lf 13893197967) (lf 13893197967)) (node (lf 139104664330421) (lf 1098971775351799850) (lf 139104664330421) (lf 139104664330421)) (lf 878296495940796446))) (node (node (node (lf 1187857) (lf 8043492068447412797464) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 13557309514) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 1044913185855258638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3318163)) (node (node (lf 102815008776339) (lf 6862972508620426952734) (lf 102815008776339) (lf 102815008776339)) (node (lf 466993) (lf 1157552660737228868) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 111063828348996) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 57727112241161) (lf 7896107283534492270646) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 6125012661583527231496) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621220008) (lf 909811792090644506) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3285391)) (node (node (lf 7583703085) (lf 1135043453995942008) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 945840589646282764) (lf 16174948559) (lf 16174948559)) (node (lf 136356019716310) (lf 9076707904856236048426) (lf 136356019716310) (lf 136356019716310)) (lf 109964250038344)))) (node (node (node (node (lf 92919001391241) (lf 8043483056850111528976) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524299827) (lf 1044923633363648520) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206032956583854226) (lf 107756703334412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827377979499) (lf 1126035154961088562) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 47830836387863) (lf 7822131141761518780444) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150619963546) (lf 1157560354231730198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711884953) (lf 111060741341206) (lf 16711884953) (lf 16711884953)) (lf 3408153)) (node (node (lf 17044242358287) (lf 8855419026968287068190) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 1157562556744679498) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 134155988795496) (lf 761945) (lf 761945)) (lf 3408201)) (node (node (lf 10994736881380318609451) (lf 927843786276061242) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 981896882577490058) (lf 1044909887320375304) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657395039200673872) (lf 882796790993535014) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3219847))) (node (node (node (lf 1946296333) (lf 819734305474789392) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669479) (lf 141300800765964) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 1107996566926999564) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 138555311210682) (lf 9224471026222716846154) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 819742003801809042) (lf 8043591149838238384156) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058205) (lf 1157559255793827878) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 93469628776486) (lf 138003676356811) (lf 138003676356811)) (lf 3522847)) (node (node (lf 8191210140627843072142) (lf 981877086199955496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 747672307484426248) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 8560036930209727168534) (lf 2105565) (lf 2105565)) (lf 3195219)) (node (node (lf 11879686315) (lf 9150539933640156676168) (lf 11879686315) (lf 11879686315)) (node (lf 43435743043599) (lf 747675606019325964) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 7748542329347709157414) (lf 68727597867061) (lf 68727597867061)) (lf 878288798419763216))) (node (node (node (lf 113809185431691) (lf 7600761203478323494936) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825541145) (lf 10805788698) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 7231799294908138962958) (lf 122609976631495) (lf 122609976631495)) (lf 14093889002893308837950)) (node (node (lf 50029859676187) (lf 8043735265026314502172) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 141300800766002) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 134151828045866) (lf 8389369941) (lf 8389369941)) (lf 3391789)) (node (node (lf 30239724216359) (lf 9150566944242804670516) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 93467615510536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361844068098120) (lf 9224254824853300346902) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3514795)) (node (node (lf 105015105904807) (lf 9298140915524447191126) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465229) (lf 14093533196) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 7748515309948968140842) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954870333990141982))) (node (node (node (lf 26939175837705) (lf 756688308737998872) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115739) (lf 15570108449) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901719) (lf 7748515294555805351950) (lf 8120901719) (lf 8120901719)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 7896026205547059920926) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 1157562556342026308) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 135253084520516) (lf 8523604059) (lf 8523604059)) (lf 3506491)) (node (node (lf 12416524455) (lf 954863185017077814) (lf 12416524455) (lf 12416524455)) (node (lf 7969930299079227113608) (lf 747672308289945608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980517069) (lf 1125984577425653786) (lf 16980517069) (lf 16980517069)) (lf 3482023)) (node (node (lf 11879702701) (lf 137449759055994) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 891803990382395404) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 9224317886243199926314) (lf 2039929) (lf 2039929)) (lf 116561319805012))))) (node (node (node (node (node (lf 13020315786) (lf 5756068777307456864272) (lf 13020315786) (lf 13020315786)) (node (lf 11879686289) (lf 1157509775756574728) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 1107976775717404684) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 909834881834975282) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 97316511015049) (lf 954846692342661144) (lf 97316511015049) (lf 97316511015049)) (node (lf 94905178124558541550600218) (lf 17248993398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 7453376396575170412558) (lf 5973286937) (lf 5973286937)) (lf 3293455)) (node (node (lf 33537051025421) (lf 7822257243650597011486) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 1157540566243360838) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 135253218738246) (lf 8523603999) (lf 8523603999)) (lf 3473729)) (node (node (lf 128105521160359) (lf 1080963974583681078) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829979639883) (lf 9002758780282980319240) (lf 58829979639883) (lf 58829979639883)) (node (lf 16913399980) (lf 9224470999834437779482) (lf 16913399980) (lf 16913399980)) (lf 3211639))) (node (node (node (lf 109961364504713) (lf 6715326490739862650896) (lf 109961364504713) (lf 109961364504713)) (node (lf 16443220149) (lf 1318924) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045651) (lf 137447141163020) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727731871803) (lf 9224281871739832057924) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047979033067543) (lf 9297870667660967264284) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 882794047985975322) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 91269800181786) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 86441664234464075638292494) (lf 819747499614322728) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 1157560358258262098) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 693636809342795798) (lf 729121) (lf 729121)) (lf 3244363)) (node (node (lf 96218878664843) (lf 8855419042361449857082) (lf 96218878664843) (lf 96218878664843)) (node (lf 12249052440094493409292) (lf 9002902895471056437256) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974481) (lf 1125991174495420454) (lf 1974481) (lf 1974481)) (lf 3416479))) (node (node (node (lf 3020136461) (lf 981863892060422160) (lf 3020136461) (lf 3020136461)) (node (lf 855785096552431766) (lf 141303619682316) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427317907539) (lf 91268994875406) (lf 65427317907539) (lf 65427317907539)) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 7379535384781250838556) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 882798996258062378) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 115459861659686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326247)) (node (node (lf 270353) (lf 1080958477025542188) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 1125974681820692488) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 7453250300183650320406) (lf 2105553) (lf 2105553)) (lf 3391829)) (node (node (lf 1450157) (lf 1080973870188331080) (lf 1450157) (lf 1450157)) (node (lf 114912858300559) (lf 1044913185854963724) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 9076743931454231822374) (lf 139104933028083) (lf 139104933028083)) (lf 878304192119652376))) (node (node (node (lf 113811198697611) (lf 6346391613663047041048) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639129) (lf 1318962) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 9076491716680959082510) (lf 135804653068487) (lf 135804653068487)) (lf 1056881)) (node (node (lf 87421711769747) (lf 1080949680932519964) (lf 87421711769747) (lf 87421711769747)) (node (lf 860289795624386718) (lf 141304022384690) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853205) (lf 13556596786) (lf 14832853205) (lf 14832853205)) (lf 3162419)) (node (node (lf 100617059377319) (lf 1135006070600597556) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 115457848393736) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 7231871359099246788634) (lf 136905372803241) (lf 136905372803241)) (lf 3260771)) (node (node (lf 105015105872015) (lf 9298239996915272777818) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 765694402843820044) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 7453376411968333201450) (lf 66528440148023) (lf 66528440148023)) (lf 954870334661230632)))) (node (node (node (node (lf 1122313) (lf 6641512492847125954576) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 1157532865501102088) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 891806189405683724) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554793) (lf 1107993268392067122) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 936845490254913672) (lf 6198817663272125448220) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 105015911211163) (lf 1157509776696098838) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 9076743918260092289038) (lf 16711885015) (lf 16711885015)) (lf 3457297)) (node (node (lf 10478164998020239958028) (lf 9150422816960100646942) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105533) (lf 1157560357452955718) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 134153975529546) (lf 14967038159) (lf 14967038159)) (lf 3178821)) (node (node (lf 12416524425) (lf 7822320309438543102010) (lf 12416524425) (lf 12416524425)) (node (lf 1486246157188972619) (lf 7453250292487068925960) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16174932143) (lf 7305676356389798494246) (lf 16174932143) (lf 16174932143)) (lf 3342711))) (node (node (node (lf 10403045515) (lf 7600770206279531741200) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796951) (lf 141297579147276) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 909835981346619404) (lf 119311307530437) (lf 119311307530437)) (node (lf 67627146502203) (lf 8560199086184591867974) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 118207768879251) (lf 756690507761254428) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 1157552657918656538) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 108861986488346) (lf 121510733439179) (lf 121510733439179)) (lf 3391773)) (node (node (lf 105014032031895) (lf 7822320299542938452008) (lf 105014032031895) (lf 105014032031895)) (node (lf 5704884293) (lf 1157560359734657128) (lf 5704884293) (lf 5704884293)) (node (lf 1827037) (lf 9076491721079005593622) (lf 1827037) (lf 1827037)) (lf 3391821)) (node (node (lf 95669055742090) (lf 9298239979323086733370) (lf 95669055742090) (lf 95669055742090)) (node (lf 13758980293) (lf 9002920909869565952008) (lf 13758980293) (lf 13758980293)) (node (lf 16443662547) (lf 9002893904764476096550) (lf 16443662547) (lf 16443662547)) (lf 3539325))) (node (node (node (lf 43432789811215) (lf 5829873772398985314328) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974220062870) (lf 17248141326) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65427317907479) (lf 108861181181966) (lf 65427317907479) (lf 65427317907479)) (lf 16980599005)) (node (node (lf 828750302635278472) (lf 8855274910680699322396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228309039) (lf 945849391041364010) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 137450094542886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506473)) (node (node (lf 1319057) (lf 837765196658720814) (lf 1319057) (lf 1319057)) (node (lf 117661570228418) (lf 7453124191697502322696) (lf 117661570228418) (lf 117661570228418)) (node (lf 1990851) (lf 9224137731262988501014) (lf 1990851) (lf 1990851)) (lf 3490139)) (node (node (lf 11142112670088899674126) (lf 1135019264740130892) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 113813078204559) (lf 10334978060) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 909820588183666730) (lf 139104933028053) (lf 139104933028053)) (lf 107212585287704))) (node (node (node (lf 927837190414786698) (lf 7379409281792660979736) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622837) (lf 13288874054) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 9224137726864941989902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847)) (node (node (lf 120407060603027) (lf 8043537107742221467678) (lf 120407060603027) (lf 120407060603027)) (node (lf 499769) (lf 945863684692525124) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 16509747250) (lf 16980353237) (lf 16980353237)) (lf 3309875)) (node (node (lf 12215189671) (lf 837769594705231926) (lf 12215189671) (lf 12215189671)) (node (lf 119310502125705) (lf 137448081276936) (lf 119310502125705) (lf 119310502125705)) (node (lf 136355549880488) (lf 7231889373497756303386) (lf 136355549880488) (lf 136355549880488)) (lf 3211625)) (node (node (lf 3288719401) (lf 1135026961321525338) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 765696601867108364) (lf 7583965201) (lf 7583965201)) (node (lf 136905775538359) (lf 7748542331546732412970) (lf 136905775538359) (lf 136905775538359)) (lf 107214598553654)))) (node (node (node (node (lf 22541666230281) (lf 9297843639466133225488) (lf 22541666230281) (lf 22541666230281)) (node (lf 168229171806259) (lf 1157536164036034568) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206034056162730178) (lf 1098971775351734284) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445854497302006923448) (lf 1107996566926999602) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 115459056910483) (lf 7379409283991684235292) (lf 115459056910483) (lf 115459056910483)) (node (lf 855787295844155546) (lf 1157533965952270358) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368537) (lf 10066739222) (lf 14564368537) (lf 14564368537)) (lf 3277079)) (node (node (lf 990895282853224602) (lf 8043699237328807100446) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1450145) (lf 1157552661139882058) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 134154512400466) (lf 778329) (lf 778329)) (lf 3260743)) (node (node (lf 32438747504683) (lf 900822188511789114) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982156300482) (lf 891787497708077064) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16107815086) (lf 9002776811174164250662) (lf 16107815086) (lf 16107815086)) (lf 3473785))) (node (node (node (lf 13624369291) (lf 9297870661063897497616) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 107762944606220) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 945866977925742604) (lf 134704738771141) (lf 134704738771141)) (node (lf 138555311407322) (lf 9224317903835385970762) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 100615985488019) (lf 8043564128240474112028) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 141298384650278) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 134150754304026) (lf 122610245066955) (lf 122610245066955)) (lf 3359007)) (node (node (lf 8191075032088930599054) (lf 8855401018067335692328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112163609419970) (lf 1157562559697469558) (lf 112163609419970) (lf 112163609419970)) (node (lf 1826977) (lf 7305658333195195957270) (lf 1826977) (lf 1826977)) (lf 3440975)) (node (node (lf 1351112876781576234) (lf 1135009369135480890) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 990906280989769924) (lf 9224470989938833129480) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1126035163149394130) (lf 7748524314949199642662) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3473791))) (node (node (node (lf 1216014783430770703) (lf 6862891440528599253016) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639465) (lf 1157562552718147598) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 134149948997646) (lf 135804250415303) (lf 135804250415303)) (lf 14093889002893577470014)) (node (node (lf 972878685320454280) (lf 8043681221830785957916) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341871) (lf 1157560355573907498) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 111062083518506) (lf 8389369947) (lf 8389369947)) (lf 3260715)) (node (node (lf 1474728) (lf 819754096684089396) (lf 1474728) (lf 1474728)) (node (lf 40136939708425) (lf 82472499068936) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 7453367393773962166294) (lf 66528037642281) (lf 66528037642281)) (lf 3440993)) (node (node (lf 11879702699) (lf 1080980467258097748) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 13153894412) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461982863572) (lf 1107978974740758570) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 878304192522305566))) (node (node (node (lf 9346855575561) (lf 9150296712871999160344) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 14093533217) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 1107963581577969678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 120407194820755) (lf 6862999530218191224862) (lf 120407194820755) (lf 120407194820755)) (node (lf 466977) (lf 1157559257807093828) (lf 466977) (lf 466977)) (node (lf 16980353181) (lf 115461874925636) (lf 16980353181) (lf 16980353181)) (lf 3424567)) (node (node (lf 89464347826477860678582280) (lf 900819989488533558) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 693629112761401352) (lf 119310502109321) (lf 119310502109321)) (node (lf 8255266891) (lf 945840589646479386) (lf 8255266891) (lf 8255266891)) (lf 3408241)) (node (node (lf 3288670225) (lf 10805583884) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1125984577425457164) (lf 14027448465) (lf 14027448465)) (node (lf 136356019716278) (lf 9224281857446180896810) (lf 136356019716278) (lf 136356019716278)) (lf 963882483530252364)))) (node (node (node (node (lf 110511187435657) (lf 702640715162943504) (lf 110511187435657) (lf 110511187435657)) (node (lf 1387141674337476658) (lf 1157552656710696968) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 8929206034056095482002) (lf 111055640870924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827377979483) (lf 7453376426261984362564) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447000599) (lf 7895918118056491204636) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126003273486385306) (lf 1125982378402258966) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1794139) (lf 115458787917846) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 34636696870935) (lf 9150566932148176764958) (lf 34636696870935) (lf 34636696870935)) (node (lf 1614019) (lf 1044950573076250706) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 135255500439656) (lf 761937) (lf 761937)) (lf 3424585)) (node (node (lf 1342130966160048171) (lf 8043735281518988918842) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 981897982089117834) (lf 1107960283043086344) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200477232) (lf 891803990382493734) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3244411))) (node (node (node (lf 3020038157) (lf 7379535378184181071888) (lf 3020038157) (lf 3020038157)) (node (lf 105015642742935) (lf 115459526115340) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716114) (lf 1126010965704917004) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138004951417018) (lf 9224480033421971603530) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 963857191877664914) (lf 6863008536317934354460) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091061) (lf 1157560355305472038) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 11140481062) (lf 138003676356763) (lf 138003676356763)) (lf 3162407)) (node (node (lf 1318945) (lf 1080956278002286632) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 882780298318807048) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 9002758787979561713686) (lf 1810593) (lf 1810593)) (lf 3227987)) (node (node (lf 11879686315) (lf 954873080621727816) (lf 11879686315) (lf 11879686315)) (node (lf 100948774286038799349235726) (lf 765690004797243404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 9002920926362240368678) (lf 66528305913909) (lf 66528305913909)) (lf 878287699444989976))) (node (node (node (lf 96217938927759) (lf 7895909108658213191704) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 17248239642) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 7748308128972945932302) (lf 122609976631447) (lf 122609976631447)) (lf 2105473)) (node (node (lf 50031738724379) (lf 8855419025868775440412) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 141301337702450) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 135251339690026) (lf 6241820701) (lf 6241820701)) (lf 3457325)) (node (node (lf 1324087980348211239) (lf 9298140896832749518900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877768) (lf 9127215112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098088) (lf 7453376400973216923670) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3539297)) (node (node (lf 96218744414351) (lf 981902374967394390) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465225) (lf 15570108428) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 8560172049193664806954) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 963877533244899358))) (node (node (node (lf 44531361882121) (lf 819738703521300504) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439015923739) (lf 17248878696) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 8560172033800502018062) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 8043600158137004769310) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564861) (lf 909835981346619425) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 137452107808836) (lf 6376087583) (lf 6376087583)) (lf 3350935)) (node (node (lf 11342766217) (lf 8043744286519220420662) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443769480) (lf 7231871349203642138632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980517037) (lf 7748515301152875118618) (lf 16980517037) (lf 16980517037)) (lf 3506545)) (node (node (lf 11879702697) (lf 88519812939784) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 909818389160312844) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 9224416965435002257450) (lf 66528440393833) (lf 66528440393833)) (lf 1135024766928781398))))))
set_option maxRecDepth 524288 in
private def p24831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1c4a585510b6a05444ab85bd1d162b8c797494b8b5e3cda363c66b131219b44c386690aae249c79986c70b5e3cdc2c346c79e6619b44c3866b1312155c49385530cd2262c3f78319062a161c0a889570b7a1b1c0c98e8b0aa205c475085b512dd1b1e33589890cd2262c33689870aae249c2c3815112ae16f47998e8b02fe2af44a586c712df2b8c4b74f338cda19a47998f350b0d3ce63ca87a89e6b19b44c3866b1312155c49381511e691a9634086a49e6b19ac4c486691316255c2de8a829e6719b433485871e6a3cca79bc66b0cd205442ec4f338a8614f421e866b131219b44c38557124e19a47994f358cda19a42c28587130e19ac4c4855512ee155c49383331e6705442ef4f31950e17fc53f4f2f853225ba59ac0df0c4e2ac2571cb3515aa0a04571494b8fde2af4797894b14ab0254003494b957a0c641838035005e2b5452a81ed039a252a797c30f060e19bc14d4ea18cda19a418783070b6a3a8414c46c78b6a1b1a796c02f02093c9e33686690b091b1e3348637098619ba33ac6c70cea0d0a3b2c2311cf11b56231834e8ce3067c36a86710eca3c9a795c0951e5300bc0034f278af61532792c1b51c9103e616f80f9027522d62b3861885630ac415482a511690ac645882b111a53c8e332847d09f214b21a7c321069d3c4e1fc8f12822b0c1c29a813a81e3052c08a80ed81e203b4003475b8a5a1d6c2164f218a5a196477487529e3f052c08b4f1d829613c408c4f1b82960ae416d831c9e330b847404f179e0a132278ac5ad0aa13c4e199837c8e271c4c1a14103892610fa080c10300020402788c31f07e6142c7858eff0a960e44249833a9e1f16c41254f0d866613b41db4f0b89ce13a419d4f098e060bf2724c54d1c92067a783c009179d3bfe1f98eff0a953c1620c841b0b6a1332781c31f06713bae77582fc9e0316ac2fb4eff86ca0f6a77ec321000d3bee15e81189df3153c0034ef78b6217d277ac6810ebd3a060b382468d2b3a0434a4ef38cf61e4a36ec7a70db9087e164821e9de3052c27a81168eb71d543a3c7a70e8d19fe33f875b0a593bbe29687530d061ec432e473385621cca776c53107b51cce27081bb074e1b843ae87329dd71c04774c7b30f613b9e1c884c89dc31e7434a421f8546094410882fd1dc2087a772c7a70de53b8e18f80069dc31bcc3d387028f13039439f86a78f121a9a76fc2831b993b7620280969db715ac30c4ed9829a03542a1831c9daf043c11186b10deb1e5437a4ed58b621542067c14d019d04d60a48134958707a42cc4ab5958a2b0c18e4ab395662ad418e4ed385b60a5a768c7750dad3b3e2bd819e81ab053406a4ecd863e1542765c7270e7d3b260048bd49d8f1a1438a4ea988963aa41a146858f121a12762c323073d0d2619083488cbb198432e4ec38f4e1aba34bc2fd0ef61df438346738d2e19cc36181628f3f1e243cf4ec180060d3a731c1cd1cc6067a75fc57b033e399e733838c9d7b1b040b047638ec6153275dc6c31d731dd434b4e7d8a7a14d418d830701ee132c04981388c5f151c18d83190115188e33486230c4a18ac31789ee8c5316cc73e46238cd218a44d68623136d18a6314861d13551c663a887189d6f07340d149e18772394236dc66d0cd6278233bc6770db53aae1c78e6703452b7e33b86c695b71b1c1a286758cee1c6a337c15b0cda19ac334853d0a6a19d42d886370c7239f42c885f50bee127c13b84c90772110c11583cd15b6085c74286e9160e19bc389834495b72b7c7558ada9d47118c06246758cda19d42c84e799cf2059233ac3070cda19a418786751d453a9610a821902b12cce336866b0ada15bc1a881730682058438c87510d8919d61dc8ea50cda19ac24f8eb7064613041e6839114e219d45938b330cde1c4c1a083511d7215b45974eb986a20d5419b8afa966719ac334873d0816108419d8afb08522ccc2d685d68ceb19b411985930396059436286750e320d142248a7a9d6f14f429a8eb309913ad6192855093c315642ad89e09d4b3a9456f8eb3864a3abe2da85509d4b2b947588ea5080a14f429a849f1d5e1322758c66d0b213abe1dc83cd15b63ab62248eab868a3aa62068ea78e261e7439e4ea58cda19a418783071d4718f414b85931d4306942c347278f121c9a74fc43f12f93a762148e8c9d3719b43348e869d330c5418782289d1719b43348e8a9d2f05cc0aa4e9588861032749c5bd0b763a4610a8e8f9d06102a3a1c7510e851d9e3b3854c9d1b153420587678ece1d063ba87409d17070c2c34af786ce15b2523caf7001a291a744c27f1cd91b062a686c10f3a1d8a743c3af0b093a1620682171d071d0c3a886ee9d031e743744e7f846639b62a68e6d042d39f63358315060e17d42fb8465048d39ee20980069cf31b0433786e9042d39de10986e90cde1b040b14e7584622a72739c233042d39c63b3854c9cdf39b42a64e479c8e1c9a736c7671cd71dd43764e6987423992728ce51071d399e36c872b8ea21caa732ce510719398e369866f0d820582728ce510e4d39861a28e5f9cae1c92387c79b0e1d397633584610be9396e0b9815e9cb31d8c72bc79d0e2539562a68e490345394e3c486d49ca319c4727c7650a993936231841e9c971534724c6d51c8f1e243b24e458da6390e3ce86c09c830fac0fc85590b41) (q (ReplayFast.packedGroup 6 0x19b42a1831b062a034c51582cf11110d762e68550853b01e404c866d0cd214d418d8315060e04e4492829d13d2037423e88890136148c1ae8ab11e1e18da1aec6690cda27cc18783070c36189c7b542cf8cd619b44f88261091219a44f982b309ca050c32f854706360c6408586af0cf21a743aa80cd0a5a003c03f8f42853b297c33683070a6a01e404c831b02722494401830f0242036c4d8835d088e275c167861b04aa0a7223ec07901323d7a223c66d00f2026418d8543062a0f7e1ef840f81a622221efc66d060e14d403c8099063604e449288030a86027404d89e30a46103c164847286bb19b4183853500f2026418d8139124a036c4d8830f0536130404b42cf8cd219b44f982b309ca050c33589f10cbe151c18d83190b76120432387a50cf21a743aa852d1e4e0e444e883e307be21244e3808f1e5e007c007893f1112097c06642c98be6154212ac039000d0356018800680f301e433c86f30cd219b44f982b30cd627c406a896304aa16e474c42558cd219b44f982b300f219e43d284e50cbe192a06ac5bd04b6088a055c1510082251a03cc66d028619ac4f8869d00f222242448261019101e62a1831b062a034c335866d13e2151c18d831900f2212404785e7003a007c24240798cd619b44f880d513c601e44b1835d04aa097c055893e84ab19b403c896301aa278c38181430cd219b44f982b30cbe1e441ae82fd0eaa02ac18d83150a86035c03a866b0cda27c423e88030cbe0c3c0148255000e111c11485b90c110956335866d13e211f433489f309ca050c32f85470a6a0954492850305aa14b44a983e31e4e27447ae806707260da41ed42558cda14d418d80b10a460b2416789b112a6018c07c40ab86360c542a180d7001e19ac33689f108fa1d54345866913e613940a188030cbe008c4e383ed0a5a3c8c041850313d2012c49280ab022a03ec00340d58cda1c0c33489f30566050c33589f10cbe02cc05a89250a46095416882fd0cda01e44b1866b13e2150c18d831501ae03541ae8849003a179c242c57514fd0d7633681f703e63d9449f40d58cda007c011884903ee24fa03cc7030d721a74334866d13e60acc0a1866b13e2197c2a3831b0632096c7bc888906ba145c23e848513c6271c7af80b3016a249429182d105fa04ac025808b10921c743368543062a0bac0fb8079127e04ac01189250166035238ec66d0cd627c41ae8485138e11f44f185170d3a3de4444825b0e061ae433489f30566050c32f8a2d016602d4492852305a20bf409581f700f624fc0118a008bcf007400f8932888f19ac336844713e10d76335866d13e2096c33489f30b7a197c3c886090c1a1a747bc888904320d745414447815e02b44f185e70a450d76334866b0bbe0c6c18a854301ae003c2f087550e3a19b44f984e5028627c432f85351e6a0c9c21a8a7b1e4e0ccc4e38933003a21241f6852d06ba111c19e846f13c53de612d8143091203227bbc14509ca39d2798cf3115051b363be86cc9e9b05147a64f7588c2092a780c66b1e013dce3358669086a16bc2eb4f7185fa032c382869f8f2a1a7a7b7c0b7000d3db638282fc9ed70a6c4d84f698cda164a7b3c66d0cd615b27b2c151128d3d8e0a280cd010a3d8634f87950d193d7e18d83150a86034a7aec66d0a8e14f418d8319061e0edc1ca8033006e0e4c4f4808b022e04544e8884911ce249402780dd14a13d6e13086091eb303347abc7991eab1d743514f538066001a73ac2b3021d0ab62de82ac92fb39d44be8aeb06b22bd27a0c66d0cd2161a499c66d126615547a049338cda24cc4e34f3b8aae3cea35bc6b70ea53d462968f4f8d3e1e543ab467d8cfa1a3a35bc7b30d6d3ce679c87489e9b033455e810e9e971ba43c3c79d0f0d3d260bf81569e8f19ac33485ab0bea17dc2ec8443045608647a2c4091d06084a73ac97d06b639d27a1c08f10913d062ad893e9267155c4994f3f8cd619a44fa85e713c939d61ab8b0c95cb19b4335857513e2222449f89c70ab6006c50f4abf95ca39d455f4f3d8d021a4a79dc017143d3cde72c854c9e6b19ac33485430a7a17642ef85af08793b5e0a18ed69e67088c772869c9e5f151c18d83190042023a750c66d0cd615ba74fc66d0cd606042b747618ec21532723c54d1c8e0e2a55ec6af0f4e1a72507c67d0ef52626336866b0ade008c2b64987832215d24beca13141e0d5450f49778e3e1e543bc496f86c20c9c220495782f21a04368494b83220552493c55514fd231604880068d8f00dc00345238cd6262433686690a8614f42c285230d8e1204242897d12ee0ccc21e487f89562c523bbc1fb07de168a156c2ad0c951b1e291853d06360c3c4a586c702322312363c6c70cd6262433689870cd2262c32f854306360c5427282b30c9620f43d282f504be098433c892710fe1ddc06b85a300460fac4bb494b8cd62624334898b0a8614f42dc85bb1d3d20f615984e50c1a192c3c887ef8f4e1e92291c94b0cda261c3f7892703f219ac4c4825f0d8e197c2a1831b062a20f430685230912168c43f877901ae19ec00786cb02f1252e334866b1312262c18a830f0b7216f41148956907b19b44c381f90cd6262412f86c70cbe151c18d83190f261e5c33d867d0ef21b342d1817907de003c047883c8fdf19b433485870cd626244c587ef061e) (ReplayFast.packedGroup 6 0x7d41cf83bf07be3cbc2b743df832200921dfc065131207d21aec47713c907d6334865f0b7201942a9831b062a150c06b888d0cd627d40fa809906b907d61cf86690cd627d42dc831b062a150c06b888d04c201942a9865f091218343c987950ef20f7c1b38ea1077e0d1c4e9807907c23cd403285530cd2197c0a8894903ea16821dfc66906360c542a180d7077e22321efc39f0cd20c6c18a854301ae22342a3837d1ee60f7a227c66b0be90f7e2a1853508e20efe33580ab0b5617d2055c669062a0c1c055439f8cd60194336856c80cb0c6c29e830f02320e7c2a38543077e01941bd43bf8cd219ac4fa83bf00f10e7e334866b13ea01e41cf83bf924e27321cfc66911d6151c2a1839f00ca0dfa1cfc6690cd627d41cf825f04c2250c011888c873f0da40078f730b7219a433589f50cbe0efc446848907be182453d839f14e10f7e334866b13ea12240a18f58877f0da40078f73028616e4334866b13ea01e432f801f004621344a181fb07de155c5908b0d073e2cbc30385ab0f26175c3ca83330d1a273c0218084873f19a42a185350bc2112423789e48157092c055898a859f139473a82cf0c9504a61908369066d02ae3348f3f02522792032c32100ca02ac0038091012a19ac3348315060e29a452d8a7b073e148c12585ab1e8e10842eb439f845608d47808a8686bb0514130848901923d5c30642cf8f5a0b263ae86b4834f16ac2a84129813e2a72055c30f060e02ac14d811586423c52055c0650156070c0d8410b8216239446a80e11151042e1ef891301ba26b2055c53d00ca0c8433586690a6a02ac08584cb0b5e39ec2eb410b8cd216b431c40ab815619a42d6863a815714f4187831b022e0c842a38319060e04a405989ad034e022c08a8843122603745178a5100ee013c0268f27140e267408581ed1e920f341ae80aa834f02cc4d6853d061e0c6c08b812900ca150c29a8315060e0b2455882cf1552129455681a701a604e454788851226026c04e85231eea2692167c321079e0e7a164c04b0cd226dc15984e5135a16e419e80790cbe14d418d830701ba244c09c81a705922cac32384a709461e8c58e8683079e1cd44ce83e1077d0b262548a7a834f0c8404985af1c9902ce23e80b305060a1456241298cd223ac47288d50c4e11f4059cad904fe2b9a032c5b90a7a0c6c18783070166045c0d3803300623d0414b84cd09f6019416781290216018c16488e511aa22a4070847c85930c3c1838297099a13ec24289ad1226113c06e8f73155e0b2420741298cda072c2cb4065861e00c418382970066133427d804b0cd20194033810b025223ac45488e511aa189c0708ab089f719a431e44cd8cd214f429a84cd099216d431c4129861e0c1c14b8669025218f42424129828619a432f89b7135a244c27282b30c9613fc16a80dd0f5e04a427cc6810d7912161ef847d95462ac41408aa4889f26b448980dd15522ab42528ab0834f069c7a042518d2e168a0d3c251034e3da2223c3690051103e03c866b136a155c49643df81be036c49142cf864219b4335856f06960d9c164c1511e690946059866d0cd200ec2c283931d61042e08588b8843f0a140d0410b8cd225544a88b35129d02ce793830f0a7a0c6c01b80350232151c18c802f0116036419080790cda19ac33485430a6a0c1c1db8f7301563c3416485d90b5a16ac2b6834d098e0a642398101016602ec0138523059e087c2aa89f512ca212c474888b09ca0acc12884870032042a10fc0790cbe21144cb895b028e07ec10f42cf8a6a14f4263854706320c6c0458a43162e287c5298b21166201dc25288468593173414ec3210aa102ae29e8547076e3dcc187831b023216e4190866b0cd2150c29a8315060e177c7a083390bae05441b483670b5a035c263829901560a744fa89d91096250444584e50566120c00b825d02150a7618d83150a86035c03c86690cbe0b3c2448261053a21341648838859f01e4334865f110e21f4446848104be0b262ab883c853b01e43348f3b127a250c4968627151902ae03c866b11d222bc40f8f3b10c901e6336853d06360c3c03c811911cd01e6793866b0cda27c418c8307061e0c5403c809905923b6444485470636023c424829d0cd227cc16785bb0b7a275c4b18f0d138e2b9400c80ab14010b3e5418547053a14f41db866b0cda27c418c8307061e0c5403c809905923b64444826109120c6c04788490cd227cc15984e50286197c2a185350b723dcc32587a50cf21d543c886090bc211cc4f1844d089e290450d807f0a590b26336800f059e275c23e88890cd227cc27282b307be19ac4f884890591042e0a1810a87bf01e404c866d0a8614d418d8315060e036409c892501ba0f7c4f442cf853a01e404c86690cda27cc15984e50cd627c432f853d0a6a0c6c18385bb09020b3c06c8139124a03744f484cd0992186c20286470f5219ec3a4842a859f19ac33689f10cd227cc03c8099056613942a1831b062a103c24082c982860984085c0cd157a042a14ec29d0cda0b3c4f4803700f20b2433684468593131404c866d1006150c18d8315060e39f406989251112026c04e852313c60b2412544479006001a167c29d006e01e404c866d1006150c29a831b060e0b3c27d84ff09f2274449289e3027a0f3c52a8470859f0a7406c80790132))) (q (q (ReplayFast.packedGroup 6 0x1cbe3d3872e8e9b1ecc3a646a98eea1aa23b4c79d0edd1d7e3cd87828eb31e6c3b6454d8ed21532296c75f0a591d5e3ac852c8eab1d5c29647538eaa14b2384c7530a590bf638482fc8e0f1c1c17e41278282049a041c147010504ae0a0812a882b19a420a44cd829e1332227c14f089d02ae0a680aa83eb051c0fa47778cce1dda493c31f1e1503e60a480f8811f053c0474089829e0222046c14f01190cde18f83368117053c04541138296044a088c14b02210e6e191839a827b052409e4139829204e219dc31f0675106e192841a88330c9420c4417864a105a492c57b071923ae3338e40866b0c7c19a434d86420d321a5c32106951076192841c883f0c9420f439786460e5a06bc14d01ad03460a680d081a70534069439986460e621cec3230739186633586188c2f19ac30b46158cd61852309c66b0c2518463358610826f052409b413b829204ea329c6690ca50f860a683e091d30b0477848e780723b12472ce8b15951c1617e87050d971e5436548d5842e1bb40d0470b85fa14b477a870a9173129c1c747018e020bf2457c2fd0e1a1c2a446c21703461bb676886ec911704b4036488987b20d3a443c091025a3cb234dc02f0d3522162d7855090ff2c6c2248b148b9b00c42e6487d9cbe0e3a03ac66900e921360188072909728240048a309093284c0048a3a908f19a426288458b6218da421ce570dd120f601c8323000d20e624f82771d09207e2d585d68e1f0c8c2a846878ea21a1a198c70f0661200e22883448f6312a420647a595962b4c1aa8ac88f2717fc2f447918cd2130431b478b868a1dee2f487170ed71dd43c5476782e63af23a4cb0d165e112459046db9c963ada368cad108922b2a349c66b0e9219ac36886db0d251d2636889c30aae24c2341c68310fe2ab2341c4a9094a2aa203cc66b00f227b42ab893c8a471a0c34086690a461a0c31089848e6b19b4334807913ce18844d3471d893e1032348c6690d221a044d2861f13451c4e2bb84ab071d1a46334869113411ade25486b68e071c0c38e8b0e8e071c4c381471d960e113454b47138892114454d46d18cda1b42357c6af15222afc11a8ab68e072c9c2258a9c8de71c641a246d1926e1b6c4e046bd95fa18ae0068a4c8c4b08ac73640658c4a18ac03246b988921ade3b3840c8d6b1e7438946af957e08cc11b8a928d471b040b1469b825a01ca34bcadb02c91a4e2aa89388d23277431089de8d1f1dac2a646838cd2148c4b4861f12d91a06316862700c919ee79285868cf30e841c646758b0a19c61d08e468cbf399c0d1463b8af619c2304c4ab0aee3992303c54d1cb20d022f3c6610d361ecc3d8865a8bab050c12e80cc8b4700640f980411ec516862a285391df51336103808a890b39140ce448187f213a42a5447d8cce1682227c401011510562ea84ef0ca5104e334826f0ba2185208cc14b02311046159864887c302d413380aa87bf123428783f30a950f760a083dd00a20efe29686b702550c6e0a182af0082043a08bc261091214b47a780c88157124406940758b6218e2032c66900ca150c03a853d0882276c33589f5062a0c3c1ef8a8280eb19b433583e100ea0de44c3407580ea02ac5158065150619a429e802f061e0c6c08b88eb07c20d7433589f50a8e150c18c8315011e035c502884d111a005c00c80430082250c4e689cf12923c4c0a883be815719a440280ab000d0f9e33a816281570f8403286690cd627d418d8543062a0c3c1f38a8306f2035c44684cd00ca150c29e843f082a1044049844f01550f9e7b383e180ea012c334866b13ea01e42a38543090a0f9c4ed8481082615542ab89cd12860dfc0108023001e0f84426888d028e0fbc04182610bcd104e33483e713b619ac4fa80650b462cb21f3ca7f08fa121403a804b00ca19a433589f5100a01e42a385430a7a15542ab89cd12860dfc1998021001e0f844e78007109a0f9c0a380830d261c343af843f0822104c4f289ef09aa3c8a23ec48500ea012c334866b13ea01e418d85470a8614f4187802f022e23ac0a1847d0aaa155c4e6894306fe008400783e10046213444683ef04c2122404185e78d1e1df435080cc8b9b077c0d9447d95c201d4334830f060e00bc0188297155e2b4c13f89b686bb19b43358af680eb19a418d8547063201d423e40778452056203ac35d00ca01dc03a83690b9a2a0a03ac66900ee01e403a866b13ea27340148555032229fa2e6c6690cd627d403285430a7a11044ed85a3862a0c3c1ef44cd93b60f7e2df83de890b019454186690cd627d42a1853d062a0c3c798822912ce16fc4ed843f0b6639721aec6690636151c18c835d011a01dc42643df8452259a03bca2b140a01dc527435d8cd201e433589f506ba15544e6855712860084426802307c2003c03c83ef0cd219ac4fa888d091209840a2865f019a1a8c3ae877f0b3d0d761ae866907be06444a143df82e63a821aec3df07c201e4334865f0636151c18c835d0b420fbc23ec08b10990d761ef83e1001e19a433589f50ef61e043be870d0da20d7444680231286097e12f817886bb1a843cb89f9161a19a433589f50cbe150c29a82610912182c06585e108a202641ae43e180f219a40fc81fb1286008442643df9ece29fa1dfc9670b7e276a1cfc75d0d2107d60fd83ef01010196032866b0cda) (ReplayFast.packedGroup 6 0x1af421d8847161a2c1c58784290bfe27542ac817f1269211e74d83910d223b5c34980651d623b6c35e85b907720d543a48b2115061db64da834480cb1a447458ed71d36211c3c880650c571db42bc8eda80cb1a44745830f060e211c14c87910a86151c74d8ed706f619a43158065132e18744ca462b9d16211c3158692947319b418c830703da0f542c849c3885226f2423c30f060e01d442382968f233a6c7458f69039619b43348587036a392476c8a328d270e4474d86911dae2bd47458ac915d6150c2a3837b06463da40e5866d0cd619a429a8319060e15442c381b514723b642bc8afd0b220f5435e85b103da2bc42378afb089217fc34989c302fe25f235ec5b50f211a463368623879a16421c8c6bd148e3ac474583cd0cd219b42c283910c360c3c183870f0532188c7a083190b5616bc0da8e9b1ed2072c2a18535062a11bc3488ed9147628fc2248a488d7b3a6c1918a471e2a1af2523ce9b148d3c8e05b81389e33067c77dc1b51df53c5e3f787529e1b3c342f54f13850239b2787ca870ac53c363b58e70965b39bc1094a83964210a45964a7b950610a453d4f0b8452055a1c9c393000d3a3e74782129d2718847494f058ec61da42b14f01894a252277dc3a10b193bd650787b69de305fc0b6467b8cda19a433d4eeb8a7a0edc2c24edb96222bf41aa8b309db33a2c7278e53033e00345644ed79d3619b433585470a8615b42b7819106f93b4613486168113022c044820b00553b2e29c8531092e124478b4eb785723c7a752c2e502753a86011827101ad3a661b28f028abf17fc2af4e9780e601b4744c201011d256e0e5895a9cbf072c0cb8e5e9d03210c1094e7d83022a740b7815704c639ee170824a9ceb05540ab81b5043225b2733c49101ad39863f78f088ecf07343b34e5f8c4a05c272ece4f1ca606840da8e711cd63a9272cc1b51d2d39360a98e4b86160c441144e41846a085a59ac3251e552cbe15a8228964f0aec0fe831c948305fc0aa4a3f948228fc18e4af783d2164a572c5ff0ac5057e119815e95c308cc10945c38bfe170a3b3c7671e4a055256dc42919951bb60ab8155043206d410986ed033d2b2e24b80d2957f08640ab4abd846629a413f86e911aa390c0da8e9702c52ade7388e6b0ec6390c558c233155f058c509c173142522d6727854d0e4e1c6445a4aad8322055a4f8c44913e1284e50981569553166c2b04aa5877a0e2a4b3c1b502a9253e4a7879d07421cf419b8e5712cd2a8e2248342953b06040b64a9b9dd6196a54bc26b032525562538e4f0a9a1c9c3a1895495270f642cc4a91844a055a547c3fd0999276e4ed8a8d8db21bbc4a04a8786a2110c1a64a07940e1cb2500c3c9140129fe134861486d70f241b5834a94e3024c65049e38742278a45ac3bd116925b60d086ed0429093e20b844312d909361278301049922d645a834094d309fc7394a5f846a39b252dc2351d11294e21a8f0294a3072c2cc4a4f82ea058a526c431067512e625884b90a9528c6218841c945f0d9c19b4a2d9b56073463e4a2b886a0cea50dc5b5083d25264a4840c8de70ef43794187830e08ec0b74a138432084a504c38f1d96102a0c4c18906e20d2c1a6802b07ae124423946878d0e1b62503c677033d28161b48f0294030d8c1a549f986ce0d2a4fac23702c91aee35d82fc926324c43c649f3839a05924f8cf3712ce3c0c21089cc93df3cdc1a149ed9e060cdc24584ed0a9527a61a889e788423c0a4f2c5e90ab6058a4f1c49f0719277e0e6819e93bb0d641a149b193620ce24edc7430e56129c49289d98816275e1d084210675274e0bf815293a317fc2e249cf9316268a4e6c9310a99271e1de8e610715270619b833b06a210844dbc343136b3a9c20449b1884210224d6ce4f1ce2394c7358940934b0994125498b851a262a4d1c5ad0c7d2686112817d02ad26760e58e4893170a4c18e498983b6261e0bd816c930b2da40048bde92db3c0c4b3c3510685259610c85da92c70d5c1a1495b845605c24aac79d071e254e22183b9069d2546253834b069a0ee4221838f1d961e724a7c4a70f3a25267658924928f07ac0b645958b3616524a1c31f1e29250613f8932927f17fc49ec7630f0e17a21eec42908110b5616a83dc8f2b08d42d6821704ee1e5249cc6e30e0d24de2ae859b0b2124ce10a81a1043206d40ac49318e861022496c02f118922d61c5835107420cda34ac2130d2a029a3d9c369004d1e9e253827f071e085c3d2c6f10e591e76253840c8f370ef41a24795881a127c31f45a387da168a08bc145022d0b3e0a182ce8f070aac76b477d8cca3d6a3bac2651e311dbe1928f048edb3a2c3d246d19d161b422eac4830ba910463318410855b1994156475d828639d23a8c66b11691d3e1328e808e1b19ac76d460d8cca1832305c6650c1504360a1810c821f050c08746598cc2196232dc6610cb5195633086548caf198432b46458cc61912042c147010902060a380808b3b199c2ce40cd828a0332064c1450191032e0a280ca8c8f198c323464b8cc6192a321c6630c85192633186488b3f199c2cf46e58e1a1b92390c75d0e9d1bfe3ae87208d771d7435d46f18dfe1bc2356c6ff0d591aae3a886aa8d331d4434c47398efa1ce2398c77d0e611b8e3be86e28dbf1df436f471f8f2a1c7a37bc7950ded)) (q (ReplayFast.packedGroup 6 0x23f227dc4fb124119a606e88d2833b39640ce465f8e861e1232ac50705b23c8231dc89f0136217a317cee90cb518ae46c891701b62662314c89111e6037c4784625871e0ee474a834e8c3b110c4f0834e8b8b0a140d145478b620a7229ec02f111514d614086da8a4711b412444fb9356036c471444785022232207c2811ca90e46253840a87171a1c02b409f921223ec04f886c86bb187c4894341807206c218cc03903650c561de8606861f15843b48762860f05cc0ab42d3846a24f20fcc2d90cb502ce2f0865880f316c4239407582fe00aa032c75f0ec10156745805500f202cc58b806506a219b433485470a7a0c1c58e807516360b4c31c863d0a9e16b42da849f0b0a161c58c8add162a07e42ff840d0e7a1cec3c3875f0f260c3c1db82111e0610842e242d384ee01540598307163a19b433482d30a9e16d42c28587061f07e40da80b300aa2c54566806506a23da40e585470a7a066c36c83b70e8626c20fcc075016601941a8805508860d340fc42d39d9a0b4a03ac0b300aa0c1c58e8075061e0c52183c05501662b342bc866d0cd2161c0da805501662b344ce8f6881673a2c7b481cb0cda19a47588f270b0e0ee41d081b5081e299203cc06506a23d9a032cf69039619b433582d300ca0d742b683791d3e3ac41dc88491666212a032c05500ca2c5c0598e8b0caa2b4c03c871506822c32059ce8b060e0ee403280b2860f0b4c1a5836900ca287c0048a4281672b4c02a867b162d01e62bd8f69039619b43348e530e4e067c77d838a80cb3a2c1c880550a7a14d42238315061e01d40328b1d159a2c64059861d00f102ce02a8f690cd602cc58a85b30c52059c2fb40b380ea015458e857905023da40e5866d0cd619a431285f90886161c0da819d0db21b5c3a18e6b081208542e085bf136501961c88315061e01d422380551ed2072c336866906320c1c31580b30a4613ec03c857702ce1d3c0f686291d62221c2c3815107721a0c0328eab15a913ee11584fb15b1148e1878075088e19b433586690bee17e42d984430b0e16140da83a10c5e01e40a88065164a3c0456a40658a46019456845238cd619a4252863b135216f44d540b38c560e4418a830f00ea111c336866b0cd22b8c05985f70b66161c0da862f05021a042918ad1042218ec0a880788c7719ac334895d12be3a4c4b0462f9ed2072c31d8ad881670c541c8830f00ea02cc3158f6906320c1c115862f02ce1d3c44381ec8c5f0c541c8830f00ea18ac03c8ad90af62b647b481cb0dd918ae1c88315061e01d402a853d0a6a18762638557864a16cc2a8430f80aa3da40e5866b0cd20c3c183827705320a5c2d886370bea17dc24f84c3088608ac7428b1515a213ee2bd888c862b015418c8315061e0c1c56e861d1569111e33586690b56175c21085d900aa3da40e5866d0a7a14d475a8f410b0a0e84223815109f6127c263807504ee155c7a38add0af6197a2abc0550aae2c5227dc66b0cd216ac2eb8421061e0c1c31b829900f22cac7a38ae6888f19ac33485ab0bae10845688f4715890e4674584fb0c560e4430e82d31d6210147b48319062a0c3c183831f088e07ac33a866f1565111e18c8a3300aa3da42a38535060e07b41ed862f0012282c0bf84468ceb0ee456b81cb06320c54187830703d60f644968ab311ca1b443578696872313ec1c88674881f15ec207467b9ed2072c33686690af61a3c72386771e3119e622687928c570e4431584fb0ceb3da40e5866d0cd23a2c56c857b1c9e394c0cf81b50b1a0e84723865587723ac2315c4fb1d6618747458ad08c3b3da40e5857b0cf5155e7b481cb0cda19a42d68f410b0a18e431b81b5034a0e8424f8ebf15a113ee169805507222c743348b1b063e3c5458c85ff0aae18e456e85b509f6127c51e862b0e7a1d143b486f10ac605cc0ab82190c3918ae58a831f081a102c0fc842106720da40048a168c3b01541098ae1045605bc55c455780aa19b43348587036a3da40e58277034a2b340cd86d30dae2b743b48e6b0ac608542a1c173157d0e461c885791ed2072c33d440f940e0e2a03cc543081e1a0403c43919d160e422a1c66d0cd619a42a186810c3e26bc4d985571255150e33487350a86155c49d86211251150e335866913d618844d443918cda16441dc8055159a15dc33686690ce90b4e02a866d0cd2151c77540658af21534347872b0cee01920fcc87f160501962bc8f69039619b4334819f034606d434086790b19015633586690a8e150c74d83910d223a2c76b837b00ca015430d87910c5615e45698ad70bfe272430e89ca80ab019434985430a8e3a6c3488ed706f60e442dc853d0a6a211c02a8b310d7a10ec2378749150626e202ace9b07221a4476b869300ca211c49a8eb10772150c2a3837b1ed2072c336866b05a61af459b85ff07aa27144e58a5706821c4438a87590d0a158c02b805503f20b6428383ef0cb6181677a859e85a7211c0328f690d223a2c51c815b0a86151c74d8ed706f60e442dc866d0cd614f429a843b08de25f44dc89bf137a26ec38185010bfe18142ab80990caa24bc3da81670dee25cc169823892fb0e442dc8a7b0d2524d62a1854706f616e4335853d16222c3458786bd0bfe10ec4e18b06908f01947b486911d1628e43498ed7072216e474d866d0cd6150c29e897d1db6) (ReplayFast.packedGroup 6 0x10c27182ab0d66043a155c14f10820fbc0fd8e58820f297417782f1055e041c15582b3128a25644d5857f134e1d2c0a7884107de05344418545010a3d8c1cf848309121dfc4cf88e108fa154c571474b829e21040a6801111051d1e32583e91e2d09460fd83ef04a11cbe0a5814f103a233452e81f303f622cc2bf88de8c5f15f448843a587d2010c3a9872f074901fe0a4814b14ba268c48e842b01ba042c27e8661029e20a426c891f0b7204fc2e785d1120e01fc47b442b94ba247448f89a30b72053c0a4813f0296206c44a84ff0216198431785cf0ba2232c45d84d300ff120c12c8a8b095210ac3a58747144e1a943a9807f019918be0a4814b112a0b6427f86691222135c3178642923b268c52e81490296042c3168a8a8c5f18bc3d142218292052c52e810b11420b2c58385b9027e09ec56b82830ba222f412c8f091dca088246fc1490296237c06d891c9353069c47d4969802e09740428107115d23ee2a283130b4a185a470ca5d11c226a227dca5d0292052c27d48e18292052c47048bf94ba05240a5896911f6037445f4e9b8892270274ac1e11d251e1601887849d27070c0d64e8b87aa3b1272cca0f0b3d29760a4814b02022972491c4a51cc90d761ae86270c42248a1aec35d121539263aa869f01992cde27e810a9667004404141f99336163c4a641f58a0e07e2092c12507de07ec38582fd02120e7c7aa81f5023a0322092c1fb02492cc60fd848904c20acc5988125824a048417e8f5501912cc615984e507de07ec24482610e16047c08b4b2b8cc2042a593c1491216052c592c2d902152c667aa8487163123be2a2814904ba096447788f90ba606e258dc545062605243dc87af0cb2178430a85b90b9e2c6a58ec14902962c72590c14901b6053c41a82a70a8a0c4c209861714fe2c3449085530b72191c3d58a0f0eed2c76166810a9637191c4904b198032033258bc5d311b92c560a7814d004d2c460a78149105207ec4864b0f8292052c48780dd11a119a60a4814b0cd1247e0a4814b029a215c06e886c91c3238406d891e961b036c2728920960f05240a5814d10ea036c43046bb8136094c35d812a95af05240a5862d0c4213ea488c1490296187c334c6691221272e56b89ca9607050c0a381411032007c44b4afd8a1211c257dc1450282112c0524af586aa27ba578c26d092e035a575c1df02d92b9e2888138811b00ac0464ae384de174c30c4add886e10e418e4ad9875e0e7256bc34d07e60d3a56ac4cd07ee100c2cb4ad38b6218fa568c7b109521e22566c36906992b262748f0307f226ea3c2c1e503651a1e1f885b50d0e16d450d878508392b162178f02957f1b4c285839c8a470c4c0a48305029a02f429180be957305240a68091048a02f2036c14f02920f3c0364ab58c1e1762559c14f029a05cc00b802d13fd2a0e1ad8355142101861fb806094f709ac131816e94cb0aec15f858a910f00bc0968887012203f452bc4eb023129261b8834a948f009401584010999204e419809b1025290e1318156947f153c2eb85db057e09ac150447984c212240658f61010511d623c853108e928f6246846e94770c7c19085330a620dea51cc26503fe059c0c94a338952102a50fc49309160d320e3c1c9038e0a8220ac2bf08290f7e01983cf07350ce6190834707be0cdc2768338942f0d2c1a7848d0701282e1ea839a941308fc0b84a07889610224f6c17f14823bc44c4815703d2275402a49eb82fe2a740ab8a4113c305bc170826300a927564e7826d02ad273e012844f00e9272e1c0834c939306041378156938b163c4e1c1c3035d26fe0e1858880c30804030808a937b126424a83389377142418e848d09160ce21efc3df0a1e0ce4245831c937324bc47389b386960d3c478c50911e126c61fe808e935f070c2c5499d8a223a924cbc4a514112656252840a931706c40d7815502b225cc15a898a86d706440aa802906d60f64266498b85ba07fc150497d89ea04624b9c15904d605524b0c18f02a9197e205865f13a1257e0c7815692bb05fc49a493b83d605c249ac1550576055a497c039073524ae15e8158922717dc2fd848f0c3106160c281688ee317fc3b88562921302fc43fc49b1d41173601881df10fe173247ec4c1143523ce0f081ae91e3123424047038e063b42472c1c5051606c2471c4e9076d21fe0b681af05b6099443f48d3836621fc0d740bb85c602ec448c5110279222e0f0888d11160b7c07c813d035e05c40b6823b10fd222e0f0888d0f2206cc171888a911b144c2cc488b806a04ea43fc205056e0a82425c14f029a05fc0124849829e05240ef806a908f161c2c482bf09e6194a3b8c7190ee11e460f081708f0b122c287831c8e9315e4789473589820e72386ca7f0e0717bc2a846dd891e185a0dcc2730e19043627287ef1d861b74324810d050a06e2376c0b101a501c6038806f0a2202ec171802f02711b4e1d7839a8da3127413a80d68923127424885f88d7b123424d80c08d5f1274069469788da0d3a349c49d0c311a4626085b5073a000420e468789d213b420e405580aa2c9a341c055139d1a0602a89ec8973015425c467b80aa262a240c05509010f7e02a83de8ceb0154788466f80aa3c6a2a5c0551dfd0c7602a854a8543015418e429f853e0bfc150466d837e06ba335c11d046a)))) (q (q (ReplayFast.packedGroup 6 0x194c08586610442238424482611eda1a7c00880ca809f0134084814b0102233452e814911420b2c0a68861029e207409f830d0a7e013c30d827b0ca6042c330822111c20984383867d1665013e0a58081029a21840a7881d00220134084814b010223340a488a10596053c40e8545062604fc041839f009e032447086150166104c4d188bd13fa0a8c17e40c98296053c040881d02120524450814d10c20c4c18284790132026c12588c2809f052c0a78081103a042404186891dd20e7c466814911420b2c0a6886114ba178402788e108f2048432c810a809f01340a58081119a052445082cb027e02cc06482fd0546013a064c14b14ba052459540b3829a052c040886104b2013e08388bc809b04240a58081119a29740a488a10596053c40e80c90a2a0494085804d021a020c344804f1dd202ca086c14d029621840a780111039013e092814b0102233427d82a90cc6052445082cb029a21842a28313027e1a2c1cf87ef05fa191413085b90c2a2382026c08102960524450814f103a013c46d804d116e29740858125021223342c781f50c0a237a064c14b0102233427d814914ba032408641258292052c52e84fb01020324466410d8296020446682a90cc604240a488a1059605344308a5d0a8a0c4c09f86490f461eb43d78ee9115e098412c88e1117a042c28386590cfe17842418b170c2904260a58081119a052445082cb029a21840a7881d0fa629742a2813f0a52147c1f483ef0c56237c2c0857d09f60ac408486490f5e22bc12e825304c222b446188e10ace1c0a084ca5d0292052c064c6210215020652e80810212043458e80c8821b053c0a48a5d0102036c41a86670cc6237c490857d122e010c4fb4109829e052452e808101b620d40fd88df029607cc3148581122e010c2bf84fb0c7a0d7452540c98292297404080db054e2c1c09f814b061a14fc06485170a3a120c24484871232238448a88ef021622bc58d861b15ae173c32940c98292297404080db160e052c064825304c2096447f88e111f2042c08384fb161a2b5c20887ad0f463ba40848501123617c447d8b2111bd04260a7814914ba020406d8835027e19fc1f7865911be178447d41078a8a0c3429f84130ba22b4c32940c9829e052452e808101b620d41538b070a8a04fc0a585490e0e22bc78482fd0dbe283c3d78f551632245406481070e162c3427184df0c56033448c857d001e0ccc46f83810aa60942083ca5d0102036c0a482a70a2a167c46f810709f60d743244107829e052452e808101b620d4153814b0afe18a402081ba8193053c0a48a5d0102036c41a82a702960fa41f7862b11be15f42c084fb0c520104086408194ba0c4c0a78149027e052c182814d0fe2242c4418841020e0b3c17c88e10cca12240fc810b05b2141c09289a70102266c2c7894d034e07c402687070d761b8c45f81d102b60922040c13f14ba0524485814f1082053444182f911c2199424482cf020e052c08582d9024a269c28380c907c6013c04081f3128a15fc27d84e50cfe1eb432540818e0e1c2c33e8109010107e60a6888305f223842448665059e041c0a788410292242c52e813f029607e44d38b25024907e6064814f10820aac0fc894500822912155c14d11060be447084890cca0324083814f108205244858a5d027e052c0f989450556160427d89990216139432583e90a0e3c5a17cc2cf0192041c0a78841029a220c52e8545062604fc59382f913f618642a98251134e1d442b28929005a005c51042f994ba2c9c16780c9020e053c420814d11060524485813f0296042c33082f9134e07ec09288af0a3a120c3d7899f0c96173c4d542f98fe226a2167c0c9020e053c420814d110605244858a5d027e052c17c826104b223844ac810b0a0e0c6c2e885d309f6267c27284830c960b3c3d68041008619fc4a2862b07de16044d3431b829a220c13088e104a622fc3f885450e1903260a688830fe215142dc80c904a6098445f870d11c103260a788410b7a25140f9810714ba04fc06485250a3a0c6c1648b2705f90326186853f0b721acc4d58653029e21042de8945029a220c3f88a5d0a8a05240a585a31322032427184df0c56267c1998eaf087503260a78841029a220c2de89450b46264402081f30b72041c0a4890b14ba151409f831b1e9a1ac416480170d3e24a406481b9023e238433282fc8d671ccc47085bb133e053444182610d66053c42085bd128a01040f985b9020e151429f8441066606ec4c88b190dc11cce2dc814f108216f44a281f30e96269c3318107029a220c52e8545062604fc30c8b270ea21594494899104ba2c6417e46b38b72053c42085bd128a07cc3a589a70082053444185450626266435988e10c321d442b28ab312511ace0a7884107d216f44a2804103e616e42a2853f0b76267c22083270e6516f62dc814f1082151418982ab09f607e40fb81fb1252269c3a888e10b7a05444ac41f9855613ec0a788410292242c3a589a70b0226641f480430d6619f4040804d009e07e2359c14f10820aac27d874b134e16044cc8043029a220c3598f768e971394331814f108205344418149121629742a28313027e052c59883ef11c2186459385530eee1dfc3c08a0f073e25a449481b91322042c24385070ead0aae083814f108215fc2c189a71332) (q (ReplayFast.packedGroup 6 0x20a426c804f123e1224332813f007e010c1d284ab149500fe0268a5d003203740a4814b021613f40a7882909b2013c48f826109121994481803f008a160431482af00823d32022c149029e20a409f890d07de392201fc149029e0044414401994ba013448f814f0296206c00881490296297400b810b009a225427f814f103616e4027891f04c21224332813f003200fc467804505e207cc45885810afe23243a38668808b052c09f891f029e206c0a4889509fe00fc46782d901360fa4040862f119100fe0fd83ef0135006652e8017134601342508a8a802f013c52e804d123e09842448665029e04fc0a5807f09fe037440d8017119e07ec1f78019116200fc04d84d709aa19a42c188c8807f052c0268a5d00fe03740a7881b0022247a00cc04d14ba01fc06e891f00f62974026801900fe03740a584d51192134c465814f1036005c46783ef03f6013c48f82610912011408e80cb0d4219f401f808480f7052c0a78011103501160a7814b10360fbc0fd85450a7e020c1cf877f0eee15542208333118d00660a7814b009a297403f80dd1036005c46783ef03f613fc027891f04c21224332813f0a5a3cf4008807b0105005e0a5804d14ba01fc06e84ff009e247c2448665029204fc0598017115601f429687570cfe3cf439887ad008a22c400c88c90afa027c0648668808b02cc0a5857f0cd20ab40a888ba8033053c0a5881b0a8a15240f98045010a0e9c0078019064e231c2b48380813f02cc0a585810afa0ac4324866880fb013452e807f01ba052c0a7881b009e247c130866502920fa44648581116207cc08582d900fa020200bca5d009a0374059814f0296206c27f804f123e09842448665029204fc04f83e9119215f433480170193187c085401781ba052c0a7881b027e247c27f80b3013e0fa4464857d0cd21604158801703ee0204324811f0f521a7c06540b38296135c26a86690afa232204fc01703ee026e03d852d1e7a020a040c14f0296206c09f851f07d223242c0857d056219a445787af0c9101fe0a4814f105229740a58081162207cc314858112060fa403f4081809a05240a5889509b2053c414804f14ba247c1308665027e042c03e807f07d20fbc1f18903121a24142c0857d0b1e18a433488f5055e192416b8e6080ff297402681490296042c03e84fd112a1364027891f091219942a28537062604fc186853f060a053433f87ad082219a43298ad30c7e16d408b8099049611cc04f407d861a14fc30d86531221013e0268a5d0a8a0c4c0a78149027e052c0a6804f01ba136406f882910da243c04d807d037218643a889010aa6020448684870cce1ddc3bf8b370cfd01f60268a5d009e03740a480df121e13640a585b900fe042c33484fd12220acc32587a31dd201f4175865a80fb16e40278a5d009a037c06e8149121e01fc33482b309b2192c3d58a0f0f463ba40a5810b122213f404d814f10521514189807d05d219642f086170aa6159c040847d121901f62dc804f14ba013406f80dd0292243c03f86690566136432587ad013605243eb814d10da053c414854506262c64480856b00f9026e0268a5d009e03740a480df121e052c476809b134601fc08589111515026e52e804d009e037c0a6814901ba21b40a78829002e07dc48787d70a8a0c4c0a586150c32020404d80850082010c31489030b06154433485ef0bda16c41ae809f01862a8204dc149029e20a418985450c3202042a9814d10da005c0fb853f0d1a0e7c34f871f0efe175423e8907121a1594480848712dd02061f783ed121a1594480404f809a2974040842b009e02cc48f814f0296206c455801703ee097418985450c32154c2d2809b119d02ce1898545009a10ac30c855314ba05240a580e1111e02cc2d288a2816705240a6814b14ba0134070884f029e206400b81f704ba026e3bb89570f01013e52e804d01020c4c2a2842b0c32154c02781b90166053c0a5891f1036233c04d88c681670c4c2a2804d085618642a98a5d029e05240a5814d01c2206442788a3112e026e0fd83ef0eee121c00c877f073e1bfc042800d06c102060a4814b161e0384452404f809a1514189814b009e23442158750809f013452e8545062605240a580e1114a24743a8404d94ba1514189814f029602043e988cd103a01340fb81fb115a237c02788e10ea2159c03ec1a70c2d013e040804d14ba052c466814f103a07ec46f804f03ee22b40f888b705ea0524450814d10c20c14244807d0196026404d874f118501f6040804d0e5e13ec0a5814f103a07cc4598a5d119a07ec46f858111b21384178869d0fde0494324407b823a048c7a880ca809f052c0a7881d03ee22b40f888b7029a21841898317001e006403e807b11ae15a40c981eb144901360a4814b010222840a68861029e20744668a5d009a013c08e80b305de0a9415188b3117a041c47084890192032c00b8151115903260a58081009e052445088cd14ba042c06481230596179a059c14902962974040804d009e228408586610192048c08e88cd059605344308545062604fc084810d11c202cc3808f6d1dd21a7c32c80cb0bc2120c30a85cf11b9043624482611ee104260a58081029e20740a6801110c103260a5814f010220740a488a1009e297408e804d119a0b2c0a68861027e0c3429f861b04f6) (ReplayFast.packedGroup 6 0x73a46bc73d0e8a390c37881630a862b82468ccb90122328a467c5fd12c92336214845691970004530831a91932d5c0488b58918711342158e40917b22f466248bf880a1a9245ec8a100162d92450c84b114122ee000806c916f299c18d412b825613e627c87b8862f35540488d7c80db0f3418d8305062e01b40f6859887bf183c2ed42a980da0f3c15483de80f30f3418d834f0aa211f429b854500f1210639f88410e8922ce30785f4888f073422346b38d661aec53c8894915f06441b888af08f122c6255838c84f70dc413d48af819215ca456c00b16b522ae0058b5e91432574778817f148205bc0ab81fd05c229ec1504897850235b244aca9d0302055c4f08154860f0c1c0b1405594f60152445c00b16cd220e35087ef8d821fba43ec00d17a121360bf8849801a002c59c45298a52085a399c22702b102e605c87328fdf08c4596854302c51ebe2ee85d704de1b72272c68f0cee1392022c7af008a1fbc34b85131d49210672986f1128120761418e7e903739fc1198277165a06cc10c87f18396396c0ab47ef8d2e1ebc03480448faf37e40498d488f5f091423687af05d51f4e0d98277042d02e61ec81e5111202e442647af82de21fc06147ad801a2f4a3d3c23719dd1e8615c81108f13212c501475780162eb2399c7570e651e0623088888aab155410b477f8d8227ca3bec4670ef70f5c1a744c5898a0e723bbc00d17751d960068bd880e322241ec81eb1276251c038875d80420d2a3abc78503ca0f6407a884c88af113411a89310f250dbe22b836f06991d4e17081ec8ea304743a5474f8bfe1134169474b8f12102a3a3c001079a0c6c2a4884b142d149613f85248e6b073473c44e584fe139472f81a28e6700041ec87851112079403982df15cd1cc622b834c8e5f354c0498e148e43354c0488d748e3b09a430c470d9aa202446b9470b99d2024c64b4709877a21f43cd4707812a32aa380c29103651bb664a809319b11b8664c809319ed1aee6498093198d1ace5388d148d6332540488ca88ad715ac64946af9a96024c6fd46a581b2025a350ccc7012a329a270c0d909c11a7605480e1042d1a4e65a80951a291a36685809319391a2e685809519611a261aa84888c431a1c310809319211a1e06c80950c4119fe6588091193919f621483908cd300345e74655801a30da322c00d17b50ace56f86f1056518be0068bd48c5700345ee46298ef60132310cc9f012232ca30fcbdd01262f32303c4f5022518162148a068bdf12247538a068bdb044415c85e7858206c22f2c11d015117562258429136a12222e7c00d19a517365e6800d193116f65f2800d19fd168e012844f0055167e11886c50dde0aca2c7c7210f5915be2148be08ad702446534567979a02445e742b380020aca2b2c42919b9155607286ab0ddd14b62ff8451046a1e2a294c22b127514960e687648a3f13147624053899e0474029451d9bca360413f8e108a2f072c4fa44ff85062b4227ec17f128d014e763805289f7325c0488caa89cb09fc0d044e3847a05c2270c0991db9094e05280a904a6033217ec71b0e8a0bf226cce571545135e38c84ce89ab1bc43d044d386b2181a041c0830051134610082a0899f112c1a244a188523412244c44b0685033e06780d3093600a2243c4630699120e22182f088fb3b141cd850909d2132a23cc37100551106137861885d30ba4645857918d505ae0ed816a88573a0c2044413848207a40b8441185b60a821f6c171134a05b21d3c2db074d0fa62ff82d2874f0b740b843a584ce034a1cfc3c90b4e165a1b5c4a707190d760f0816c86370f3476289b307350bf61a283b90e3a3b1217cc1cb02c10bd626087350d0e3b12178c37106990bbe77080a685d711b41a642b38566085a174c5770af631ba16bc22b0886047a167c4a50aee3a32159c16504ee072c0d942b1850612a474242af8996005a155c28309523a42154c8f11d890a9e2bd8766854b05fc4e7427b86d62922130c1410ca909762bd87a684a305fc4ea4221863e2b220fdc84b13d907e618f89ba822f199408b41f7828a1df20fac265148507ce1d78abe837707740b640438ba2010a0dcc2670dd904962e6893a824700c442441218292222a08fc5b10bf504360f08598821713943ae4109858225f2083c49515c501b6019806c81bf212c4f540dd84ea1a4a065c31f1379032613a86ae81672a8c04fc4491369026e24f8443083d02160e18158810709c4069408187ee022a03fc5a50add01f61818311048d01ee268852f099d013e0ed8170809b11441a14045848a05c2021c2bf04de194c29c8618808307f40f6403f84da08a200cc1ff05c2059c0f640178292052c52e810b009e2974026801701be05240a6814b01c2213c1308489029e2064332813f0c5a13f41668019114e135c15486490f5a1ebc33f88af07d20fbc0f98899114616043144019802e0b3402684fd0c5a013c52e80df029205340a580e1109e09840a788190cca04fc00c84d5113215f42c188a30c5207ec1528a9a80332974026801701be038400c82cd09fa18b40278149029a052c42782610912053c40c8665062604fc18287090a5a3ba435286590bc2179444980110196026412540198296053c0a4881907d20fbc44c857d1145005e02681490296297400b89a30032037408584fd029e))) (q (q (ReplayFast.packedGroup 6 0x1b14377878d090a333c35883550d1217542f787171a46108c75c81a71a4a08d42f48e41014e084c30182a31e660332358c8a114461e7a1e1c06d1a12086e03c806d043613ec672839f0af21ac210dc21b07861bae2bc82811cb90f0e03c83c28437002c036821b0af20e7c5b187ef0adf2284661421b801a01b45ec821b0dee1b14377856f090b08c4557421b80da00345ec80010dee167c10d86ef03c21f4c3c84307830205ba108c21904220c1a215c449085639ca0cec4850432085437486eb1c86394c0ce8160890b055c0ac8173036a12140b047d384561f4a2cec24103ce05c2051c141028a028a1f5c3eb06be25dc2ce488391063332445ccc9155a2d6a358c6b119a1220e73e8d1e837706ec15046b194ce23d21e1c6b1078623d40488a5890370d44244479f912a22845da475788921e7a3a3c449081101e603c86f9801a2f9237bc7190e8612241968a0680f301e4317421b843632f203cc0790f5a03641e146db801a2f82359c5ab0c1e175a33cc0a10f61195616d829a8787000447a81c3078517662bd821c892b15dc10e439f889627343b18e57065a1222144c2891c6a15ec6f642898af215dc6f3421d894e087474642398aee2c040928c8680db1014036421d865e3992036c00d00da011451a88f4815f071414481b080db01141cf80af008a00040368ce6815f01146688239008a0874675800b015e2d7a10ec39f197e15ec00287630a9a1e1c3a1821d19e23b543ae8cef046e19e4676439f801622845af407187b222240f58071069612341cf8380859315ec2bb8d4e847301146688001047222dc6734239808a1be427d406f8bb2257c24a404580de08e402282c90fde056c037800100da195466c468b843205cc73b46558af61952022c04505920264037868b0d6636f445087568d6701bc359800b0db615ec6c988a117211b6e164806f0db622844d68b908db7296c6c946b38d422284445404580de011468c42c980de1acc47a82c90dee2a62359c06f008a237c31086ed04fe1acc73f86db10351ace0378621064e1aec35985530e8e26b440dc57b0d191ed678a8d0e8f3f10ac5344783846a11347a2475d800a3c5237cc57b12a91a9e46c8ca48d4b09fc35344738c9a1772037c6a500de0114239870e8def024400288f5038601dc182830d06823c5414d4635950a23d2239c00106360f34182830d0a6e15141a78ec5038611cc1a080910c6a0a6a345c045064e0004345806c8d4b1a9403786db82b622ea353c2330e691a96037822d11951a2e73e87468c3b09fc36d406f8d1618740378045059222f468884810852001466b8d0f0af23c54689468b80de187402282c90af615dc345800519be338424085659e2a1592345c57b0aee02640028cbd19be338473e8f1519b6233466e4495892a185a30ec61d00de01143458d110d4a0b2466b46a5846619fc00285510af229a446e86e90dde10a4721874313e61024006844311122f12345c61d00de0114164857b0aee00143588cdf19c208cc78a8cdd11ae19f230ec61d00dd18c6378867704fe085c10a822b043205c40ac81cb036a066a30ec8bd0af60b242b7ccbd1142002c5ae456b889a12d42064481889a12d4204406f89021fbc03744b58462235a240c06f045a0b240228cbd199a120466480af1159120611a80050e9e1d2466584799e2a333a164c327000a23d40e180770aa214fc2a48159076e172c2c5425d894e09fc12e89531d0902be45782f1032202bc23c406f808a08b43478adf0a9a1d0c000806f09020b24688881b198912063478adf0002234440d856a80df15343a183cb00160b24240868f0de219dc00088d111f61ac457082a70432236c0ac8157036a067c0e583d90eba01ba240c8c9135a2d721e5c67f135a335a1e1c305061a0a6c0d842c98f3a129c30e422d91422122087c1c311e501de47a81c3061a0c4c03b4045808a0264087822d000a15442d886a505910b461688def0aee37f2168c5790af638da164c00111c229e42bb831b0d1508e653c88f4845b011404c86a5021e01140058b671142220a087c10f001a00142a885b1008a026404b822d001a0c9c2de857717b5043e0228099012e0034087822d90920dbc513822c821f0114005800d000a15442d585b1021e15bc74684a517b508b6000822d06960d3c762839b08ce1202116c3c307960c741d884b507390876252861d0819086e53088f4821f2dbc45087ef199d011600680450c3d01e62bc89ac808b01e434b80050aa216c42d5800d00160114085810f079a0a0c254822d0af215dc66b8a7511e9043e00285510b622f9203cc10b001a002c00285510b6216ac022810f01b200140008079001a1e0c2bb8be8821f00142a885b117d5042e0068566808b178447d88ff0852042c47c8045199d042e14184a9055628cc3a5821d04361cfc3a286a70f3e1bc4071821705a208e437c86f705921ed4087810b0a2a197431848ff999622845b548fb919222842b54783850612a4116c00d1c9e39c47368e9d1d1a1a9c735822d084a038c3c1821491f3350c4508b7291ef001476a48f58002070c4c542af860a14fc186829b055d0116048804491df333c2bb8cc491db15e46b048e19a36025465d48df9a32024c65148dd9a1e16b468948db9886024462248d9812232ea154c34b05520d3a371c7b70dc6) (ReplayFast.packedGroup 6 0x11d406c83271866113411a88c3081225ec13b873d1dc202a407080db12fe2304273843b0a62124c264897506820cac47489788727048403686f5001a002c1e5839307be12541e78dbe892b113425a879d18750f7e6e48e3b1c0208c412e4393813209346908ccb046a002c006806d09020cbc1968b4306e30c845248371072625c21e5c321000e00e461d8c41180a129c2b541258462301a090c121024a16c4005829d05e3037c50888948243049409082f1022a180c253864d0d660f2c21082191d1d0bc6092854705e10f3e5c38d9706e215ec4a842f1801a2ff4118800d024a0484618867d0e7a1d1472186f10426085c10c827704fe303c76a80030fe206ca092c1250016154c3588495024104961e78121001612841ef812505e2135466742f1824a1e7422182f116dd1356118873d0e8a390c3788aae824b129c09244a18242003433e873d0e8a390c3788495090a30221efcd23001a129c141857707be0cbc1b587290d5239ac3a080e50cf2085a1efc565056208c460243cf82420f3c00584950ad90f3e25383df1a1204962bb812508420f3a1efc00d0dea10a433e87450de20f7c10b828318690f7e11886db1b750f3e14183de824304842a3812104720034617433195d6077c2ce88d284730c8c76a41218242344c19181a71a120f345248569047210a41984239879a036411c840b0e8a0f3c13f84d888170f342058409093e110c7608ec4879f1bc410b823100162e2a198c00b176d08e6202803911ce24bc23e849f07420d24205835106621cea090c3cf094216ac14e8120824b183c2d5828314661d143788217045617da090c5ab01b2101403d828309522c042f984d508420f7c1448551024a048411c811d0fc113561418a3309aa1d1464386f10a5117ce30785ab1b6a08c415884430be9128668084a10d4e0a0c51984d50e7e1d1472986f1042e08ac49d81710f2231ac0e58632894312842148dbf04620ac422182f100162eba250c283146613543a286f1042e08c463483d91492002c5c043cf8646069c25083cd079e15a614e834b069e17cc0b785690b210f3e1e68a49080a03641e786fb08521bf411886308dfb0a0c25482170dde1aac00580e5023a2d5237dc283146613543a286f1042e08c462344a18942037c0c089470df610a40058ba68df7135462744a189421b6a37ac00d18611b6e1418a330e8a1bc410b86038462330a1e7c033079e11f430146a78852343a154c033079e0aa2319c5790345135614184a90ea10f7e2d583df0d660864320821509aa18ca31ac3231ea518c60058b868c070f3c1a7456d81be2eaa2b2c4a9050628cc3a286f1042e02843a544d980162e4a1e5c5ab15690b36326858a84b7072c0b440b3800a02ca10dc23313e502ce0598e7c833316942b6406d80da066408541879daa33ba036c06d0c5d02ce44a8181030e0c340ab8f15045101e60e180778c9a161a036c06d04b60b34224821b00ee02cc3ce873d1cae1e6c1e58079000a15ec65e8c49128e3c540c086028167086c166825b016601b203bc0790eba01da059c079000a331426c8d0d016610a43da44d994ea22521cfc1230249086e03682cd0892096c03c823304221084214821b08921e7439e832d09b1086e30d8d0f11ba193410d42cd84b601e41cf83cb000a0b342bd82b28797066410e83ca873f01e40028ed50c690b3600282879daa344212dc079000a3c5412d40b386aa02ca12dc2cd00da0a1c224825b0aca180c3538355073e332c31888ff0e36258a353cd1d199210a420486310e89180e2248cdd19b610a41aa89b68acb0b340368287089217842b28e7d112a06040c38601861a3c2a2b2cccb085216942c883b90ed90b36036828704b601e400282cd0aca08422cfc3551546138638b871b1cd60f0e56f8ab08423112410842cd8eae29a419684d90dd10ace76a8cde84b701e40028f1500da0a1c12d844905660b341aa86db073f10a44db42cd8892332468e842908121cf472b81e112c63bc45b442b380da0a1c22482b30852102439e8e5712c60b3444a80df14050b36036828704b621f2159c06d050e096c00588fe850f01e447b81fa84b71124000823305660bf20fdc00d17c50666317800b00f207ec036844b07860e7c37b86c50dde066412d828719be1a2446687170e820b320ccc57b03322d94177c8a119890a1e143857b03322d9468680df1989096e03686f7001a00042cf810f17a106ee4ae884b02fe29040de81ba83f7002c0068079000201b412d83550baa3aa437b849f0d8a1bbc0fd8ec4859b337c3ca8cdc83f700142428bd107aa07ec78a8b4284b70f0c036800b001a02641cf86f70d8a1bbc12d82870332220c11a82130432222c166815702fe2d02166c06d01320f0c1cf86f70d8a1bbc12d82870332002c44182350426086473e888a833308c40b28199042d0a1e04c8cdb090a39f465e425b80da026427083c30dee1e34377844b00f2002c30d81950b3e220c11a8e410bd617a410982cd0546096c14386fd0df63d5437a82230c0a180439e80cd819a0bba036c00d00da2f62215c44b046a0cb437b8ea909121bbc38b8e411d72038405443c391ee01e210dc5dd0bae08642fe82131e9617a203cc07904360f0c35342118856102439e87451c861bc41088ae08787086c678821b0786112c002800b0dee)) (q (ReplayFast.packedGroup 6 0x22a084c0ad000d01f602b826700fa00d423c8475021111e61928a5480fb015c0a18147028212040848325090a2064581801d003e223c03e80d5015a0324452855b0ae629f203ec1470282050c2428819003a12041338479015a034c2a0808b040205b403e4479864a015c1f084830836106441e85b31d9629fc23c448587c2099c089853909d6034c056841889033c0c19d83510c0e2c0a082c143028e0504082853b0226206444e83fd066a0422082c1051e06042653b8a6b08522a02082c143028e0504418889d01160c2c088405784ce050c0a08057020a0bfc24287d10902001c05680c902120afc40f824a8903050c0a0814710320c2c018848101160aec15f84030b19121608282c11255041609f88f5020a120408c811109ee00d477c85dc8903050c0a38141103200740ab4105827e23d41338143028e050414782a108160b8408288190fa2007406a8ad502a904160888a57006a041223cc1430282227c581889d114a226445483290bc62be2147c1bd03bb062c0aa41098002176c2d785ab012e093412581dd051e06ca02bc4790b72099c29382fb05ee050c0a0800f090602b406980c90a72042400e80571606223c452855b0c1a1e5c366817880af25f402b8112821311e42408483015a00040a181470282206401481090eea06ba241c83d0286050424183fd076e13d427987d101aa133410785868907050c0a381410f7a206400384f5087512061338351003e008c1fc8b03019e13d4056883d076d11e61338475863e3c0c19d8351003e008c58180cf09ea02b4003843b806a044a212c2c105420814212443381d610ae15c8ed2884b081c01240a38ce6028a211c2c10221104615e8118856310cc158440b84c61042204c5a9108d0fbe0ec898687bf1e1c7218e57089208cc4f28aa287bb07a450440b9806202e4003427d83c609f21e7c039035d0f2e01a85e701f90eee6608adb198d0e4e49384ca86e309b405e4327891a0d2a161c17b05850b5637287b8841f083c04542c3837a0552158c5af08390a9610986e91cae0132101c2e104060a82130c4990c2109561eb859084a71694128c5890b0a0b0c2778652845f139c24585090639087e10f8f0284430ffc2c2421f867623c420e41f78d8a1bbc24241f18a0a0b520e9c66104c1049618882508247088419d40db8062048a066c579043d02be2bc85c4814b00dc2624071806e147a02bc035015d014e038844b014a033402b83550d1217bc2ea8ea90e221c5438b8425084610ac25184a70eb21a1475c8e6b001a1a74005822b045e014c21080db1876069c61e40db82de05c4450817302f62d3c50a8baf0ac6079c2fe8a3e819b0294038844b019a0d543448ea90dee1c5c25386ef1d72095434e40a580e2112c036805706aa1a242f785d51d521c4438a8717084a108c21584a30eb21a1475c8e6b001a1a74005822f0c6a2eec029cafb0896047402980a504a60eec0fb869f0aba199c3aa405781b600345ef4053889604740298057014a07c40fb8f6307de1572066c0cd00e30a94092876501b6074c19380d9064201b4003807100750a963b2812501b60c9c45083cd0696285c12ec3ff0b2104960e987650642003406d806d000e0a94092825d17f217645ff425d81b21d94190806d000e074c01d800d0462222422182b106e209fc12e8217187e1bbc78a874307ba30ea1b8c76503a60c840068c1b1e2a305c4668ed51831049606d800d0eca074c190806d000e0a940198125177a0474090844309fe302478a8c05119a3b5460341258eca0c840368007006600340e982310242110c1588125023a14940548c1b1dc23c5439e8c170852102a092c321177e2f2c13f8f15042e2f24377842902490a966018c15046209fc10b86e91dc2097461c81210066110c2f28bc683a71d94190800b001a02640368371000e2ce4018817f1de205bc0ee81d304a20a94125836f01a50dc60068bd106a708c4198c1c3065b0564345815485e30a0c2bb8e6c856f27142c9427d83ae0a8213cc5310991097e15b829684ab08c466242238afe18e20c4c64d0c6d048e0ef812309c60cc2090c3cd069d036e005800d1672037c2a980db019b21f4005844b04621bdc36286ef02ca058c10b821303de09e412b81790d9e1b247aa8ee5044618142ea873d06a6033206dc099080a048406d800d001609540c489ff1129095600582f101b503861918f1481b7048406d825501c10966190847884ab0c840068099049a3c545f1844d046a0ac4604806d001a002c1908f15089a08d415884b509021e74197832d1a260dc45a340e1880a026423a824d1a0e113411a87ed05623c5468440db8242154c1c9842901b6003400580e104be113411a88c3081209f413c827f0e7a1d147708e430f0e1bc405380a30426096412a8cbc84bf10a412f83cb0e8a1bc41e782311b8236642bd8840879f085c13f8cde879710a433e840909062ec212fcccd0462337c13f82170dde04963a1840a81c310a42a9806d01c2049422682351186102413e82790e7a1d147708e430f0e1bc405380a30426096410c825502ae064459e42558bd617a44fa81630cc207bc382825e824b30f433e87450de2095410c8125042509560ab819116890386190825481b70e4c21481210132093400680db1866230c13f84811b1d036e00684050132) (ReplayFast.packedGroup 6 0xb8c15e813f04c60a840778145028e109401281ff01e5019e07889d300420b8c089806701d20444096824681d3019c07880ef0042007c0a28147057203a43dd80f300c6001a074c0f101de0084084801e80cf03c4077802105c6007c0ca8145028e019c18582b90ea603cc0458533027603a407a40678042044c07880ef05c6007c0a2813f01d60444150806181d20184033820103fe0092089c0f101de008400f8311061209942d1811301d703ac0884113804a042602f8059028a03d6030806780ce001a079c80d1016065c40840f181de0084171813f03ea1092077c02105c604fc13380b1048e03bc16082a1030607f408240ef804203bc17182670162274c12340ef8b4206e2076c3fb076d034e07881388147017c082407d816214c41d240678f86065c3e240618f8e001a02bc5130b2d00860a38141028a008440487c100c207d403388670582081c337886d10f6015c0ab80ef10ea18b411489a31511015e0a28141004207d40a3880900ce219c103813f058221ec337886d00ae1f04030817302fe03bc43a862d00fa24b456a407d845609345698ac101462a7a033c141028a00843e08061003e06544b380ed10da01f400c892d0ee9015e17084d08043008400e8157004200741338061057a10442d0853b01a604fc0aa84cd038e0b6c443402187c2099c030801f028e050441980571046019c16082b9058a0af441480f3092e034c0a081470f7a0654496802081e705040a38825106e1ef406c852105e620c42e080ef106a189c07a858f0c8d03be07980ef000d03d6290851b0c4e101c256406785c204fc08c897d04060a8427b81fd0b19015e1f0826700c2007c0a3814101ea046429c80d3015a015c415802300cd015e08c84f112fa0d4419a805681eb0b0415c8821032e20a202bc141028e20cc08c8a5709e220c420c805680cf05040a383e110661ef413380d90a420bcc28d80ed019e20a4056819701ea208407982c1106a046427884f7106220dc2038627095a1d343d1864880c3019c030813504ce05040888113058214e43ea810901a504d603081450282108c433406180c20af4088406180c2044a07ac147028204d2030c53900c2099c03381470282034c05680f5026b1ef400340f5836a04d206dc7dd000d02263ec800680c3019c00f8145028e050440487a110da065c4348061022613d44388113074205040a2887309d60e6443a838514e5019e044801f028a051c0a080f500ce202402d8869032e1e84436406781ea06d4033801d01b60442033c1470282019c303882c80cf05040a3808901ea007c08882b91052065c4118067105e00cc1f08113106613c42758831090a20d42038385162503d60a3814101ea108c41040f5884605140a08867003a0552044c0f5011104d600e815281eb0444089830b0a76022a044c089028e05041f08111022620cc15c82c5057a13c42758829106e20944188485106a170420386271652268c59140db857a054a044c145028e050440480890582133429d8f1e8113051c0a081451012007c0ca8867011221b40cb886905c2080452081ec8113007c0ca842a80fb065c43440218032054a00fca63003e01f401a803101b603d40a08145028e20241078021011214ec1fe8f1f05820b142c64021828205140a38809041e00842278a4706163c7c27a84f70b1903d606d8a6300fa00c401a82e3027603c6297811281b7298c03e8031006a007c0a28143028e0504427880705c604ec10785330a26023604582010b2d01f600f807d05c6298c04681b3036207140fe813f0542099413480db004a017c266853b0231036e0fe81450286051c403805f089e036a046ca6300fa023407585ec811b01f41718a63011a07140d2801f05f60bb428d814502861efc42a80f1026a012c14d861b10ca1b8c32d40f18286051403e801f0f7e03d206dc143028a218c42888590ab602ec107808110be15d442e834907d50236531807d05c6007c0a28143035e036c078805f011a1efc09a80f581ea001a09ac2e31ede04d2046c05f05c603ac3378135027609a413280b70a66023403f8a3b000d03c600f852105f60bcc0a28143027e051c403880b01d60ae4337840b04d2203c40a81b70dbe1eac156881709ee3c7a06dc1450286051c10081d5100e03ac09d852f1d6d01f600f8a63028a051c0a0880900fa036c0a2801f0286050442782b914c604fc337840b04d221ac43b80f10386219a078c1450286050442782b90f82148417d82f3036e1b7c3d582ad10f213dc078407d828a050400f813f14c6050c4278147101206a403e826312bd06a617082db0365007e00f8a62820b05b412340db840e08040d7407d836606c410082c10541007e133801f05c606e40588531027a091c06d824a803f0f8413381430282003c00f849701a602b403e801d020a1f44581888f01aa001c0d583cb0352164c107c403041d0fae19f8b088357050c0a0889f0a4e081c266808103550f2e0a18141113e149c0d6820100c2022c0d5c89b08060cfc451855907d50416278811302320ae41e5407d8286051c0a087bd1032001c278843a80af051c0a084f509d620b441a8329080e2bb200fc143028e050402b807d106222743ee801f035600d40188485020906ae1338007015a034c29c85410226046407682ff06160b040d5824703be))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c1d4833681770ebc19d40b380663a2a051c155066e16042b840a1806607ca047c449138d00f605f802d84ce035a00bc369090d004e47e84c100023b12008c0110146023c0a7814d06f206440164011811e005c2a28537029e05340088a270012280c3d980b3007a004c23b403d81660024501814d011e053c3d98a6f0176028401e845100262a1201ec0091406212c00b8313060a00f2059c0091406212c0a6808f029e1ecc53780bb002e151429b8313060a29e4238844b014200f6123814f0296230401e883a814302ec0a7814902960534050863b007a204a009c5b31d9a023a008c0e700222c545014011829205340598011002621ba073ca27017615140a781490296152400480eb01d20dfc4258a6701ce2982074c08f029e053407440eb802e0c4c1828789048d03a63d98a0281cf08c4449803d104d034e0b98e62819f00cc505408f811e0034536408f811e28da05dc01714b102ce0a78149029a20ac00a88088163070c0aa401794ce028c1898017012605340a480bd060a02fc232884b049102b635a86e881570ebc19b408d8b6a1c3a00bc017011a00140488104811b005c0a4814d017a091411580bf088603ac53080cf0145005e05580eb067a151429b8149029a11bc07a80c3045603cc0008091011a29e40368a790a7e151421f8537015a085c13b8a6d002e3b9c19d40ad861a0c1437787430162127c00b829703c20ada046c0eb067a03d404680f3012202cc073408d81d60cf407a80f301220c34182808d002e043414b408d81d60cf40a681490a8a14dc23780c301e60244000822b01ea02ac04c849f011a02ec13b81b302ce02b2046c30d062614fc2a2843f0c2a0cf40a7814902961524182814d052e03a41bd8027011a034c480898f131a231c41f8993110214141f184df022d034e069806d154e09fc56340e98a7e151421f833d0a923c0c425837e81a72aac13f8ace8177085c377874314f202c62068449150902ae075833d01fe024407980ff0b56024405d80b101d21c3c05540bb8292053407f8091017a02fc2f8844304562ae4075833d01de2aec0698a19021202ea077c149029a024405e80bf088608ac07880ee82130c7c76a41059daa039a07fc0e701d60cf43ae80f301ce08e407385ad0a6e14fc264818881eb151429b831302920c140a6846f0492030a079c5450a6e05240a6846f017d03c60018ed481df05240a580fd107203fa075ca7914de03ac291884b014503ae0a7814d00da29b43d980a38146280a074c0e7006a02c6073814902960c3418280b1053200dc07e40e78a6e0aba069c149029a02f405f822b048a110c2368abb160a033e0a7814d004a009c0b9835107cd02ee582800f0a8a15241be8aef06ae0f9c0b981750ae62c7a046c0bb011a2ba205dc08d15e60d6450640b593be39144f940b18a6e0c3429f83050532131c00b40ad86261802055c5370292052c29f80ff01fa0a5426340a38012289a047c00d144d02365418a1d06ae2c2a043c7430e561892040c205032501f6276843e809f013c0b882e50541019e019807280c30cec1bd405f8416023a02ec1510bb9016624584ef0639015e17180c1026d00861f883b709e6161a00fc3230d8d007600f826700420b8c0588247003e008405882e300ae099c02c801d0145016600f80210162099c0bf80ce8043050c0108141003e051c40c801d111e015c58187d10a56149c17d82f7001e017c02c85e100c2251c033889b00ba001c056824c80c30d7c4ab872280b301643d4814102860084007801f00ae2c0c0a38819003a223c03088a30fa2099c29585270a420bdc17980811136017400380ad1596227403e83610652226406488a50afa229c2dd864a80fb02b437f879900f9020602c87370042050c0a0801f00ae2c0c025852b0a36019c1e040598282050c010800f003e015c58181471032007444780811136016445440818d96050c0a087d1028e206417d82f700ba001c056805f02ee02040ad85e10499017e3e885530ab6017a040cef30286050429382f700fb182c06488a480b31c7c77980210286050400f81471032007444780571606012c133852b0a4e0bdc176851b001e01f42f0865d0f6e1ce41e0833f113e01642f8860b114901f6033835f0aa6156c452849d1da1019e133833f113e02d40554057803e00840a181470282003c02b881916060074107888f114601862ac80610d961de4475406185f60bdc0bc405f914a127438140598aa6156c45285f10db9015e00f82e3016201f409e401f804205140a18141109e0b8c02c801f027a14cc2898143028a051c403820f0119007e0108059028605140a0884f0176217c1718147100e1efc05b8007003e214c103808b0102113c29983fd10ba0d2442c813b10b60cfc01b80fb15fe0e14430401f828a050c01087bf0282213c05b801f00b2001c0a3880700be1004107808b040221540cb885700ae03e202fc145028600843df8141109e02dc00f8059000e051c40381950056082c00c8855032e215c07c8533011501660a181450042051c4038141109e1efc02c8f6f03ea050c0a280210282213c1718147100e017c123817f0209008601082e300c202dc07380d280c303bc01082e3003e06540a2813f00ce098c15e82a1086603a4103808700c204ec2978f1e81d3007c0ca80210866) (q (ReplayFast.packedGroup 6 0x1a6c039813309950f9e224879a84030d540fc405b8cda03a2012c02b004a016c100844e87cb15e42bb8c1087c7112435b43d78af208cc22343cb823a05da09bc037012a04da17ec44905f909ae22580a882db09ac0b643c9800204d21e0c36508a60d321dfc6c1149d0ede1e880ea86930d9439843138626386c2558e148627129c2548e188617345c04a8cb685cb15e42bd8e2683db08c40f642e1895e03aa16fc5ff1e1e1e4a16ec0010181060e1718f2282f3060c0bc8c0b0506306a0d8c0eb087a0ecc0d842c7959a0da4500830b06950a5e2dc83c8849714bc12542798aee248a13ac577132d08161028158848f0c8c0d342218b5622ca107c3d9069508262748312840f04e40034205867610542c541ed846a36c20e8c001021d06fe0048bd083670fd42cc41b18b4e16120a0c1b3028236e42258dc6828311342288db682570dd41d9833681930b740f6829680bb12fc07540299e2a0f040d885ad0c9a175c1918321063e0c941df805d025618e406484430282081410380290671057629c8541076d050613785ad027e06242fd86170a7209e2095c34907f20882064c5ad0c9a0f042eb826f036206fc1df80c905be097a064c05d0b5a19341e085d704de06c41df82bb0b72186c0a883cb0b0a0824074813f02da0b1c0a086d104ea032401485e10132083c025815d05ca04ac40287f5048e1fe2095c5070256195a0aec7fd0fd61f743f487e70a0e05740f781d0828300142d6864d0bae16e405e82e102810f2e192831f06460624194c4e9099214cc1db42e58fba1f8c3ed87d9048f11fc19482e482831f7c3fb87ff0ff61fcc40081410a0e198c123405d8b4a16b432681b1063e0c8c2c2805d0ae20fe41e541bf857606fc07482910c710f2e4718188877f19342d685d7078209bc0d88639052604621bdc4e90a1203aa170c3250642123c57e818883633c5432685ad0bae0f041378155064a000c166864d0b0e16b410681b1044e18e40c480f305c10d2624c837a85cb13742168f390c850b8614b82e105ba1662170c4e90a163b9a16cc4bb01d509ce1bb8f03092e009a11ec241047a03a2121c4c1072d074e1d780ab09260cea0a7c5b3083d049e14880e8820f06441bc80a281b70d9c0a7409d806a001a044c2e51121010e1cb839b006e132a00ec3cb04e60afc1378043020e17441eb80dd0c32123c24c857d0afe055423d85310a72178430d83250a9e0c84191820d01d2047c16382e105b60d2412182e30b3218fc0c9807b0992007402580d90112027440085030fc9027628c851503a614043ef4089800a000c16c8089013a1fec06d87fd024e1f32044c00500061fcc04487f5024e1f2204ec4db063e0f9419483e310021f943e7809d152a0efa1f1c6611ddd0b663fb87cb0fb61fe4093c09d05b213e409343e1838a325a123c3e509b6091a1ebc26f0ba2184a13ac49d04ea185a139c3d71daa09ca1ebc043079715fc0ac43c999d233b42148ce284e709cc30985c70aa109ce13782730afe054a16cc2d90cb10ea61d480ea878f09845628610878316b423941898b5a06221d2c39702860d3a050c0a10066048c1e386d28733117421880ea80cb01944e8438590922e321bec45b08d603aa0a7c34d0696053c185437389120d444f38a06829315dc0a441ab87ae06aa1b0c26d04e2055a1afc577077a05221a2c4490f160d143b685bf1d010d261208912854b08d415243478af20a044b6433f8bfe114411a862882ef08dc0bb418d831a055219cc84916c200245eb433582da056218ec3bd0ce20cea03dc5411dd901a6286831d099601ec019806909d20e6a18ec50d1d490c6e24d84970a8214e478183b6827f0ad409f43138a160fc4075430d89321852185c50f01fd0c161b3846106990bee50080ea83db0bfc18581ec85ef200c4218e4085eb04742258ad085e717fc782410d879a0432176c03505ab070c05881b1836206bc0ac897303fe05b2162c34b069e0d9423480ea857305140d742b7875e3562157c0f1075e033a156c0dd0bf1044e1a5834d07e2044a150ca6502b10a66259825d84ba03aa0eac06b03aa01ca13ec5771a1109a62bb8e0284cb0ad432a424b891a0da451e8477012612c42da8a3083fb12341a381fc83a3197416a81d082f32fbc0bc8bf6848f11fc194875a845f143409d421f87f203aa0b6c2b505ba03a202ac16d02de055c0aa82e100a9085e01a810e841716942c840f18da62b6407880aa840710bc07541fd87e60dfa0fccf37154507ce0b28e451d9d07561fb805e834729440d141c787e603aa0e2c2310466328a0dcccf31a06326c6728053195d06de2878598836734dc6a084491a7506ae1e480ea80af015c09d41a9876a0cea0cbc57b1cdd060e0bc8c2704fe2fda0bcc28505022fc2016c0bf018a125c016417782ca3aec0544175827220f20a7c3f106e60cda0a6c5af086a00420a5c48b08dd05262528e50828f360c1408d768023106c008821e80ab004402a4145802209f202cc01100b1050e008822e827f0044205404f8022013a09ec011112904e600888f4826f004417a413580220c6a091c01115b9046600881c6822f0044091411380220ce2088c01103f1043600889b8820b004434140ff80221a0207ac011097103ce008867a81e3004433a40ef8022152a075c011063903a600882a081cf) (ReplayFast.packedGroup 6 0x1206240813d00aa044c0bb817306a2120c15184791771120e2bd83cd19c112065c5847f8012302223ec11d0aee0efc09e8055022605dc0b98351054611ee5b6847980122f8a151c2a316d20bcc5b542a380122f841518bde88ef2e240048c0687e32dd40048bec877f2f440048b5a823b04741c088a1199d0e064248cfe823b0ce408e88a106f736c40068c06823b08d408e832106f621f46b38095000e00d43a48d8c86f705fc0928ef11cf605ba1a9c3f1062f002c67e42e98012002c5eb411d823a0a0c2558554854708d418b40d188c61dec0684081870615dc174835318f1015e63a8237077d008e0ab808102b100860108057093602c40118380804300d44e281c3004226fa12bc1c3010a0b1c06d837b02a9073e1518257039d0f062bd85771bc904ee2bb8dfe81df15dc70240d18daa121c0498463002e0f04077805701a204ec06b44758af615dc6cd44738772068a238c57b0aee37621e6c1c303c21e4410b83cc88df1bbc36c82811265045e2178116864f10bc19343e180da0f82235c3af04a100460498010880f21242034399885e0e62234c3af0b15119e192888485b30c840d342678aee22c20b6c1ff02d9068e2bc81a281df118c00b83c105b2099c2898a4d01dd116e14c876281730c8405c44599c2a354c1bb8e12889f15ec1fcc4a707f1111e0178ee2887b340c0228cf6839f24e40e7443b9daa383a219c02f1df90fd61fa807e813b02745e944319daa2ea2216c3a917c5104618f88c487cf3cdc1f343f58ba600a205dced51a3100462da812b0192004421780ba87171c644ee41b38366164a180ccd3002e3352121c1450e0203a200ec22b02ca072c2c9859907ea00741ed850b1089066e0e6838b0335004e009824308aa117c208413b860204ea1cdc4bd073510ae3a2871b05c30b843a3442586a22b920f2c431073506be01881e5035d02ee04980ba884710d4502441f88a224fa20dc2810e92256c72a44198b4a161a20bc6f30a9904860908176882b34bc695893f1a59102e6c285ff1b0d0fe61fc8e8c88130c7c0d342cf894a0b3c1fcc4211cd20cea197c279065e0b3a1fbc27913ae0b3a0bbc177038d0f860228d76879b3a4c1328158879702f44ce80c08227044c19b43c981be21221b9c7190e860dca1dbc369069a280423380fe87631dc4551421189c208421a7c44906b21dc44ee421184220b864f48aa2805b143401641c785c228ac1e08209069d05de230845d08a610d40e3817701d50dde2318888856312c4158436d81d606ac1b6834a826b0ddc09a435b88c6024c20c408386b20d6c61440278106009a1d6c2db018907160e287a707c10eae205800d02f10ea6119877e874b09fc44b405780ae02fa07dc2e301f608ba024c04901c50e760e1820486c717d438e85fa84cf118c049803c81a3035c068826706c50e6e1cb83c5076d0e561ff80aa87270a0c10a4375866e0cec450813d09260dfa1b1c0931d450cce2978531087d0c9e21882b701d60e740868001083d00f601e80c485b3025419383f906660d9416c8418840713b4101432789d213b420c42e1886a16bc20b421f82b225cc59741c78b5e1ebc2798a2a82ef0d8c781413586ea03aa08bc1170862090c0e3833682430d9c5294117875a0ea2086c5090a1e0e5a07ac06513d20bca073c435005103261da8a4c817716d407580f508be107a057c3cd01ce0d3c22c84690696188c1ff80eb088604d401b810d043e03241d883a5017602bc1cd8cd2815f032410f80e7026a0f341a7845908d20d2c31183ff01d60ec41d280bb088600dc086800d0b7a2f4c0578bce81cf0f2441e81770f5a0b8407383930242050c08b42e1821a05dc66942a9909232620bbc21f01920f3415482e1064e3b141cb80370696048424683f908860e4c1ca83f708220e0423381b703960eac7168d81190a04740bb88a11b650eae0578cac872b35740578d2887270f341d78396864f048419382e1043e101406483cd088611f41ca839302520e6e65680af0b790e4e193821f080a0324284839306710dee2048a9685c30b84193c03702690b8633483cd0192087c09084430df202be3d8873f1ca616640e580ae84bb13b421e421f843e0974315421f84ba087a15bc4b705c1087e1e6821f072e032409085090086139c19d8cf6843f0c9c1e683b1056e0d3c22c821e864f0484154825d07360ebc1e683ab07ee0264221832708220dec23388e71d8a377401b834b079622841c04327879a0c9a1cdc25d01920f34154892f07360e5c01b849f0242142402184e7017635fc63e8e2b1bba04742bc828501ca1aa436b81a284bb0f341a58121091a11742088397095e0972208c3b1075603aa205c51d08160a141408d7288173b7c6b74407969a00245e143f190922e82064c3cd01920fc4524833888072f740068cf685331da42ff893681930f341a58121091a043403882a905320e5c1fc83b1075e03ac1c08255036e15f431e88a101910a661e6834b0242123425e82988797356463e8e291afe36ac51683ca831b0634074421f86960d3c234821e880330340048b8c87ef0f3410543f1879a27e21f5c17b02fa03a2050c033075e074c56c833b124e028421f431785e62a1c49f407d9e0601f419b431386260c5c6bb84a50e410d1e0aa8157036a08641a341338066033c05983d509d2))) (q (q (ReplayFast.packedGroup 6 0x8402980b9004e2554103c57b19a1068e21d8e10804f009c029c0210642014c13d83d9041e222405c835108861e7439e81a312aa15ec0068197182a045476a8c17053230620d1c79d0e7a09ec19089550af60f046ef81151daa378414c8de280a7008400b8321023a014c2bd8cd880a70c8408e89ad00a5047609c80d480a7005c66c402181b20c840108053023a01b400381ef03463b544aa857719e1068e10c827b12aa15dc0d18207085219f4006873b0ebe30944e88c20840f003461141a3822a33c208ec05300420c844aa811d0aee3b54708411d8042383c190805318e222846ce827b1c16129c06c801712aa0a9c2bb8dcd1c22081c78a81ef1c1a086414b865e80a70084013c01719d1008613d80d9002e0c8410581a3008a014c003802706de3b544aa85770efa0db429d803b194a1a5c175846d0041009e06c8321002e068c022800703de086410588a1043a0964013811d016205cc253833104660894214867d1d221cf413b8e4305f23a4a112c00d1881047606c8321002e011401d8006804f005c06c8321008a001c0f7829d0432129c08a8225044e172c08e8145135e3a4c1d082770b3208541dc80270ddd04762bd80d90239096610c84a704f6096414f8429001a301c32f8c02853f003460242598aee09620d1c8a10416068c1908ed5053e15dc67f429f92aa082a0d1c1a312aa15ec67e82330662334a130c6f1078508de11983308347129c13d80d9002e0c846d68db112aa15ec2bb8d8d1b66081c78a81ef1b5e08640d1420b839e005c31541ef82b2070c01d41cf802e33da0d1c3bb0cbd009e3958388802f005c1bb80170f02009a0cbc3e51835048605782e4804f005c05c8026809708d459688cf05a5009e00b802707b2082a013c017004e012c6a28eb3166a35542028017067a02bc22c857b07b20484693404b802e2cd402540d18af615e470c404b804e02bc00b83d900963acc0688d7b1c2e065c70e40d181a2005c1ec80af004e012c75981a3039e38642bc80a8839f034400b83d9015e009c0258eb3034615ec054c3d90151068e6b28da11b4e065e2bd81218d1e0a1433b81a281531a3c56f85170b31012e01380171112110c05780d10642362c6e98dd71b9e08dc7598471127e22146ea402780963acc0e781210152009c00b8889088602bc1ec81971ac6294418041978466065c3a48d60832f15ec0f740a9802e2cd4759804b015e02a40cb81a98af615e471f4197815204841188eb304c2012a054c1210096005c05783d9032e15ec054827f1961065e02581211d66073c00b8889088608c473f8749127a09fc2054121802e2cd475981cf0096005c107835107b203440d480af002e22240cb8d6b1b9637042bc837b140211bc1cc872b02420cea0cbc3a5015e08d47208197085d0986736874904fe36220f7c2331cfe09fc20a41a9815e350469e8d391a7e15ec22d404b802e2cd402540a98462294473c404b802e222422180af01a23acc0e781ef0096351c6a58d4d1a920b24119893e8097034405780171112110c1268eb3039e07bc107826108ba114c0258a01073206a4075404b8462012c6b88e0505e237d2025ca630886012c054829f027704ec6f8429f84620a7c5318443009602a413485ff075625aa134c2691be507be6c88d971a6236546cc847507d1073e1908884815308c473f893d0d46153459687630cca1a6472180a902ca0b2c0f781ce84af08c43a441f3865a06d40f941218742099a08ec11d1979034600b83d903d61662013cb35002f02bc013840f01a2005c64e4027802e103c0138d11081e3acc0908353079a095a1a9c01719ce103c75982c7002e0d4c11a8422885f36443a48dc2884739b4689828119ad106e4248cf4881f005c322801719e90d4e1a98579081d0f5e7038e2707ae376a207cbb306b7002461f4353971e0024608430591420ce2180c579081d0a8e2bc841a838f376c0068c10802f3acc2ab801681f7212415140278b66118418281c706920d8a00bc02701f60c0400b848e869b23540da832c8603009c1c180d1080e03ee013838301a203ec0bb834d19c605dc1a683210126001c18080350b7a15dc656881d19f90c060bb834d067a0f042de853506010d36006834c823b32a466f811d19c10d365ea83210126001c1a68035179e2f9408e8be2869b2f945f183d717a505de0bb88a1198105de00688a117a103ee19080270126001c2318177027a0d344e58a1f09361af41ad80fb017d05de19080270126001c02b8353070215dc0bb847d04660f5c2008035085e0a8e241800917e505de55b88aa81031a8c2a18b2c80af21246604027804e310c21182c70846009c0bb808101b60a8c63b805716950a8e04087ee82ef108c0138c4718b2312c089835100aa05cc09e8177090215dc1514423804e108c4508c4701021fbc5e0800d18e1123e3bb8c4c8847009c203411d8aee2072013c423023a009c2e6442f850612ac7398e790aaa1bbc028872b0e25108e08e836996ae00245e6412984660cb208ec48f023a1254013c42306d22814094842f004e0ff40458a8f0316393224ac62f19c5123e08e848b9d922d7a244c84908f9121e5be800917f511f65ca80091839047608e847d04620cb43f7857b03863382242c00917c9120e5bc800d167511f62bb87ee823b0474163811d08fa) (ReplayFast.packedGroup 6 0x99e6798081823e1d9400680810af607cc3228bdf06463b545f1859f0c5604dc2608bcf01661a9424741f384ce047a040c00d0eca047c13380810aae10b40f940818c562f7c2cf8af501020b5c5f14267809209760c8825d155903760aa85b10c7217dc06e8a4684bb0fd40a7421b858203f20e6c25d0599047e0e6811f0b7a15e4140821d03e7123c59a89ad179d073608f800d0b7a15e4140821d091e2cd46568abd0aae33f208fc11f17ae18ac2de806d0af20a0410e848f065e18d4322411f801a16f42bc828119ee079410e819d0b9a123c0e58133023e33d20a7c191155a24d4114826f00fd0126245814f16ba01247598049029e0ce45b3821b16c607340578b64839b086c5b1857b13b62d641338b5703e6072c0e68a931691099e18f892d16920ea4084847a84370c7c1a64049829e2d740a7821b16722dbc2bc828103ca0ddc10e83690d561cac5a48b3503462d645b284ab0092099a10dc14f06720c7c5b38b6f0af20a040f28377043a06741b4872b0e862d240e5892d02662d6410d8b6486ef15e4237437380122f720a7c48b06e602bc0a74373829e0cb419c837300122f6c1538bba86e7005c190800917b62f742bd89db179e1fbc4968368829f053c245436f875e074c055833b087e14ec327837f0b4a3a1a1b6c2a718b1053e0a78339063e00245ec8ed508f208447598bdc86a73b546514327854e312a0d4cc5b054e344a0a7c48b03520cb2022c3d5019e02cc0a7804483530ce419381a903e30ebc0e9825301560cec1bf839504a106a619c8327063e00245f08a2917b206a45f28bdb054e07945dd8369125a2f3c0f88abd17ba155c23d4327864e0454193848b06a60cb21b5c091003d0d8e1da843906750d4e19c80af001206a400b832117ca2f745ed828103ca276c10e8369179e24b45dd434d84220d2676a847a86570dcc0fb432789160c9c1958338865b00245e9432b81ce00245ec8bdd0422102423d432780122f4c19c831f17ca15e414081e5043a0da45dd892d08122f3c55e847884bb057412e43158af215ec68941a98af206a2180cce10aee335a172c3c105ca376a17ec8ed1a8d0bee2d984650bf50be61de8e4706560c5200cc01905e316c448941b38b6206cc2cc807b07b6143c1b141f1894e2104546827f0f3a0e44355872b033a03942228427117207c41c6426184c20bf2177cdeb0af638ca175c68f0ece098464442df84fe0d320c6c11903190b2e13387a507250b262c9859907f60f6a162c3490efa0bea0d5ca010356287c74c42218e561d0c49289d71329079614080b882bf11244a740d382b2055c0da80d281fb024407e414f8a82053a013c1e5004d05261c1815e80430e0c010411f8af21a3c0a4867708e500761de8383067a0e3c38487250886390c77b811f0442007215bc57702ed0a7e1de8e5080c3005c0304253875e094a04dc57701350a5e2a68451071509ee43f807c8107020c615419787ca065c0d4c57b187d03be0d480ef1be902b622880ad1c8105de1de8176826b0e6c09a406182560182103c20719cd09a6678857919a107961c1857b04d1018605581d3075e018415b81e484f300dc078425384a60cea13acc270af2302a04dc3bd082e026c728425986b2388212bcc3d1daa30fa127c0af0069089621e806d19e506ae0d582c4814b0ebc052412d82e6109207ec12d01f9019e033863484370dac25389d8830716b4326863881ef112c2a689cd0e32108440d8f0280cf07ac49d80b307aa019c07b888d0305034623880d11b9d083e1ac89ee841700245f442098a76150421f4033899600cc29983d31d2d04860498120839f040c19d4045808a1a6a0e3c4351456278c12741a3864a024c7a9419588aa03aa01ec5310a1e144c01e40dd8c9a03720bbc27508420c720a7c3fd041214f2090c465029d045e1d785b50d220c9c2998116810f11241d78086815300dc208409f80020284078409d875e28aa043c0ab06760d44210809f0685016e0a2805a808b3a2429e4035808a339c010c2c702be01140108017006a021c0368ce8810f048438680171c1215ec19082a70a9a31c4054809d010d048600b8ce300da0f841768dd0806b057c02280210642001c01a8121041600bc00682a71781048619080071ae600bc1538c70806b00840228321000e048401a820a82bf01144508cbe806b00d466841219ae600d46e6409d894a068a022c2c7013a005c022809d0c8a008404e8cb10642001c017817702be09ec7108c7b032a389476a8e27024214d20cac195064208cc1eb821b04c23c5436187730f1e388c7358a1305bd057e00b815f008b011467a4177813a0bba0afc321000e00d40e3409d858e02740af81770642005c0228007054e073c017848e84170084334409d82be073c1908017008a003404e41cf804219a40afc1770416057c1078321039e16f412b892d0449095e12b8c98844b0a042bd81491cfe0a9c1dc8697190508760e6819c82bf057c13d8cf882bf083c105817706423b540af41f3846207ca0afc57b06420a9c3f78e710ec639ac3b58e430ed2057c641892d1ab5057e190823315c208640ab817302be072c10e892d022a0b7c640421d95263172107c20b05da334a105c0211959014e1d1827880430b1c029802119e902e6118834c80a7008432240279be615e471e4021858e)) (q (ReplayFast.packedGroup 6 0x440ad81c3006a005c071808500460552010c02102ea004201fc28f079e0d044b083348043008406480211a0a343c6768011063e00fc68b82111a42047476a8c57056e348a01fcd0f19da004404282ed1d66086465b839d007e348a010c02100fa02d40c884050022070c16a82ed12e605640188229091e0afc15a835f135e16f4194863c80fb008403e8d0119ca0c7c00881c305da32bc1fc8129017209f203ec021080a054c03e8ce7063e004414781c3027204ac05882ed023a0cc410f808b045608c40d68273193a09ec1e5407d8022035418f840500220a3c0e18139010a041c09580b105da0474198821f12e605cc045822b046206b4114827303960afc03e81610b0e0d4443f86bf0b360f2c3ac85611941035618f82ed023a32ac62584a706be0ef4756818719e1008601080b51a06339400881c31d9a16cc0948d068043008406a41918c8a33d206ac495080600442ab80d5038604a40068cfc81ab004411b8be2817707ec67e4021802200846858ce70386155c0948d1080430084008831f038602c410f8173035a072c75e85770022070c09480d50176346a06ac5571d663492010c153002233a40108ceb1d9a3acc2d98cf10aee0c7c00881c50126035445a8c4a82a7054c0ac897304520afc0ad8e4b02aa106454b4153838600420a7c27102a5021e19c8035016900fe1d082ca8043252c0c88aad06f2070401f802a802300840088049003a0b1c24a4011802200740a780dd17aa339467483231daa33bc006808719c5053e008801d00921254099c10700c1008e54b83111c96008a090c2810af63972008c011004300746684011802200746734011802200840244011802200740a780488023007467281210266012400e857b19da153438c8743002233a40068ce3063e0b840c340118aae071400881e5801a338a0e2ccef038a107c64b414f829e33aa090c0dd003a12542bd8cf1064e2cd40908caa826700745ea40b380122f6a034c37316cd011657880d706360cea019c0450166033c09984e900d200ca0eecb63039f00245ec41a9839e0cda065c0cb088104c62548cb080d704c40354199876a0812071c36700fa032c0cc4047808e038a0cec927098d066e78e897d0675062e5f0815180122daa090ce4f0c12394c1d080cd036a081208fc32d16b9020e0418b3e820b03a408c81dc81bb007424a80dd04d202843b38c4a81bb007424a80d119e2339c1678ce881932f840068cfa816b2f640068cf2803b012412780b5003a012400f810700c2335400f831f19b2084466f80c91daa3382064ccd9013e0abc1d780ab006e0cec4e08ca90842110c225828309520aac3a58c950432046c4848156816b007466a8049003e041c05a831f02b60c0466b8cdb02563b5466f82330422336400880e7019232541268cdd078e11442ff852d13020e1c0888982816b0074024801f016a037400887ef1929037605a801d19aa007c66b8ce101ba32a440e80fd8aae337a06ecb35116a312205ac01d19aa007c05a831f19b2084415940b5803a007c66c8cd7059e338200fc5cf17a50076024824f003a007c05a811701ba029407e821119661a940508c5281fb32bc35280a1189d0376024801d003e02d408b831f017602e406e80d304fe0c7c76a81d3075e02ac050809f138204d462c84430896249c327873519460e5c234822b077206d4062811b0335037608b831f00e202a41dc80bb06a6135c0fb40b99daa341a05ac01f003a0c7c02480b501ba15ec6808287196208cc094821104fe02e417b80ad1cf20ee41a881cb066e16042cb40dd816a007c00e8ab7063e26b4069ced5197102d600f801d063e012405a857b1a020a1c0948211017207dc38c804d06a20cdc2c18d0b0b6a130c31b40b99a16004464e40b58fde012400e801f0172034c55b8b35098602d41538d1102423272069c0d304220ea4343844718a5034e18f810919463444496836c817302e43f78c9a81730c7c496831f1daa0baa05ac0111885007e00e8049003e02d405c85791976342413f810700c20abc1d780a11a363a6c4e08c5b1a4a110c2258735048e329411582ad05b902e605a801f003a01240698cbb04fe187405c819d18b632940e581a301b9034e14081e5068e08740ce8191039601844d680d281bb18d4099809681a732440998c44816b007c00e8081806e0aba00fc01d062a020400f8d131976276c13f8abd05be346c05c8d2504560bec652401f803a0c5405a89ad003d02d64d68cb1059e32ca040c31f010202d40d480d9063e24b42238ca50656238205ac281043a02d462882cf18a6155c73f8c58816b079406c84470c420b3c33f40819a120a040f2821d193624b4627401f99760a042bc85571cfe32e200ec049049e00742bd826703e6020408f8cf919ea0c8c76a8cfd003e32b43528a69091e1ba405983df098233da00fc137006e098467b401d935a020465681f30102047c10d828d023e099c0f980810092034c10c801d036a05444b68277110e313405a83a90456037467e401d8122007c67a896102aa04a407e8229031633f46268105093e0072069c15712be034c0c5848f01e6221a10dc26f04360a363f78c9884df24d40b9830904320aec1138e77025208ac1788cfc84370564069848f005e0a3410d40fd805e25840aa8159031603cc44382bd01f9) (ReplayFast.packedGroup 6 0xd5c12c4027806e00a4759805b021a004c01c828901a2155c23380ef00fa009c02980b905f900a601b810d007200cc01b8d0b00b600dc01c8071084200a409e807980f2002461740798c36339c01c831f0026002412b8c3b17d202e461c4071816a016c18f8ed5006e00e409e807900e20d6468640b580b60c7c76a8037002600e409e807900e217bc1054071821a004c6af8e131c620bbc22b80e6805b0cdc19d84930072003c09e802d06fd00de01b82af021a04940388039001600e400783810af21002038c323007204dc03880e107723b5405a800b19ee00e4009800f00120aa418b8c2d046a0d1205ac0b519e5049601c800f0911016e0868011197a004401c857908fe016c01c8011001e015c091c117024904360ba807701e3070c16181591d2a04fc3c840d580da1bb201ec039001e106a009c03d0072003c00880130af60efc19680f905163a52009c013008702cc01c403d802200f400988ee807b004c01c80f90392056415a8e95006700240cb402d87fe0fcc2c840138072003c00980d5075e0cec0e98337015e010c1bf82530026035401983af06760cdc02180010072003c091803d021a00b2021c3af0a7614cc1ca83f308d60274021402d805a0e5a05ec0f903920a82019c0130072003c05e81a3006502f601c800f01e20ce2046c0bd018a399c136814e8027023400980d508d2194407cc98907ba03a411d80f8820b28e40ea4013807200440078013024a015a02cc143029601644224013898216d40498013143610741e883c500b218da046c08d020a04a604581c901f1049e6318c6118ca0d3c6334105820a049601c800f015e250c1b741058072003c008805681f30f741f5816e81db15ec19640e79c5e15ec6f440e3802206fc01c40dd84c60dc206ac2e90071033e0088cbc819b002460c40c986b20ec40048c16803305f400c40b986b20cfa05ac00b0071016e0088bff008f002401cc05b002200e4477805b0072011c1cf81e1021e1e4410b8e9304ca07ba02dc175008d00e60648038807f05fc05c81bb02ae077c13181848073016c02380390f0a00441a081c1063205140de8b5b031e257c13685a28073016c023801116b600fc0d28039138501de0088cc480b7016c02381c312e5016e06480b5008e01dc02d81c31d2605540eb81450326194420c405b8022016c0e181391d260bb40018ed503c605143288035049226bc2c385a71d6618f4117832909d204440628141197e329c6668c470cd6324a03bc04701760a3c0648047051602ec0de80cd00060a541488277016a00445be81ef031a16a476a8219170a01dc2c38b89042a2e1c32086e70ebe170a066c2b9008d032602380c902fa0d72064c047058602ec74981e1008d02ee1458126817304940dd40b5808e01860e181ae80b7239402d83030485011e0088061008e02bc05a83af06ea0e541e28590816b011c450822d16c102860928228813702bc0f84061808e01842bd88a116b9022e0fa823f0231018602388a116c9011e65e857b198a32f42bc804700c2333c6538137198d01860238cbd0af2101443e80611b6635b4050827880c3011c43e806116fe02945ba4061815e011c43e80611b5202946b44061997a011c43e80610136359a030c3231e2a0294038836b1b5e0ee46ce8d351daa07b41a28db0808f21f46608061075e011c06c8323197a15e404d8b8b1d36022a04dc3af080a15e419b833b06a210842f78ccf075e033c19b81d301e2027c1918ed5026a324c29784b30c9e092c234863d04be03e41d64061815e330a023ccbd0af2011c663846701362e2c6d9825300c1026e08b8cc0808f331c65e8eb30af2011a045ced51711021e4d0811902aa056411383ea80ff26840ed807e810b0d8c4d0811314020d944c480eb0ef606dc03fc1e902321ccc074407d8302055c18f8551014601fc4e485c9061901e601484390c9a10dc0d884bf031101be1bb84a50441014e09d857b009304ec2bc8e38808f003460440318022008e43e8cc08043005c629401d894a04c2008c02102ea00746688023002203742d6870f0041008e0108011013a1252010c02119ce007419882331a22064420480108043008400b815b002200d4024808700f2008c16c82370175008e5ea8ce919c6014c6784021804202d40088023004201e416a8031008e100c247835f0b79011e0118021002201e400885af05aa00c409c848f013616f2010c023038600840088129008e01f44a5847a808f008c0088085044e08640e1897305da00840ad8077020a01bc1ce83a1011600440ad8077038625cc0428227020a01bc094804680df0a440c14047863e011c2bb81a71a49011e16a8031027205342048c591a3205dc6924023803a00860088ce50042125409c831f029a0bb416a8ce9195600c42538c4b077a3ab40d38cee8043004466880490042097423380dc80432f540f2801119ca0124010820719a22f5418f81a719de008c67480dd089216b432680290306253c0378cab044e0a4c08240238022053407380230e0e33c43568677050a12ac02380cc811732bc1658d08810f036c03bc1c301620bb40ac8a97041a089c18181ff00ee0a6c749407d834e000c16a4079838600a40e68139038601e415880ed0599008e396871b002216bc0e34021831e2a42008c021015e008419e80870042)))) (q (q (ReplayFast.packedGroup 6 0x367203dc8a1006e0ce2011c037004501c65bf800d1679017e04e81cb1ca601c202ec22b018901061dc80b0806f3acc001c003006e017c008804107420294662831f00ba3b54035831f19263334496808f188d01ae0088cc680bb004402d8cc680b332fc66680e11991010602c80370006004405282ed063e036419d8337092601744a18ed503520ccc277858b0082111c496814100be2704350405f8022330a020c3db0c7a0a4c020859880b314ec1d98943035100de00180a5006a006600883be8007250c00c8003022601541b28a011312040c0be805d01e613bc31e40039142077418f8ed50032250c104805f014a0ccc1ed8ac3007a016421088a1000608ac0358091006d01ae10c88a1091601a423d878306d1017e450831f07de24b40f5837507da26c4035400392860ccc10488a1063e3b5400183db158600f410c812519ce053410986f106e610ac23d401991420c7c76a894300fa029402f892d01f20f7400c8003126a00f40b9821900f603d4059814c80f701ec06881ce80f703445b1405f86760ed41d98f0311420c7c76a807d00aa05f40bd80f300be0dfc02e80eb04aa15f431e405f80aa05ec0be80f311420cec1d9805f02e60c7c76a80a500f607ac03583ec80f73a64781835106760e84450831f1daa250c03e800300f616442be863d093e051404187250ed2052c0688431174a2b945d3414b80120dcc23d808f17b105160a28baf17322eb40a58b70829b05340928033175905360928bb0829711ec0648b68805b00b43ac8026828b002461d8c39187a307c5f480c9186d013e17f82e3009d01ae01781e700d5050e1148f4881eb38cc71880f51c5d04fe0068cc081c31144070413b824a331209bccc50746300208bc0111b3d019e08b806680bb249c02e4135824a311a098c67700a5004e009820081eb004c07a412f80260a7a096c013041d04ae00989da824b004c45a412380263c32088c0130d71043600984e481ef004c1fc404b8026012a077c01314bd03b600983e680cb004c03240e780262a92071c01307c5038600983e8811f004c04740d780260bca068c0130639033600988408197004c4d640c980261d3a062c013165902ee00982d28173004c4e640b580263992058c0131c8d02ae0098e70813b004c727408980262502041c013071901e600981a080e3004c0cf40678266027400b81f080b7004c07b405380261a3a026c01305f1010e00982968073004c73a4037818a03040978361008a00f2001c037189e000c02a818102e622845a48c5500260d6426983b90b2a00e2001c05502fa07a408c8159002601540be81e902320fac0c08173057e089c2c38c570b36000c3b1876918b2157c62a400380aa05f40f4811907d60afc2c385a7044e162c00182bd02da059c0c088a1009a101c2ab809b01960ed42fc804306fa025a021c0910085013602a817d03d204641f582bf0b0e059c11381810b4e162c00182bd02da2284203809b01960ed4026804306fa17e2021c05301960ed402185f902220402029c15d11c618640218100809b01540be81e902320fac15f8167044e0604489854f000e22842c581e100760ebc20340498922035a021c0890bf100e6009830e806f010c02a8173010a044c1a8813d053a005c00185b7058a0ed462a833b008e09443b48aa8804316dc16283b5040a072408c823d009e0e9c0f482e6803306ac1da80bc8007004c09e8eb3114200646398c8d16a20084627800306b2323c01c8c7d1286315c05c82f31c9e317c0b98e53006d008600c8020804f044c0968054803304f400c81150a8e315c021811300aa0d440b98027008f004c3b140278ed231645728c548033000c0238c4f027a228401388491905000e09e8ed50472000c209810f131200f453d811901d2055411380190365009e0098027169a08045a940278026009c0fc4047989e228418f8ed5027a316462a80130892083c5a440439142101a01cc013191e0f2464683550ec6395c0268c5f0026393c729884d006f004c058815518da06d4045825b033d00ce00989f0805b004c3b0402980261532013c35706b231fa00ec2350d29004e009801d01c6070c013401d803a03c4009c03901da004a013c973058602ec74a401d8072004c2bb801108fd004e02180af021a00e4013802d1962004c14480d1006600dc01480ad01de155c1688ea9003a0d6a014c27f050637da009c029008e00b402d8013007204f478a80490016355c70f8e071c4a388405c8e22809300b4014805b1e2a04f403c80388053011c02d854f005208640ac803d15ee0e9c11140298072002c02d802d027a0c7c00980391aae387c7038e2500520a92023c02d0072003c76a831f083500f60ab815903920faa016c02700b6043401e802d00263acc09181b8805b00b409e83231daa00e40918eb31e2a01540b980cd19b200e4064800b1bbd00b6016813d06463b5409180130072003c005800909120aa418b808304fe02b2016c039001e03ec1d7802c807b00f42bc8485007100f60868cd5021a009c01c803d00122fba01ec10d00b6009c03383230aa200e409e803d008e002413a40478026011c60d817917ce2efc17a80ad182616cc60c403d80720d441ab83590156377a01bc05b021a00e41a8835706b20b940248181014500ce00982fc804f009c01b803c8053) (q (ReplayFast.packedGroup 6 0x124010888d04060b2459a80268093117c07f81fd0b31010e16e804b032900660088019197e3acc6678133198a01340908cbc803b0c940038f4912ba02840bf801c80731bac6c6401d82aa24d40ab808b02d201b40318038802b155c033806b00c201342338eb31142007400a804900b2010c5ef4059968203845a1401d80ce228423d40158302055c10c80df109200741528351002a028c5d1805907090126004806100ce01ac024846702a203845b440499e920864024406b80ce2284035406d83b2079c074406b802e0772033c011009a01b45fc807100ce01aa038c00d1b1901b60358061064a019c2ab806d1d5e333a036c749046a0dea035c06b009a033a035c011198a04847598cce803b114400e406186d200444508c9280b306041a3405780223672026c011000703c4001404b88be008a001c09d00ae01340258dab02ea04dc0018cc50e4e039c0308c4680af0bb46538175198a129c00181c3035e04bc623404b863e012c08e8c468097012c00140518066301a027c3f7199d000e661800319860b1c1df404d809a005c661404d82ea3314027813519820134623804f864a0472026c175009a3312025c175027500060008f288073000406e40378002023201ac001088d00ae0008ee28053000431a402780021dba011c0010181008600080be800f0004003401b80122e12005c3f1094e331a002c0010865000e660800b0002000c41e8cc480070e0c01a8070800300440018001011e0004001801100ae000400283b700060062002c00500060044000824f08ed001600880030036009c02c80390192332c11a844d00da02ec00281230046031405580b90bfa16b410c87410842177c0ac840d0b0618b419d8db28007000402c8405060a00e404c80970006008200dc0291142006c5b4800900362f7a014c01100363322011c03900b2113401380b90842012a002c02701de00e2000c0290022000402c802700da10140028da9013e3314037812b1b76008c6b4400580b2101401c809900aa05f4002875d006e027c03f8087012e05c417f804f05b6066c2cc81010a160672002c00500b210142a8802b0b6e01642028039013201ec04b402b805600de000802700b21014112402b800a3b540008059004e101404f8d0900de3402014c13919aa00060158029006e0002015c03700b2006c03688a1005633e401c8059089604b2015c05900da2d82014c05900da00dc660401b8052041c00d4029802204f41df401b80b201b409e8011198100060138039046201ac0b28163005205cc0e5803900b2112c013823100da000438c86990686133c13580a706a20ee408d8051018e006c039802b169901ae7218046804f009c675803900b204f403580db00b6045a013c02700d701642028011018601f201bc03900b60162013c05900d6009c67280af19cd009e0488ce500b200e404c83f701ee011c3b48cf10a8e00dc06c8cef004e35e2048c0111b3e00440a4848680d7016c01c40598022016401f8091012a0014049806b03a232a406982a311c101ae02c803f00d604f40498693012200e40708467061502b610c80c48127024401f806b00b2024c141813d0072074445080b119b62d741ac80ad01f902c601f805901220a8c049c10d03a23acc6704059807e01ac01c8bd1077e04fc08384671996155c02c4091997e01d6450848a80d7005c6728017198601ac0e88cd480d7005c04a80cb195d00fe01f806a80bb086402e404988a20a9400e8351018e01d201fc8a100d100e601c8011027232f401c80b10122004465380cb002232fc01cc039025202c201cc0b1007201240498d03007207440248cd50162024c01f809f148200e402480b719ca04ac680404983a200fc163811f016e032c24540398162024c01f809f03a2228408f80b30162024401c8cbb009202c40488039196200fc03780e2809313ec01cc8a10916034405880b3007e09fc06a8377019a00e4355817d02fe039409580491a210396058803f01660354071c1210d1903560498d1b0256344a068c0d1019602cc06880d51c32038c39740d5807e057c065870a81a302c404980b3012203446bb814717ea00e4004817f16f5034605880911962024c059803f089203441898949074202f2068c09100de32ea059c8a1016502de46480090acd02ce05888f7016600fc0688d11016e00cc01f40d18126027a05bc0b1012601a2059c8f7016e237c0588093016e024465980b101a202dc06a80d1016204f400080f9021e1d7449a817301961f5c05986ae81ab024c048800116f6043c0658b90816f23dc01f80b701ee234205bc03f01da23dc058875d01ee232407c893502e60cf409e80910002049c49d80b70209034647b870b007e00cc677403f807e030e4508488807f00fc06180f301a900fe068803f0671034666980c381962284058809101f5012612284a90f620394221811b0092030a058c0d1016103ce01f884881b300dc2338096804300142a8805502fa262400b80850041034600082d501b20344450836881a300440688cc51a6634c46a1806f0d75036601b8eb3012d03460588001055d02ce1ac80d6816302c405980111a6902ce45082a88163042c45f86e1001a22fc30f405f80be05c2052c4a70221023e0578cc480af052402b4083802232fa03dc01100f6008a03ecda300da) (ReplayFast.packedGroup 4 0x25cc000803702b200ac23480450046144449d803b00f608141da83b301d6123407f4001863e001c4508075000200c401080cb1e0d007e03d803a800f01340068039000e02bc01d805502fa01ec14e80850b6e0b14120801e80732284245822b007202b40ab4039807205fc009800d0676108419b835100d23a6c2f7847b048a0da201cc16700ba05642c08592806300845af810d16b100be4ae8142804b0d840128184804f0c1401840078642001a010c04d019e228408f401383ba00442b74003804e00840088029005e331401c8da50006004c02b40038006362c01a844f1ac900e60088cc3005f00bc27e8b96805f00a46738021004e13f45cf80a516ee00bc01580131729009e01384fd0105009e0088b7d027a2e72010c00d00222e6c00684fd1b45007e08c8109033100760578115198a01bc667401583d2005200cc1b500f1005e14082851ac900561f5816b01d1003600b8019001a007419c8eb30029007600b804d003d00560bf83470b79003600c8017002a3acc026801100ee333c01c8eb30022333c026800d02422fe200ac0111982005402680ab00a639ac33b800d197a02241b58bec8033125400bc0171142006200bc48b08ce006400a801d1d66119c09e809b0056005c07c80bd07ba0c2449a83b3076a00f402280431472))) (q (q (ReplayFast.packedGroup 3 0xa004c021000200446678081075e005c00c82048007008400080030022369400a8c47024a01dc065805b1ad602a46a04003804200540078011067a00040018035005201dc0958ca6800f009c0068001002200240038b8280130044000800900a2005600680110002331a003c03317110006003802302b2089c4d08001002a05c2011c021000206d402f40078002001c015817f004a00ba003c00d0002001c183831f004601a40c5848b130a032401082a316da3b545b74023801200340108001060e0c7c5ee8bd517be2f84151802306921212003c00706d1008e019802d0025001e0948159000e0afc07c4007809a) (ReplayFast.packedGroup 2 0x6c5e8400780220004665833706a20cec2108007002200041638476800f01942a180d6800b009c01583a1004e000403b8041004e000c009800d06960d4406d83a1002200046658077008e02d40028ccf094a371c14c8dc4800b01341d0801f001a000403b8011016a0b1c002800a8007009c00380150066)) (q (ReplayFast.packedGroup 1 0xc7c76a81310011000e0018013015e009c0018013058e00440008005090e008400980150002004400e4005804e00040018013058e00440028a2f000e) (ReplayFast.packedGroup 0 0x1c0138001000a01dc008831f00063b540274007801a00fa002c0270006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24831 : (runProg 6 (evenMask 217) (s24831,get4 s24831 0) p24831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h67 h70 h74 h82 h89 h114 h115 h118 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24831 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4692 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1235 96),(R Z5956 u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R Z6964 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3055,Z7685,Z3055,Z3055⟩⟩,⟨⟨Z377,Z5002,Z377,Z377⟩,⟨Z1484,(R (R Z6221 u10 10) u74 74),Z1484,Z1484⟩,⟨(R u48 Z2254 48),Z7134,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3339⟩,⟨⟨Z667,Z5258,Z667,Z667⟩,⟨(R u96 Z1644 96),Z6570,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R (R Z7257 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3614⟩,⟨⟨(R u82 Z1019 82),Z5695,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1870,Z6810,Z1870,Z1870⟩,⟨(R u118 Z2776 118),Z7452,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3832⟩⟩,⟨⟨⟨Z186,Z4769,Z186,Z186⟩,⟨(R Z1330 u10 10),Z6018,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2136,(R (R Z6986 u70 70) u89 89),Z2136,Z2136⟩,⟨Z3109,Z7742,Z3109,Z3109⟩⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨(R Z1518 u89 89),Z6290,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2305,(R (R Z7182 u10 10) u74 74),Z2305,Z2305⟩,Z3436⟩,⟨⟨Z737,Z5305,Z737,Z737⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2464 48),(R (R Z7290 u10 10) u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3658⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5738,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1924,Z6846,Z1924,Z1924⟩,⟨(R Z2865 u55 55),(R Z7580 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3872⟩⟩,⟨⟨⟨Z261,Z4854,Z261,Z261⟩,⟨Z1404,(R Z6076 u70 70),Z1404,Z1404⟩,⟨(R Z2188 u74 74),(R Z7034 u70 70),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3158⟩,⟨⟨(R Z562 u67 67),Z5132,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z6445,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R (R Z7217 u10 10) u74 74),Z2338,Z2338⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5416 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6725 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z7330,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3703⟩,⟨⟨(R u82 Z1126 82),Z5775,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R Z2002 u55 55),(R (R Z6890 u70 70) u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2965,Z7610,Z2965,Z2965⟩,Z4056⟩⟩,⟨⟨⟨Z336,Z4916,Z336,Z336⟩,⟨(R u32 Z1432 32),(R (R Z6182 u10 10) u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z7073,Z2229,Z2229⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z634,Z5184,Z634,Z634⟩,⟨(R u96 Z1603 96),(R Z6512 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z7237 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3533⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5646 u127 127),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1844,(R (R Z6754 u10 10) u74 74),Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),Z7376,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3765⟩,⟨⟨(R u119 Z1187 119),Z5857,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2038 48),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,Z7649,Z2999,Z2999⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4734,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1242 96),Z5980,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6970 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3075,(R Z7690 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R Z401 u70 70),(R Z5053 u127 127),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1500,(R (R Z6229 u10 10) u74 74),Z1500,Z1500⟩,⟨(R u48 Z2261 48),Z7143,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3392⟩,⟨⟨Z680,Z5262,Z680,Z680⟩,⟨(R u96 Z1648 96),Z6577,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R (R Z7264 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3618⟩,⟨⟨Z1025,(R Z5706 u127 127),Z1025,Z1025⟩,⟨(R (R Z1893 u5 5) u33 33),Z6816,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7488,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4773,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z6035 u10 10) u70 70) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2144,(R Z6992 u70 70),Z2144,Z2144⟩,⟨Z3119,Z7752,Z3119,Z3119⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5072 u127 127),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z6320,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,(R (R Z7190 u10 10) u74 74),Z2314,Z2314⟩,Z3446⟩,⟨⟨Z748,Z5368,Z748,Z748⟩,⟨Z1723,Z6649,Z1723,Z1723⟩,⟨(R u48 Z2468 48),Z7297,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3666⟩,⟨⟨Z1082,Z5744,Z1082,Z1082⟩,⟨Z1951,Z6854,Z1951,Z1951⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7588,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩,Z3876⟩⟩,⟨⟨⟨(R u2 Z265 2),(R Z4900 u127 127),(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R Z1408 u89 89),(R Z6096 u70 70),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2203,(R (R Z7041 u10 10) u74 74),Z2203,Z2203⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z588 u10 10),Z5139,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1573 32),Z6456,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R (R Z7221 u10 10) u74 74),Z2343,Z2343⟩,Z3509⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5508 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u115 115),(R (R Z6731 u10 10) u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2485 112),Z7337,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3710⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),Z5786,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨(R u119 Z2009 119),(R Z6898 u70 70),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2976,Z7630,Z2976,Z2976⟩,Z4084⟩⟩,⟨⟨⟨Z346,Z4923,Z346,Z346⟩,⟨(R u96 Z1446 96),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,Z7099,Z2233,Z2233⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z646,(R Z5191 u127 127),Z646,Z646⟩,⟨(R u32 Z1628 32),Z6534,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3555⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5658,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1848,(R (R Z6758 u10 10) u74 74),Z1848,Z1848⟩,⟨Z2673,Z7414,Z2673,Z2673⟩,Z3773⟩,⟨⟨(R u119 Z1192 119),(R Z5865 u127 127),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),(R Z6924 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7654,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4740,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1255,Z5994,Z1255,Z1255⟩,⟨Z2113,(R Z6974 u70 70),Z2113,Z2113⟩,⟨Z3099,(R Z7696 u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z443 65),Z5058,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1507,Z6244,Z1507,Z1507⟩,⟨(R u112 Z2275 112),(R (R Z7173 u10 10) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3397⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5266,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u96 Z1652 96),Z6600,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R (R Z7270 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3642⟩,⟨⟨(R u82 Z1031 82),Z5712,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1899,Z6822,Z1899,Z1899⟩,⟨(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),Z7570,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4777,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1374,(R Z6052 u70 70),Z1374,Z1374⟩,⟨Z2167,(R Z7006 u70 70),Z2167,Z2167⟩,⟨(R Z3128 u57 57),Z7773,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z544,Z5091,Z544,Z544⟩,⟨(R u32 Z1534 32),Z6348,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R (R Z7194 u10 10) u74 74),Z2327,Z2327⟩,Z3454⟩,⟨⟨Z764,Z5376,Z764,Z764⟩,⟨(R (R Z1733 u33 33) u50 50),Z6672,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7320,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3675⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z5749 u127 127),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u118 Z1958 118),Z6861,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2930 113),Z7595,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3880⟩⟩,⟨⟨⟨Z320,Z4905,Z320,Z320⟩,⟨(R u32 Z1414 32),Z6112,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,(R (R Z7045 u10 10) u74 74),Z2209,Z2209⟩,(R u118 Z3193 118)⟩,⟨⟨(R Z613 u74 74),Z5145,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1578 32),Z6468,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,(R (R (R Z7227 u10 10) u74 74) u89 89),Z2347,Z2347⟩,Z3515⟩,⟨⟨(R u82 Z920 82),(R Z5580 u127 127),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1818,Z6741,Z1818,Z1818⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R Z7343 u89 89),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,Z3756⟩,⟨⟨(R Z1173 u55 55),(R Z5834 u127 127),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2017 119),(R (R (R Z6904 u10 10) u70 70) u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2985,(R Z7636 u89 89),Z2985,Z2985⟩,Z4124⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4928,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z6200 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2237,(R Z7118 u89 89),Z2237,Z2237⟩,Z3322⟩,⟨⟨Z652,Z5211,Z652,Z652⟩,⟨(R u32 Z1633 32),Z6544,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7247 u10 10) u74 74) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3561⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5663,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1854,Z6771,Z1854,Z1854⟩,⟨(R (R Z2677 u114 114) u115 115),Z7432,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3799⟩,⟨⟨(R u32 Z1209 32),(R Z5870 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R (R Z6935 u70 70) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,Z7661,Z3035,Z3035⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨Z159,Z4751,Z159,Z159⟩,⟨Z1307,Z6002,Z1307,Z1307⟩,⟨Z2131,(R Z6980 u70 70),Z2131,Z2131⟩,⟨Z3104,(R Z7711 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z512,Z5064,Z512,Z512⟩,⟨(R Z1514 u89 89),Z6266,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z7178 u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3428⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5293,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1656 96),Z6620,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R (R Z7276 u10 10) u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3649⟩,⟨⟨Z1057,Z5720,Z1057,Z1057⟩,⟨Z1919,(R Z6831 u89 89),Z1919,Z1919⟩,⟨(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),Z7576,(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4798 u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1385,(R Z6064 u70 70),Z1385,Z1385⟩,⟨Z2179,(R Z7010 u70 70),Z2179,Z2179⟩,⟨(R (R Z3153 u117 117) u127 127),Z7807,(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩⟩,⟨⟨Z551,(R Z5114 u127 127),Z551,Z551⟩,⟨(R u96 Z1548 96),Z6420,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R (R Z7200 u10 10) u74 74),Z2333,Z2333⟩,Z3462⟩,⟨⟨Z773,Z5405,Z773,Z773⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R (R Z6714 u10 10) u70 70) u74 74),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2477 112),Z7324,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3684⟩,⟨⟨(R Z1119 u54 54),Z5768,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1977,Z6883,Z1977,Z1977⟩,⟨Z2946,Z7603,Z2946,Z2946⟩,Z3886⟩⟩,⟨⟨⟨Z328,Z4911,Z328,Z328⟩,⟨(R u32 Z1425 32),(R (R Z6170 u10 10) u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2224,(R (R Z7051 u10 10) u74 74),Z2224,Z2224⟩,Z3234⟩,⟨⟨Z618,Z5160,Z618,Z618⟩,⟨(R u32 Z1582 32),Z6492,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R (R Z7231 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3524⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5603,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1828,(R (R Z6749 u10 10) u74 74),Z1828,Z1828⟩,⟨Z2647,Z7355,Z2647,Z2647⟩,Z3761⟩,⟨⟨Z1180,(R Z5851 u127 127),Z1180,Z1180⟩,⟨(R u119 Z2022 119),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2994 u114 114),(R Z7642 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4216⟩⟩,⟨⟨⟨Z356,Z4935,Z356,Z356⟩,⟨Z1472,(R (R Z6206 u10 10) u74 74),Z1472,Z1472⟩,⟨Z2241,(R Z7127 u89 89),Z2241,Z2241⟩,Z3331⟩,⟨⟨Z658,Z5242,Z658,Z658⟩,⟨(R u32 Z1638 32),Z6561,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2402 48),(R (R Z7251 u10 10) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3578⟩,⟨⟨(R Z1015 u18 18),Z5674,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1860,Z6783,Z1860,Z1860⟩,⟨(R u49 Z2699 49),(R Z7441 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3828⟩,⟨⟨(R u32 Z1219 32),Z5930,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R Z6959 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3050 u115 115) u127 127),Z7667,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩,(R Z4620 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z4720 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1236 96),(R (R Z5962 u10 10) u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R Z6965 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3061,Z7686,Z3061,Z3061⟩⟩,⟨⟨Z378,Z5007,Z378,Z378⟩,⟨Z1485,(R (R Z6224 u10 10) u74 74),Z1485,Z1485⟩,⟨(R u48 Z2255 48),Z7135,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3341⟩,⟨⟨Z668,Z5259,Z668,Z668⟩,⟨(R u96 Z1645 96),Z6572,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R (R Z7258 u10 10) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3615⟩,⟨⟨Z1021,Z5699,Z1021,Z1021⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,⟨(R u118 Z2780 118),Z7473,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3842⟩⟩,⟨⟨⟨Z187,Z4770,Z187,Z187⟩,⟨(R (R Z1333 u10 10) u18 18),Z6026,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2138,(R (R Z6989 u70 70) u89 89),Z2138,Z2138⟩,⟨Z3113,Z7745,Z3113,Z3113⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5069,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z6304,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2308,(R (R Z7186 u10 10) u74 74),Z2308,Z2308⟩,Z3437⟩,⟨⟨Z739,(R Z5306 u127 127),Z739,Z739⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6641,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z7291 u10 10) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3660⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5741,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1931,Z6847,Z1931,Z1931⟩,⟨(R Z2866 u54 54),(R Z7581 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3873⟩⟩,⟨⟨⟨Z262,(R Z4858 u127 127),Z262,Z262⟩,⟨Z1405,(R Z6080 u70 70),Z1405,Z1405⟩,⟨Z2189,(R (R Z7037 u10 10) u74 74),Z2189,Z2189⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z563 u67 67),Z5133,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),(R Z6450 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,(R (R Z7218 u10 10) u74 74),Z2340,Z2340⟩,Z3503⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5417 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6728 u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z7331,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3704⟩,⟨⟨(R u118 (R u82 Z1128 82) 118),Z5776,(R u118 (R u82 Z1128 82) 118),(R u118 (R u82 Z1128 82) 118)⟩,⟨Z2004,(R Z6891 u70 70),Z2004,Z2004⟩,⟨(R (R Z2968 u50 50) u57 57),Z7611,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4064⟩⟩,⟨⟨⟨Z340,Z4918,Z340,Z340⟩,⟨(R u96 Z1440 96),(R (R Z6185 u10 10) u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,Z7076,Z2230,Z2230⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5185,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R Z6524 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3540⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5649 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,(R (R Z6755 u10 10) u74 74),Z1845,Z1845⟩,⟨(R (R Z2652 u50 50) u51 51),Z7397,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3767⟩,⟨⟨(R u119 Z1189 119),(R Z5859 u127 127),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2039 48),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,Z7650,Z3005,Z3005⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4736,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1244 96),Z5984,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6971 u70 70) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3077,(R Z7691 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z403 u70 70),(R Z5055 u127 127),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1501,(R (R Z6230 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u112 Z2269 112),Z7151,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3393⟩,⟨⟨(R Z694 u10 10),Z5263,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1649 96),Z6578,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R (R Z7265 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨(R u82 Z1027 82),(R Z5707 u127 127),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6817,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7567 u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4774,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1360,(R (R (R Z6036 u10 10) u70 70) u74 74),Z1360,Z1360⟩,⟨(R Z2159 u10 10),(R Z6995 u70 70),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3120,Z7753,Z3120,Z3120⟩⟩,⟨⟨Z539,Z5077,Z539,Z539⟩,⟨(R u32 Z1531 32),Z6322,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R (R (R Z7191 u10 10) u74 74) u89 89),Z2315,Z2315⟩,Z3447⟩,⟨⟨Z749,Z5371,Z749,Z749⟩,⟨(R u2 Z1725 2),Z6652,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2469 48),Z7301,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3668⟩,⟨⟨(R Z1089 u81 81),Z5745,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 Z1953 118),Z6855,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2921 113),Z7590,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3877⟩⟩,⟨⟨⟨Z300,(R Z4902 u127 127),Z300,Z300⟩,⟨(R Z1409 u89 89),(R Z6098 u70 70),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2204,(R (R (R Z7042 u10 10) u74 74) u89 89),Z2204,Z2204⟩,(R Z3184 u54 54)⟩,⟨⟨Z590,Z5141,Z590,Z590⟩,⟨(R u32 Z1575 32),Z6460,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R (R Z7224 u10 10) u74 74),Z2344,Z2344⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5531 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6737 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z7340,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3715⟩,⟨⟨Z1148,(R Z5787 u127 127),Z1148,Z1148⟩,⟨Z2014,(R Z6900 u70 70),Z2014,Z2014⟩,⟨Z2979,Z7632,Z2979,Z2979⟩,Z4088⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4924,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z6193 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2234,Z7110,Z2234,Z2234⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z647,(R Z5192 u127 127),Z647,Z647⟩,⟨(R u32 Z1629 32),Z6536,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7242 u10 10) u74 74) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3557⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5660,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1850,(R (R Z6761 u10 10) u74 74),Z1850,Z1850⟩,⟨Z2674,Z7421,Z2674,Z2674⟩,Z3774⟩,⟨⟨(R u119 Z1193 119),Z5866,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2047 48),(R Z6931 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7658,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4745,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5996,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2116,(R Z6975 u70 70),Z2116,Z2116⟩,⟨Z3100,(R Z7697 u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z447 65),Z5061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1508,(R Z6252 u89 89),Z1508,Z1508⟩,⟨(R u112 Z2279 112),(R (R Z7175 u10 10) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3399⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z5267 u127 127),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u96 Z1653 96),Z6601,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R (R Z7271 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3644⟩,⟨⟨Z1040,Z5714,Z1040,Z1040⟩,⟨Z1901,Z6828,Z1901,Z1901⟩,⟨(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),Z7571,(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4778,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R Z6056 u70 70),Z1375,Z1375⟩,⟨Z2168,(R Z7007 u70 70),Z2168,Z2168⟩,⟨(R Z3130 u57 57),Z7774,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z545,Z5097,Z545,Z545⟩,⟨(R u32 Z1535 32),Z6402,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,(R (R Z7195 u10 10) u74 74),Z2329,Z2329⟩,Z3455⟩,⟨⟨Z768,(R Z5381 u127 127),Z768,Z768⟩,⟨Z1749,Z6704,Z1749,Z1749⟩,⟨(R u112 Z2474 112),(R Z7321 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3677⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5750,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u118 Z1962 118),Z6862,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2933 113),Z7596,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4906,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z6148,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R (R Z7046 u10 10) u74 74),Z2217,Z2217⟩,Z3207⟩,⟨⟨(R Z614 u74 74),Z5146,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1579 32),Z6472,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R Z7228 u10 10) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3519⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z5583 u127 127),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1820,Z6742,Z1820,Z1820⟩,⟨Z2628,(R Z7345 u89 89),Z2628,Z2628⟩,Z3758⟩,⟨⟨Z1175,(R Z5837 u127 127),Z1175,Z1175⟩,⟨Z2018,(R (R (R Z6905 u10 10) u70 70) u74 74),Z2018,Z2018⟩,⟨Z2988,(R Z7637 u89 89),Z2988,Z2988⟩,Z4172⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4929,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z6201 u10 10) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2238,(R Z7121 u89 89),Z2238,Z2238⟩,Z3324⟩,⟨⟨Z653,Z5217,Z653,Z653⟩,⟨(R u32 Z1634 32),Z6546,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2388 112),(R (R Z7248 u10 10) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564⟩,⟨⟨Z989,Z5665,Z989,Z989⟩,⟨Z1856,Z6778,Z1856,Z1856⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7434 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3800⟩,⟨⟨(R u32 Z1215 32),(R Z5871 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z6936 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3041,Z7664,Z3041,Z3041⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨Z161,Z4757,Z161,Z161⟩,⟨Z1311,Z6004,Z1311,Z1311⟩,⟨Z2133,(R Z6981 u70 70),Z2133,Z2133⟩,⟨Z3105,(R Z7717 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z518,Z5065,Z518,Z518⟩,⟨(R Z1515 u89 89),Z6268,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z7179 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3432⟩,⟨⟨Z724,Z5298,Z724,Z724⟩,⟨(R u96 Z1657 96),Z6624,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2460 48),(R (R Z7277 u10 10) u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3651⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5727,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1920 u117 117),(R Z6832 u89 89),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2840,Z7577,Z2840,Z2840⟩,Z3866⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4843,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1394,(R Z6068 u70 70),Z1394,Z1394⟩,⟨Z2183,(R Z7013 u70 70),Z2183,Z2183⟩,⟨(R Z3154 u127 127),Z7815,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z557,Z5116,Z557,Z557⟩,⟨(R u96 Z1556 96),Z6422,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,(R (R Z7201 u10 10) u74 74),Z2334,Z2334⟩,Z3465⟩,⟨⟨Z774,Z5410,Z774,Z774⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6716 u70 70),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2478 112),Z7325,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3697⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5770,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1984,(R (R (R Z6884 u10 10) u70 70) u74 74),Z1984,Z1984⟩,⟨Z2958,Z7604,Z2958,Z2958⟩,Z3976⟩⟩,⟨⟨⟨Z329,Z4912,Z329,Z329⟩,⟨(R u32 Z1426 32),(R (R Z6172 u10 10) u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2225,(R (R Z7052 u10 10) u74 74),Z2225,Z2225⟩,(R Z3235 u55 55)⟩,⟨⟨Z621,Z5167,Z621,Z621⟩,⟨(R u96 Z1599 96),(R Z6500 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R (R Z7232 u10 10) u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3525⟩,⟨⟨Z936,(R Z5616 u127 127),Z936,Z936⟩,⟨Z1834,(R (R Z6751 u10 10) u74 74),Z1834,Z1834⟩,⟨Z2648,Z7360,Z2648,Z2648⟩,Z3762⟩,⟨⟨(R u119 Z1181 119),(R Z5852 u127 127),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2025,(R (R (R Z6909 u10 10) u70 70) u74 74),Z2025,Z2025⟩,⟨(R Z2996 u114 114),Z7644,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4220⟩⟩,⟨⟨⟨Z359,(R Z4936 u127 127),Z359,Z359⟩,⟨Z1476,(R (R Z6208 u10 10) u74 74),Z1476,Z1476⟩,⟨Z2242,Z7129,Z2242,Z2242⟩,Z3333⟩,⟨⟨Z659,Z5247,Z659,Z659⟩,⟨(R u32 Z1639 32),Z6564,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2403 48),(R (R Z7254 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3593⟩,⟨⟨(R u82 Z1016 82),Z5687,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1865,Z6786,Z1865,Z1865⟩,⟨(R u49 Z2700 49),(R Z7442 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3829⟩,⟨⟨(R u32 Z1221 32),Z5943,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R (R Z6960 u70 70) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3051 u115 115) u127 127),Z7670,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z4732 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1238 96),(R (R Z5964 u10 10) u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z6968 u70 70),Z2083,Z2083⟩,⟨Z3067,Z7687,Z3067,Z3067⟩⟩,⟨⟨Z379,(R Z5011 u127 127),Z379,Z379⟩,⟨Z1486,(R (R Z6226 u10 10) u74 74),Z1486,Z1486⟩,⟨(R u48 Z2259 48),Z7136,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3385⟩,⟨⟨Z670,Z5260,Z670,Z670⟩,⟨(R u96 Z1646 96),Z6574,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R (R Z7262 u10 10) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3616⟩,⟨⟨Z1023,Z5700,Z1023,Z1023⟩,⟨Z1873,Z6812,Z1873,Z1873⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7478,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4771,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1348 82),(R Z6030 u70 70),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2141,(R (R Z6990 u70 70) u89 89),Z2141,Z2141⟩,⟨Z3114,Z7746,Z3114,Z3114⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5070,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),(R Z6308 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,(R (R Z7187 u10 10) u74 74),Z2312,Z2312⟩,Z3439⟩,⟨⟨Z740,(R Z5309 u127 127),Z740,Z740⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6644,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z7292 u10 10) u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3663⟩,⟨⟨Z1070,(R Z5742 u127 127),Z1070,Z1070⟩,⟨(R Z1948 u54 54),Z6850,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 (R u118 Z2867 118) 119),(R Z7586 u89 89),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩,Z3874⟩⟩,⟨⟨⟨Z263,(R Z4867 u127 127),Z263,Z263⟩,⟨Z1406,(R Z6090 u70 70),Z1406,Z1406⟩,⟨Z2191,(R (R Z7038 u10 10) u74 74),Z2191,Z2191⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z564 u67 67),(R Z5137 u127 127),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6452 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,(R (R Z7219 u10 10) u74 74),Z2341,Z2341⟩,Z3505⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5459,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6729 u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7332 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3706⟩,⟨⟨(R u118 Z1130 118),Z5783,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u119 Z2006 119),(R Z6893 u70 70),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7612,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4068⟩⟩,⟨⟨⟨Z341,(R Z4920 u127 127),Z341,Z341⟩,⟨(R u96 Z1444 96),(R (R Z6188 u10 10) u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,Z7079,Z2231,Z2231⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z5186 u127 127),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6528 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7239 u10 10) u74 74) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3543⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5651 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,(R (R Z6756 u10 10) u74 74),Z1846,Z1846⟩,⟨Z2671,(R Z7412 u89 89),Z2671,Z2671⟩,Z3769⟩,⟨⟨(R u119 Z1190 119),(R Z5862 u127 127),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2041 48),(R (R (R Z6916 u10 10) u70 70) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,Z7651,Z3006,Z3006⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4737,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1245 96),Z5990,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6972 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3078,(R Z7694 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z404,(R Z5056 u127 127),Z404,Z404⟩,⟨Z1502,(R (R Z6232 u10 10) u74 74),Z1502,Z1502⟩,⟨(R u112 Z2273 112),Z7152,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3394⟩,⟨⟨Z695,Z5264,Z695,Z695⟩,⟨(R u96 Z1650 96),Z6580,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R (R Z7266 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨(R u82 Z1028 82),Z5709,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6819,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7568,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3856⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4775,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1362,(R Z6040 u70 70),Z1362,Z1362⟩,⟨(R Z2162 u10 10),(R Z6998 u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3121,Z7768,Z3121,Z3121⟩⟩,⟨⟨Z541,Z5083,Z541,Z541⟩,⟨(R u32 Z1532 32),Z6324,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,(R (R Z7192 u10 10) u74 74),Z2318,Z2318⟩,Z3449⟩,⟨⟨Z761,(R Z5372 u127 127),Z761,Z761⟩,⟨(R u2 Z1727 2),Z6664,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2471 48),Z7304,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3670⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z5746 u127 127),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1955,Z6856,Z1955,Z1955⟩,⟨(R u113 Z2924 113),Z7591,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3878⟩⟩,⟨⟨⟨Z308,(R Z4903 u127 127),Z308,Z308⟩,⟨(R Z1410 u89 89),(R Z6100 u70 70),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2205,(R (R Z7043 u10 10) u74 74),Z2205,Z2205⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z591 u10 10),Z5143,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1576 32),Z6464,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R (R Z7225 u10 10) u74 74),Z2345,Z2345⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5537,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6738,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7341,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3733⟩,⟨⟨Z1160,(R Z5788 u127 127),Z1160,Z1160⟩,⟨(R u119 Z2015 119),(R (R (R Z6901 u10 10) u70 70) u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2982,(R Z7633 u89 89),Z2982,Z2982⟩,Z4096⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4926,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1451 96),(R (R Z6194 u10 10) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2235,Z7111,Z2235,Z2235⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z650,Z5197,Z650,Z650⟩,⟨(R u32 Z1630 32),Z6541,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7245 u10 10) u74 74) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3559⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5661,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1851,(R (R Z6762 u10 10) u74 74),Z1851,Z1851⟩,⟨(R (R Z2675 u114 114) u115 115),Z7422,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3793⟩,⟨⟨Z1195,(R Z5867 u127 127),Z1195,Z1195⟩,⟨(R u48 Z2048 48),(R Z6933 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3028,Z7659,Z3028,Z3028⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z4748,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5998,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2119,(R Z6976 u70 70),Z2119,Z2119⟩,⟨Z3101,(R Z7705 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),Z5062,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,Z6255,Z1512,Z1512⟩,⟨(R u112 Z2280 112),(R (R Z7176 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3424⟩,⟨⟨(R Z720 u74 74),Z5272,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),Z6604,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R (R Z7272 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3645⟩,⟨⟨Z1042,Z5715,Z1042,Z1042⟩,⟨Z1906,(R Z6829 u89 89),Z1906,Z1906⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7572,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4779,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,(R (R Z6058 u70 70) u89 89),Z1376,Z1376⟩,⟨Z2170,(R Z7008 u70 70),Z2170,Z2170⟩,⟨Z3150,Z7775,Z3150,Z3150⟩⟩,⟨⟨Z548,Z5100,Z548,Z548⟩,⟨(R u96 Z1546 96),Z6404,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,(R (R Z7196 u10 10) u74 74),Z2330,Z2330⟩,Z3456⟩,⟨⟨Z771,Z5400,Z771,Z771⟩,⟨(R Z1759 u114 114),Z6708,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2475 112),Z7322,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3680⟩,⟨⟨Z1095,(R Z5751 u127 127),Z1095,Z1095⟩,⟨(R u118 Z1967 118),Z6873,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2936 113),Z7597,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4907,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z6160,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2219,(R (R Z7047 u10 10) u74 74),Z2219,Z2219⟩,(R Z3232 u55 55)⟩,⟨⟨Z616,(R Z5147 u127 127),Z616,Z616⟩,⟨(R u32 Z1580 32),Z6484,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z7229 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3521⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z5586 u127 127),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1821,Z6745,Z1821,Z1821⟩,⟨Z2645,(R Z7352 u89 89),Z2645,Z2645⟩,Z3759⟩,⟨⟨Z1177,Z5847,Z1177,Z1177⟩,⟨(R u119 Z2019 119),(R (R (R (R Z6906 u10 10) u70 70) u74 74) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2991,(R Z7640 u89 89),Z2991,Z2991⟩,Z4196⟩⟩,⟨⟨⟨Z353,Z4932,Z353,Z353⟩,⟨(R u96 Z1458 96),(R (R Z6202 u10 10) u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2239,(R Z7122 u89 89),Z2239,Z2239⟩,Z3326⟩,⟨⟨Z656,Z5224,Z656,Z656⟩,⟨(R u32 Z1636 32),Z6548,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),(R (R Z7249 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨Z999,Z5666,Z999,Z999⟩,⟨Z1857,Z6780,Z1857,Z1857⟩,⟨(R Z2680 u114 114),(R Z7436 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3823⟩,⟨⟨(R u32 Z1216 32),(R Z5872 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),(R Z6939 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3046 u115 115) u127 127),Z7665,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4763,Z184,Z184⟩,⟨Z1314,Z6006,Z1314,Z1314⟩,⟨Z2134,(R (R Z6982 u70 70) u89 89),Z2134,Z2134⟩,⟨Z3107,(R Z7732 u89 89),Z3107,Z3107⟩⟩,⟨⟨Z519,Z5066,Z519,Z519⟩,⟨Z1516,Z6288,Z1516,Z1516⟩,⟨(R u112 Z2287 112),(R (R Z7180 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433⟩,⟨⟨Z735,Z5303,Z735,Z735⟩,⟨(R u96 Z1658 96),Z6628,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),(R (R Z7280 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3653⟩,⟨⟨(R Z1064 u17 17),(R Z5731 u127 127),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1922 u117 117),(R Z6833 u89 89),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z7578 u89 89),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3868⟩⟩,⟨⟨⟨(R u2 Z258 2),(R Z4848 u127 127),(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1395,(R Z6072 u70 70),Z1395,Z1395⟩,⟨(R Z2184 u74 74),(R Z7014 u70 70),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3155 u117 117) u127 127),Z7816,(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨(R Z559 u67 67),Z5122,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z6440,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,(R (R Z7215 u10 10) u74 74),Z2335,Z2335⟩,Z3467⟩,⟨⟨Z775,(R Z5411 u127 127),Z775,Z775⟩,⟨Z1765,(R Z6718 u70 70),Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z7326,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3699⟩,⟨⟨(R u82 Z1122 82),Z5771,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1990,(R Z6888 u70 70),Z1990,Z1990⟩,⟨Z2959,Z7605,Z2959,Z2959⟩,Z3984⟩⟩,⟨⟨⟨Z330,Z4913,Z330,Z330⟩,⟨(R u32 Z1430 32),(R (R Z6174 u10 10) u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z7058,Z2226,Z2226⟩,(R Z3236 u55 55)⟩,⟨⟨Z622,Z5173,Z622,Z622⟩,⟨(R u96 Z1600 96),(R Z6504 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R (R Z7235 u10 10) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3528⟩,⟨⟨Z941,Z5644,Z941,Z941⟩,⟨Z1840,(R (R Z6752 u10 10) u74 74),Z1840,Z1840⟩,⟨(R (R Z2649 u50 50) u51 51),Z7361,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3763⟩,⟨⟨Z1185,Z5855,Z1185,Z1185⟩,⟨(R u48 Z2032 48),(R (R (R Z6910 u10 10) u70 70) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),Z7645,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4228⟩⟩,⟨⟨⟨Z365,(R Z4951 u127 127),Z365,Z365⟩,⟨Z1478,(R (R Z6209 u10 10) u74 74),Z1478,Z1478⟩,⟨(R u48 Z2248 48),Z7130,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3335⟩,⟨⟨Z665,Z5252,Z665,Z665⟩,⟨(R u32 Z1642 32),Z6568,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R (R Z7255 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3595⟩,⟨⟨(R u82 Z1017 82),(R Z5692 u127 127),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1866,(R Z6807 u89 89),Z1866,Z1866⟩,⟨(R u118 Z2774 118),(R Z7443 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3830⟩,⟨⟨(R u96 Z1229 96),Z5951,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R Z6962 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,Z7672,Z3052,Z3052⟩,(R Z4672 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4733,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u96 Z1241 96),Z5972,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z6969 u70 70),Z2084,Z2084⟩,⟨Z3074,(R Z7689 u89 89),Z3074,Z3074⟩⟩,⟨⟨Z385,(R Z5041 u127 127),Z385,Z385⟩,⟨Z1490,(R (R Z6228 u10 10) u74 74),Z1490,Z1490⟩,⟨(R u48 Z2260 48),Z7137,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3388⟩,⟨⟨Z679,Z5261,Z679,Z679⟩,⟨(R u96 Z1647 96),Z6576,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R (R Z7263 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3617⟩,⟨⟨Z1024,(R Z5704 u127 127),Z1024,Z1024⟩,⟨Z1885,Z6815,Z1885,Z1885⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7487,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4772,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 Z1351 82),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2142,(R (R Z6991 u70 70) u89 89),Z2142,Z2142⟩,⟨Z3115,Z7747,Z3115,Z3115⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5071,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z6310,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,(R (R Z7189 u10 10) u74 74),Z2313,Z2313⟩,Z3445⟩,⟨⟨Z746,(R Z5362 u127 127),Z746,Z746⟩,⟨Z1712,Z6648,Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R Z7296 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3665⟩,⟨⟨Z1071,Z5743,Z1071,Z1071⟩,⟨(R Z1950 u54 54),Z6853,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z7587 u89 89),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z3875⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z4897 u127 127),(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R Z1407 u89 89),(R Z6092 u70 70),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2201,(R (R Z7040 u10 10) u74 74),Z2201,Z2201⟩,Z3181⟩,⟨⟨Z565,Z5138,Z565,Z565⟩,⟨Z1572,Z6454,Z1572,Z1572⟩,⟨Z2342,(R (R Z7220 u10 10) u74 74),Z2342,Z2342⟩,Z3506⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5505 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,(R Z6730 u70 70),Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z7335,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3708⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),(R Z5785 u127 127),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨Z2007,(R Z6895 u70 70),Z2007,Z2007⟩,⟨Z2973,Z7616,Z2973,Z2973⟩,Z4080⟩⟩,⟨⟨⟨Z342,Z4922,Z342,Z342⟩,⟨(R u96 Z1445 96),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z7080,Z2232,Z2232⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z645,(R Z5189 u127 127),Z645,Z645⟩,⟨(R Z1624 u127 127),(R Z6532 u89 89),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2375 112),(R (R (R Z7240 u10 10) u74 74) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3553⟩,⟨⟨Z967,(R Z5652 u127 127),Z967,Z967⟩,⟨Z1847,(R (R Z6757 u10 10) u74 74),Z1847,Z1847⟩,⟨Z2672,Z7413,Z2672,Z2672⟩,Z3771⟩,⟨⟨Z1191,Z5864,Z1191,Z1191⟩,⟨(R u48 Z2044 48),(R Z6920 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,Z7652,Z3009,Z3009⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨Z141,Z4738,Z141,Z141⟩,⟨(R u96 Z1247 96),Z5992,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R Z6973 u70 70),Z2110,Z2110⟩,⟨Z3080,(R Z7695 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z405 u70 70),Z5057,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1506,Z6236,Z1506,Z1506⟩,⟨(R u112 Z2274 112),Z7156,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3395⟩,⟨⟨(R Z697 u10 10),Z5265,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1651 96),Z6596,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R (R Z7269 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3632⟩,⟨⟨(R u82 Z1029 82),Z5710,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6821,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 Z2823 119),Z7569,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4776,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1363,(R Z6044 u70 70),Z1363,Z1363⟩,⟨Z2164,(R Z7001 u70 70),Z2164,Z2164⟩,⟨Z3125,Z7770,Z3125,Z3125⟩⟩,⟨⟨Z542,(R Z5087 u127 127),Z542,Z542⟩,⟨(R u32 Z1533 32),Z6328,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R (R Z7193 u10 10) u74 74),Z2326,Z2326⟩,Z3452⟩,⟨⟨Z762,Z5375,Z762,Z762⟩,⟨(R u2 Z1730 2),Z6668,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2472 112),Z7305,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3672⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5748,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u118 Z1956 118),Z6860,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2927 113),Z7594,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3879⟩⟩,⟨⟨⟨Z309,Z4904,Z309,Z309⟩,⟨(R Z1412 u89 89),(R (R Z6104 u10 10) u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2208,(R (R Z7044 u10 10) u74 74),Z2208,Z2208⟩,(R u118 Z3192 118)⟩,⟨⟨(R Z612 u74 74),Z5144,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1577 32),Z6466,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R (R Z7226 u10 10) u74 74),Z2346,Z2346⟩,Z3514⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5541 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6740,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),Z7342,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩,⟨⟨(R Z1172 u55 55),(R Z5816 u127 127),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2016,(R (R (R Z6902 u10 10) u70 70) u74 74),Z2016,Z2016⟩,⟨Z2984,(R Z7635 u89 89),Z2984,Z2984⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4927,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1452 96),(R (R Z6198 u10 10) u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,Z7117,Z2236,Z2236⟩,Z3320⟩,⟨⟨Z651,Z5203,Z651,Z651⟩,⟨(R u32 Z1632 32),Z6542,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7246 u10 10) u74 74) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3560⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z5662 u127 127),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1853,(R (R Z6763 u10 10) u74 74),Z1853,Z1853⟩,⟨(R (R Z2676 u114 114) u115 115),Z7424,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3794⟩,⟨⟨(R u32 Z1206 32),(R Z5868 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),(R Z6934 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3029,Z7660,Z3029,Z3029⟩,(R Z4512 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4749,Z158,Z158⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6000,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2130,(R Z6979 u70 70),Z2130,Z2130⟩,⟨Z3103,(R Z7710 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5063,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1513 u89 89),Z6260,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3427⟩,⟨⟨(R Z721 u70 70),Z5280,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1655 96),Z6608,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R (R Z7275 u10 10) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3647⟩,⟨⟨Z1044,(R Z5716 u127 127),Z1044,Z1044⟩,⟨(R Z1918 u117 117),(R Z6830 u89 89),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z7575,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4782,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1380,(R Z6062 u70 70),Z1380,Z1380⟩,⟨Z2176,(R Z7009 u70 70),Z2176,Z2176⟩,⟨(R (R Z3152 u117 117) u127 127),Z7802,(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩⟩,⟨⟨Z550,Z5110,Z550,Z550⟩,⟨(R u96 Z1547 96),(R Z6408 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R (R Z7199 u10 10) u74 74),Z2332,Z2332⟩,Z3460⟩,⟨⟨Z772,Z5404,Z772,Z772⟩,⟨(R (R Z1761 u66 66) u114 114),Z6712,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2476 112),Z7323,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3683⟩,⟨⟨(R (R Z1117 u18 18) u54 54),(R Z5752 u127 127),(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,⟨(R Z1972 u70 70),Z6882,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R Z2942 u89 89),Z7598,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4910,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),Z6168,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,(R (R Z7050 u10 10) u74 74),Z2223,Z2223⟩,(R Z3233 u55 55)⟩,⟨⟨(R Z617 u74 74),Z5152,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1581 32),Z6488,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R (R Z7230 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3522⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z5597 u127 127),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1822,(R (R Z6748 u10 10) u74 74),Z1822,Z1822⟩,⟨Z2646,Z7354,Z2646,Z2646⟩,Z3760⟩,⟨⟨(R u119 Z1178 119),(R Z5849 u127 127),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2020 119),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2993 u114 114),(R Z7641 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4212⟩⟩,⟨⟨⟨Z354,Z4934,Z354,Z354⟩,⟨Z1466,(R (R Z6205 u10 10) u74 74),Z1466,Z1466⟩,⟨Z2240,(R Z7126 u89 89),Z2240,Z2240⟩,Z3328⟩,⟨⟨Z657,Z5236,Z657,Z657⟩,⟨(R u32 Z1637 32),Z6560,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2390 112),(R (R Z7250 u10 10) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3575⟩,⟨⟨Z1014,(R Z5671 u127 127),Z1014,Z1014⟩,⟨Z1859,(R Z6782 u89 89),Z1859,Z1859⟩,⟨(R u49 Z2698 49),(R Z7437 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3827⟩,⟨⟨(R u32 Z1218 32),(R Z5879 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R Z6945 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3047 u115 115) u127 127),Z7666,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4767 u127 127),Z185,Z185⟩,⟨(R (R Z1328 u10 10) u18 18),Z6008,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2135,(R (R Z6984 u70 70) u89 89),Z2135,Z2135⟩,⟨Z3108,Z7733,Z3108,Z3108⟩⟩,⟨⟨Z522,Z5067,Z522,Z522⟩,⟨(R Z1517 u89 89),Z6289,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2295,(R (R Z7181 u10 10) u74 74),Z2295,Z2295⟩,Z3434⟩,⟨⟨Z736,Z5304,Z736,Z736⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6630,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),(R (R Z7281 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3654⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5733,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1923 u117 117),(R Z6837 u89 89),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7579 u89 89),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3869⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4849,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1403,(R Z6074 u70 70),Z1403,Z1403⟩,⟨(R Z2185 u74 74),(R Z7015 u70 70),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3157 u117 117) u127 127),Z7817,(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩⟩,⟨⟨(R Z560 u67 67),Z5127,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),Z6444,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,(R (R (R Z7216 u10 10) u74 74) u89 89),Z2337,Z2337⟩,Z3498⟩,⟨⟨Z777,(R Z5414 u127 127),Z777,Z777⟩,⟨Z1770,(R Z6721 u70 70),Z1770,Z1770⟩,⟨(R u112 Z2480 112),Z7329,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3701⟩,⟨⟨(R u118 Z1125 118),(R Z5773 u127 127),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1999,(R Z6889 u70 70),Z1999,Z1999⟩,⟨Z2962,Z7609,Z2962,Z2962⟩,Z4052⟩⟩,⟨⟨⟨Z334,Z4915,Z334,Z334⟩,⟨(R u32 Z1431 32),(R (R Z6176 u10 10) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,Z7061,Z2228,Z2228⟩,Z3264⟩,⟨⟨Z628,Z5183,Z628,Z628⟩,⟨(R u96 Z1601 96),(R Z6508 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R (R Z7236 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3531⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5645,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1843,(R (R (R Z6753 u10 10) u74 74) u89 89),Z1843,Z1843⟩,⟨(R (R Z2650 u50 50) u51 51),Z7362,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3764⟩,⟨⟨Z1186,(R Z5856 u127 127),Z1186,Z1186⟩,⟨(R u48 Z2035 48),(R (R (R Z6911 u10 10) u70 70) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),Z7646,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4232⟩⟩,⟨⟨⟨Z366,(R Z5001 u127 127),Z366,Z366⟩,⟨Z1483,(R (R Z6212 u10 10) u74 74),Z1483,Z1483⟩,⟨(R u48 Z2253 48),Z7131,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3337⟩,⟨⟨Z666,Z5253,Z666,Z666⟩,⟨(R u96 Z1643 96),Z6569,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R (R Z7256 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3613⟩,⟨⟨(R u82 Z1018 82),Z5693,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1869,Z6808,Z1869,Z1869⟩,⟨(R u118 Z2775 118),Z7446,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3831⟩,⟨⟨(R u96 Z1232 96),(R Z5954 u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R Z6963 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,Z7677,Z3054,Z3054⟩,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24831 ok24831)
