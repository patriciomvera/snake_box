import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34911 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3342715) (lf 137447141310514) (lf 286731)) (node (lf 128105521160359) (lf 8855220874082240544808) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583965201) (lf 127554154201108) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 891789696731480076) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7527046286980976582788) (lf 1144014369366392867) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 29140480991253) (lf 9150666020136072118318) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 141301337702450) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245789) (lf 9530015758) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 117659959279768) (lf 6641539518842936737816) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124061) (lf 9150666034429723279432) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 5239505895649074839560) (lf 8523603999) (lf 8523603999)) (node (lf 3162395) (lf 1044943972181000212) (lf 3162395) (lf 3162395))) (node (node (lf 14966579343) (lf 9297996768450533867548) (lf 14966579343) (lf 14966579343)) (node (lf 11953868503918762827842) (lf 1157560353292206088) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 132506789159081) (lf 1125974681821151240) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342663) (lf 747687701452734500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188989886728896521) (lf 774698303698001936) (lf 13288128580) (lf 1188989886728896521)) (node (lf 1425580) (lf 7896107275837910876200) (lf 1425580) (lf 1425580)) (node (lf 1522266157846519874) (lf 141297579343898) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372058511608756486326) (lf 9224317869750525509644) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 113811198828687) (lf 6862891436130552741904) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508531) (lf 9297996782744185028662) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564368537) (lf 557089) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 135249460641806) (lf 1056895) (lf 1056895))) (node (node (lf 50029725442059) (lf 9371765728147973521432) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091053) (lf 9298239990318203011150) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 693629111150739464) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 16778215444) (lf 3309861) (lf 3309861))) (node (node (lf 10773132750418941878306) (lf 9372062967922403770396) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 126457663258823) (lf 1157540562351046668) (lf 126457663258823) (lf 126457663258823)) (node (lf 7181295663) (lf 6051171644292049518604) (lf 7181295663) (lf 7181295663)) (node (lf 3375457) (lf 1044925280483311652) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900812294652559497) (lf 810733698323603484) (lf 1126034055449444420) (lf 900812294652559497)) (node (lf 11879702671) (lf 9372026945722454507560) (lf 11879702671) (lf 11879702671)) (node (lf 46734814781461) (lf 90170758561828) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302006923448) (lf 6051225688587089690638) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97316511015053) (lf 7379508356586416799760) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 9372062982216054931510) (lf 3825655833) (lf 3825655833)) (node (lf 14967070875) (lf 17248600134) (lf 14967070875) (lf 14967070875)) (node (lf 3293443) (lf 90164517175316) (lf 3293443) (lf 3293443))) (node (node (lf 120409073901723) (lf 7379409283991684235292) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 9298239996915272777818) (lf 12819292335) (lf 12819292335)) (node (lf 876611) (lf 7305604282303086018568) (lf 876611) (lf 876611)) (node (lf 3162419) (lf 9076545766473557393434) (lf 3162419) (lf 3162419))) (node (node (lf 1026919682631049348) (lf 7822230222052832739358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 972891882211819656) (lf 747686058359308302) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443662547) (lf 1098955282677137420) (lf 16443662547) (lf 16443662547)) (node (lf 3211631) (lf 127554355527716) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9887797121271134789642) (lf 963862685005930536) (lf 9076897078030818508882) (lf 9887797121271134789642)) (node (lf 16174686383) (lf 7896026214343152943150) (lf 16174686383) (lf 16174686383)) (node (lf 52232641470535) (lf 91270270189606) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204713140443) (lf 9076536752677232869390) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1243039678521868309) (lf 9371900831738748370960) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622809) (lf 9371927876426256826426) (lf 16711622809) (lf 16711622809)) (node (lf 16980353243) (lf 1157559260223012968) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 4563812372) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084556) (lf 6862972507520915324956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105535) (lf 738678858701897736) (lf 2105535) (lf 2105535)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 1125984577425801242) (lf 3408193) (lf 3408193))) (node (node (lf 31338833174565) (lf 7896134291938117009438) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1157562552718147598) (lf 1695823) (lf 1695823)) (node (lf 139104664461525) (lf 90169349013516) (lf 139104664461525) (lf 139104664461525)) (node (lf 3277175) (lf 1098969576328691750) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1196164) (lf 3473789) (lf 1098987168514752562) (lf 1196164)) (node (lf 101716168319113) (lf 7822230227550390878248) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448465) (lf 1056788) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 1098955282677530636) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 43431850270731) (lf 927853678659469347) (lf 43431850270731) (lf 43431850270731)) (node (lf 93089501971846011145191444) (lf 7822320306140008218676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401625) (lf 2105394) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 8560181040999756775438) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028833030774792) (lf 8043492068447412797464) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 9372081006510169096264) (lf 8389107765) (lf 8389107765)) (node (lf 14967070879) (lf 7305541231908302716936) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 1126008766681628692) (lf 3375389) (lf 3375389))) (node (node (lf 270365) (lf 8043681221830785957916) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 88520081440780) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 9002956938666584981512) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162451) (lf 8560036937906308562980) (lf 3162451) (lf 3162451)))) (node (node (node (lf 110510650499205) (lf 900799095143424016) (lf 1044950569250865220) (lf 110510650499205)) (node (lf 1351112876781576228) (lf 8855364989270316662824) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 120410953375891) (lf 945844442769276954) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 137448349712396) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113261375897743) (lf 9371648630159615164432) (lf 113261375897743) (lf 113261375897743)) (node (lf 65424633258023) (lf 9371864823832450269238) (lf 65424633258023) (lf 65424633258023)) (node (lf 9150562459341049888920) (lf 134148203773985) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105599) (lf 747682203089190932) (lf 2105599) (lf 2105599))) (node (node (lf 50031738707979) (lf 7600959361861928157208) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341807) (lf 9150666041026793046100) (lf 4228341807) (lf 4228341807)) (node (lf 2105567) (lf 74771354255368) (lf 2105567) (lf 2105567)) (node (lf 3260711) (lf 6125057707475405668378) (lf 3260711) (lf 3260711))) (node (node (lf 99517413531813) (lf 7379454321087469649950) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 10805673996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648386740366983214) (lf 7748272099076415275020) (lf 1648386740366983214) (lf 1648386740366983214)) (node (lf 3514795) (lf 1125990074983940132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 1080949679992365084) (lf 9224317901636362715206) (lf 1155085)) (node (lf 855780697969049742) (lf 9371765739143089799212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974726248130400518164) (lf 11006148641) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979483) (lf 7305604285601620901902) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6493974569610265067656) (lf 8043618164838932889616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 9150485882748046737466) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 1126008769299300422) (lf 16846119067) (lf 16846119067)) (node (lf 3416479) (lf 11006148628) (lf 3416479) (lf 3416479))) (node (node (lf 981886983952629915) (lf 8855148809891132719132) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 9298276037806919712880) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 9224065665972369047560) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 945840589646479386) (lf 3326259) (lf 3326259))) (node (node (lf 1324083581899038754) (lf 7379535385880762466334) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1044953874766045320) (lf 88520216051726) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1126035163149394130) (lf 6125012663782550487052) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3309935) (lf 135250937036836) (lf 3309935) (lf 3309935)))) (node (node (node (lf 95118293082253) (lf 1080958476085461027) (lf 137454523727976) (lf 95118293082253)) (node (lf 11879653521) (lf 9371783754641110941742) (lf 11879653521) (lf 11879653521)) (node (lf 119311441748167) (lf 1157540564095877158) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663513306) (lf 9076545759876487626766) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12282175635) (lf 9372080975723843518480) (lf 12282175635) (lf 12282175635)) (node (lf 34638576115739) (lf 9372080998813587701818) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 16375881844) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 409620) (lf 3457297) (lf 3457297))) (node (node (lf 1302559) (lf 7822230220953321111580) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 88519813398536) (lf 2105533) (lf 2105533)) (node (lf 66528037642281) (lf 891787497708077064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 9224263834251578359834) (lf 3522881) (lf 3522881))) (node (node (lf 57727112241161) (lf 8043735266125826129950) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 91270269943828) (lf 14966972615) (lf 14966972615)) (node (lf 9298276040563618513076) (lf 747674508521160716) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3408249) (lf 115459861659686) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 90169349832837) (lf 3383707) (lf 1098993765584617522) (lf 90169349832837)) (node (lf 6789194545579406164104) (lf 9371765736944066543656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948553) (lf 141303619682324) (lf 16174948553) (lf 16174948553)) (node (lf 140204310323383) (lf 8560181039900245147660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 43433863667727) (lf 1144052852273938467) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 8855392017465150701620) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973286937) (lf 141304022384690) (lf 5973286937) (lf 5973286937)) (node (lf 8523800671) (lf 8560235084195285319694) (lf 8523800671) (lf 8523800671))) (node (node (lf 14564139161) (lf 7379454317788934766616) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 9298276018015710412876) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 639585915219591176) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 1108000964973576212) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 8855392004271011168284) (lf 1319069) (lf 1319069)) (node (lf 1468216364308684866) (lf 747686058225090572) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1007723) (lf 9003056017858387312648) (lf 1007723) (lf 1007723)) (node (lf 3293523) (lf 90164517290020) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92919001391241) (lf 963849490866135056) (lf 1126015363751493700) (lf 92919001391241)) (node (lf 11879686285) (lf 8855392010868080934952) (lf 11879686285) (lf 11879686285)) (node (lf 1089988771796639890) (lf 17248239642) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775554777) (lf 78069889138702) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 44531361898509) (lf 7822131135164449013776) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577405111) (lf 9150539923744552026166) (lf 16577405111) (lf 16577405111)) (node (lf 12765696389844770185242) (lf 141303753916484) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3162371) (lf 945840589646282772) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426366930954) (lf 9371864807339775852568) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 9372081013107238862932) (lf 4228309023) (lf 4228309023)) (node (lf 2105565) (lf 9126969352) (lf 2105565) (lf 2105565)) (node (lf 3408169) (lf 8560027925209495666714) (lf 3408169) (lf 3408169))) (node (node (lf 125906229469349) (lf 8043555122140730982430) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 1157560353560641548) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161841) (lf 9076437672385918910476) (lf 7584161841) (lf 7584161841)) (node (lf 3228003) (lf 9002902910864219226148) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42334217674763) (lf 837756396606275614) (lf 137452242026566) (lf 42334217674763)) (node (lf 3288702993) (lf 9150666019036560490540) (lf 3288702993) (lf 3288702993)) (node (lf 120960776315090) (lf 1157559255659610148) (lf 120960776315090) (lf 120960776315090)) (node (lf 68727731871803) (lf 9002704740385986658318) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1269907) (lf 8043681215233716191248) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 8043735281518988918842) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 17248698450) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 91262820859924) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 6641584557038233780252) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 10805583892) (lf 516153) (lf 516153)) (node (lf 15638241445) (lf 7748371176069194350600) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 1107970178647736346) (lf 3359031) (lf 3359031))) (node (node (lf 127005338443943) (lf 8043618172535514284062) (lf 127005338443943) (lf 127005338443943)) (node (lf 1786060) (lf 945844441963970574) (lf 1786060) (lf 1786060)) (node (lf 66528305913909) (lf 7748326142271943819276) (lf 66528305913909) (lf 66528305913909)) (node (lf 3457393) (lf 9224480012531250675748) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112710479093893) (lf 963865983540641827) (lf 137455329034356) (lf 112710479093893)) (node (lf 32439284441139) (lf 7896134300734210031662) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384967) (lf 1157559255793827878) (lf 14564384967) (lf 14564384967)) (node (lf 1135045111048782010) (lf 1044913185855258638) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14429905049) (lf 7379400274593406222360) (lf 14429905049) (lf 14429905049)) (node (lf 16845873339) (lf 9298086864632337252424) (lf 16845873339) (lf 16845873339)) (node (lf 1826911) (lf 16778215457) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 108856349327380) (lf 3277077) (lf 3277077))) (node (node (lf 10551816850933027127310) (lf 7822239228152575868956) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1450145) (lf 945844441561317384) (lf 1450145) (lf 1450145)) (node (lf 1621361844068098088) (lf 1098953083654127624) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260741) (lf 127553684439066) (lf 3260741) (lf 3260741))) (node (node (lf 89464347826477860678582280) (lf 9298140884738121613342) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 999913480378695822) (lf 4563673108) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9298276040562678857908) (lf 76970377756684) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3506553) (lf 135251071254566) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 40134926016521) (lf 702640709056036880) (lf 16509747250) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 8855274917277769089064) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50033618231379) (lf 738678859909857306) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363702) (lf 8560235083095773691916) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9961593105864873598986) (lf 7379382255796850196496) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134153036538020) (lf 9298122882434240004148) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711885015) (lf 115459526115396) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 9224317870850037137422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 17044376608779) (lf 7822203197156533583896) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058221) (lf 9150548944137946316878) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 7305550239107557474312) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 1108013059601661972) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 9150566931048665137180) (lf 319523) (lf 319523)) (node (lf 127007486189767) (lf 88520081833996) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523751471) (lf 135249057988616) (lf 8523751471) (lf 8523751471)) (node (lf 3359063) (lf 11006263332) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756688309946753156) (lf 756688304778575896) (lf 16375513156) (lf 756688309946753156)) (node (lf 846773498580074636) (lf 9150548923247225389096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48933972369477) (lf 1157562553523453978) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641107641) (lf 9529622542) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82209907429036952849072140) (lf 7822176171160722800656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 9371927874227233570870) (lf 16577388711) (lf 16577388711)) (node (lf 14832853147) (lf 1157552660871446598) (lf 14832853147) (lf 14832853147)) (node (lf 3227907) (lf 1107970178647539732) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 6346391615862070296604) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 9372026971011221946454) (lf 12819325111) (lf 12819325111)) (node (lf 1777825) (lf 6051225685288554807304) (lf 1777825) (lf 1777825)) (node (lf 3391789) (lf 9224110711864247484442) (lf 3391789) (lf 3391789))) (node (node (lf 810742502202318980) (lf 8043564129339985739806) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 119310502125705) (lf 88520215658510) (lf 119310502125705) (lf 119310502125705)) (node (lf 140753663295664) (lf 76970377510924) (lf 140753663295664) (lf 140753663295664)) (node (lf 3178857) (lf 115459727441956) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42334217805837) (lf 981871586225709086) (lf 9076843034835289964626) (lf 42334217805837)) (node (lf 7583703057) (lf 7379508373079091216430) (lf 7583703057) (lf 7583703057)) (node (lf 134155184308437) (lf 91262820859937) (lf 134155184308437) (lf 134155184308437)) (node (lf 67627146502203) (lf 7748371179367729233934) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 46731190542357) (lf 9371864802941729341456) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 9371909862027747311674) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 1157560358258262098) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 11140382740) (lf 3293449) (lf 3293449))) (node (node (lf 85837127537679366701088780) (lf 8043537106642709839900) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 725157614459142152) (lf 1564861) (lf 1564861)) (node (lf 15638257863) (lf 9076536749378697986056) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 1044919782925172762) (lf 3506491) (lf 3506491))) (node (node (lf 126455515512999) (lf 9371783745845017919518) (lf 126455515512999) (lf 126455515512999)) (node (lf 1495245659191222284) (lf 17248141326) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104664576213) (lf 738667309266403340) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309941) (lf 891803990382641190) (lf 3309941) (lf 3309941)))) (node (node (node (lf 918820095555379332) (lf 1135002771930857507) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1378133375436873762) (lf 9371873826633658515502) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 135804116164807) (lf 17247535154) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619388) (lf 1125977980355887118) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429905055) (lf 8855139800492854706200) (lf 14429905055) (lf 14429905055)) (node (lf 1126004373065261210) (lf 9150539933640156676168) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054863) (lf 1157560360539963508) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 134148203773972) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613844549646) (lf 7822257242551085383708) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 565315) (lf 10805641224) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 1044909887320522760) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211591) (lf 137449289236506) (lf 3211591) (lf 3211591))) (node (node (lf 92919941079177) (lf 7379481348182792060968) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965261) (lf 141300532297748) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 9395650572) (lf 66528440148023) (lf 66528440148023)) (node (lf 3219847) (lf 127550328700978) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548875) (lf 3375485) (lf 945864778902454322) (lf 548875)) (node (lf 128104447402121) (lf 9150368779262130241576) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448525) (lf 141302814277652) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 945832893065232396) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1171471) (lf 1144014369366499382) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 9298276001523035996206) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 127554154201138) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 1098956382189158414) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117659959279762) (lf 6862900447727854010392) (lf 117659959279762) (lf 117659959279762)) (node (lf 8389107771) (lf 9298239987019668127816) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 6051162634893771505672) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 13288128532) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140627843104910) (lf 9371783744745506291740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459208065542299714) (lf 1125988426656464904) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 136904835670185) (lf 108860778528776) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391821) (lf 747687702660694052) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188989886728962057) (lf 783705503086960656) (lf 1098987168514752580) (lf 1188989886728962057)) (node (lf 1523884) (lf 9371846801737359360040) (lf 1523884) (lf 1523884)) (node (lf 120410953392339) (lf 88521021358106) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 127552744914956) (lf 2039929) (lf 2039929))) (node (node (lf 95668115996815) (lf 7379400270195359711248) (lf 95668115996815) (lf 95668115996815)) (node (lf 65424767508519) (lf 8855337975369133785142) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885001) (lf 1318980) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 137448483930126) (lf 1056893) (lf 1056893))) (node (node (lf 50031738724379) (lf 7379535382582227583000) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 9298276019115222040654) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 738665108095533064) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 1108019656671526932) (lf 3326245) (lf 3326245))) (node (node (lf 1315075283132653602) (lf 9372080982320913285148) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 126458200129735) (lf 1044923633632083980) (lf 126458200129735) (lf 126458200129735)) (node (lf 8523472943) (lf 6124958620587021942796) (lf 8523472943) (lf 8523472943)) (node (lf 3408225) (lf 11006410788) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006739467) (lf 819740897712562204) (lf 1126035154961088580) (lf 1006739467)) (node (lf 12819226791) (lf 9372062974519473537064) (lf 12819226791) (lf 12819226791)) (node (lf 64327135158293) (lf 891802896977936420) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854496202495295672) (lf 6125012664882062114830) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 97316511015049) (lf 7822230214356251344912) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639543) (lf 9372080996614564446262) (lf 8120639543) (lf 8120639543)) (node (lf 16846119123) (lf 1098987171535028294) (lf 16846119123) (lf 16846119123)) (node (lf 3318163) (lf 891802890870751252) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 7822131141761518780444) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292319) (lf 9372026973210245202010) (lf 12819292319) (lf 12819292319)) (node (lf 876579) (lf 8559982879317617229832) (lf 876579) (lf 876579)) (node (lf 3195187) (lf 9224119719063502241818) (lf 3195187) (lf 3195187))) (node (node (lf 1368103) (lf 8043591150937750011934) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747592) (lf 1157516373229092878) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846348531) (lf 1107962482066096140) (lf 16846348531) (lf 16846348531)) (node (lf 3244399) (lf 9076843009546522525732) (lf 3244399) (lf 3244399)))) (node (node (node (lf 86321394720901) (lf 1080956277062172707) (lf 9224471030620763357266) (lf 86321394720901)) (node (lf 11879686313) (lf 9150404811357684154414) (lf 11879686313) (lf 11879686313)) (node (lf 65427317907539) (lf 891803996489564198) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067032763) (lf 9224110705267177717774) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1243039680132481045) (lf 9372026932528314974224) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9150418326558640242840) (lf 9150666026733141884986) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832853149) (lf 1157560359734657128) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 108856349179924) (lf 3244303) (lf 3244303))) (node (node (lf 990895282853224602) (lf 7379481341585722294300) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548473) (lf 747686057956655112) (lf 1548473) (lf 1548473)) (node (lf 1108013067185733798) (lf 91268592222216) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3440961) (lf 8560181047596826542106) (lf 3440961) (lf 3440961))) (node (node (lf 22542605918217) (lf 8855364983772758523934) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181903) (lf 88521021014036) (lf 5302181903) (lf 5302181903)) (node (lf 139104664461493) (lf 9076536751577721241612) (lf 139104664461493) (lf 139104664461493)) (node (lf 3309943) (lf 1125991174495567910) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 9463472261) (lf 3506557) (lf 1126008766681628722) (lf 9463472261)) (node (lf 128105521160357) (lf 7379517376979811090472) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432137) (lf 2105364) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421719) (lf 1107962482066489356) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 25840603766799) (lf 1144034160575987747) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 7822338320538517733428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120901717) (lf 141303619682354) (lf 8120901717) (lf 8120901717)) (node (lf 8523833463) (lf 108861181181966) (lf 8523833463) (lf 8523833463))) (node (node (lf 84628054252200188107194376) (lf 9150296712871999160344) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 9371900864724097204300) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 8559919828922833928200) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 1044950569250865172) (lf 3391773) (lf 3391773))) (node (node (lf 270361) (lf 9371846795140289593372) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 725164211797442572) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150634525732254580904) (lf 9076743914961557405704) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195219) (lf 91270471270436) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92919001325701) (lf 900799095143686160) (lf 14093533252) (lf 92919001325701)) (node (lf 1351112876781576204) (lf 9150512894450206359592) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 133605361344659) (lf 1157540563290570778) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445145505848) (lf 693632409685622798) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187857) (lf 6862900443329807499280) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570728486) (lf 7896134305132256542774) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1794139) (lf 134151224066116) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 84665750994964) (lf 2105597) (lf 2105597))) (node (node (lf 10404224882845128286218) (lf 7822320290746845429784) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341791) (lf 9298239993616737894484) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 891787497707831304) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 738675004639838234) (lf 3309863) (lf 3309863))) (node (node (lf 95119098552453) (lf 7822176178857304195102) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 17248124940) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386739964330030) (lf 8559928838321111941132) (lf 1648386739964330030) (lf 1648386739964330030)) (node (lf 3539297) (lf 7748524313849688014884) (lf 3539297) (lf 3539297)))) (node (node (node (lf 15944059559947) (lf 1134992876326117404) (lf 127556637229126) (lf 15944059559947)) (node (lf 3288719377) (lf 8043618180232095678508) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771155) (lf 11007172644) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979451) (lf 7748326143371455447054) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 9371783738148436525072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 7896134307331279798330) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 1157562556476244038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 1098968476816801812) (lf 3449251) (lf 3449251))) (node (node (lf 981886983818403986) (lf 9150296715071022415900) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 9372063014101892137072) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 1044919782925025306) (lf 3391797) (lf 3391797))) (node (node (lf 1324087979945549858) (lf 7527109338470707314718) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14698537165) (lf 141296774184974) (lf 14698537165) (lf 14698537165)) (node (lf 2007157) (lf 693631311784656908) (lf 2007157) (lf 2007157)) (node (lf 3342703) (lf 137449960325156) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112710479126669) (lf 810743593928343587) (lf 9076897090125446414440) (lf 112710479126669)) (node (lf 16174686377) (lf 7600959373956556062766) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415315) (lf 1157552658723962918) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663513274) (lf 78069889384462) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14429659283) (lf 5829873772398985314328) (lf 14429659283) (lf 14429659283)) (node (lf 67623924949019) (lf 9371864833728054919240) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353229) (lf 17248977012) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 134148203626516) (lf 3490065) (lf 3490065))) (node (node (lf 34636696870927) (lf 8043591149838238384156) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 141296371531784) (lf 1515697) (lf 1515697)) (node (lf 62129453998121) (lf 945830694041829384) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 115459056353306) (lf 3547567) (lf 3547567))) (node (node (lf 26940786647049) (lf 8043744273325080887326) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165199) (lf 141298384551956) (lf 13893165199) (lf 13893165199)) (node (lf 9298276040563618382004) (lf 8560036924712169029644) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3424633) (lf 9002956955159259398182) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1122313) (lf 3506559) (lf 15570108466) (lf 1122313)) (node (lf 8560118009301034123428) (lf 7379535391378320605224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399313) (lf 135250735710228) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 108861046964236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961448981879765196810) (lf 5756068777307456864272) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1098981675520925860) (lf 9150539922645040398388) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 108862456250436) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 115458251046926) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007049) (lf 7822176175558769311768) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107373) (lf 9372062994310682837068) (lf 12685107373) (lf 12685107373)) (node (lf 14966972575) (lf 5682236760618164142088) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 1126015363751493652) (lf 3359007) (lf 3359007))) (node (node (lf 1319065) (lf 9371900838335818137628) (lf 1319065) (lf 1319065)) (node (lf 1468220762355195970) (lf 1157516373094875148) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523751531) (lf 9076842994153359736840) (lf 8523751531) (lf 8523751531)) (node (lf 3342675) (lf 891802890870865956) (lf 3342675) (lf 3342675)))) (node (node (node (lf 110511187435657) (lf 1080943082922598416) (lf 15570108484) (lf 110511187435657)) (node (lf 12684992677) (lf 9150539916047970631720) (lf 12684992677) (lf 12684992677)) (node (lf 1089990970819895442) (lf 1098966830100152346) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775554745) (lf 891790796242714638) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175854089) (lf 7895918111459421437968) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292327) (lf 9371900852629469298742) (lf 12819292327) (lf 12819292327)) (node (lf 14832853203) (lf 945864784204152902) (lf 14832853203) (lf 14832853203)) (node (lf 3187075) (lf 1044919782924828692) (lf 3187075) (lf 3187075))) (node (node (lf 10404369013426501148682) (lf 9371900836136794882072) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 9298140915524447191126) (lf 8523341879) (lf 8523341879)) (node (lf 1810593) (lf 1098953083653881864) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 90170288537626) (lf 3424553) (lf 3424553))) (node (node (lf 125905424130181) (lf 7379481342685233922078) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166948361) (lf 1125988426924900364) (lf 48933166948361) (lf 48933166948361)) (node (lf 13577380161131920359472) (lf 693631310173995020) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3260771) (lf 9076689887159191650340) (lf 3260771) (lf 3260771)))) (node (node (node (lf 24740957921293) (lf 900806791724818462) (lf 9224480031222948347974) (lf 24740957921293)) (node (lf 7583703085) (lf 9372026947921477763116) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269854716114) (lf 1157560355171254308) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243630683) (lf 6125057700878335901710) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1728659) (lf 9150485859658302554128) (lf 1728659) (lf 1728659)) (node (lf 12416639129) (lf 9371900854828492554298) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 1098993765584617505) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 91264028819476) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025429) (lf 6862945485923151052828) (lf 33537051025429) (lf 33537051025429)) (node (lf 516145) (lf 2105377) (lf 516145) (lf 516145)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 1125984577425653786) (lf 3522871) (lf 3522871))) (node (node (lf 127005875314855) (lf 8855274911780210950174) (lf 127005875314855) (lf 127005875314855)) (node (lf 1786062) (lf 1157540562485264398) (lf 1786062) (lf 1786062)) (node (lf 68727329169461) (lf 84671790792716) (lf 68727329169461) (lf 68727329169461)) (node (lf 3482023) (lf 91264028917798) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552835717) (lf 981880382318559267) (lf 137455463252086) (lf 112711552835717)) (node (lf 11289668611578937106466) (lf 8855364992568851546158) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16577667287) (lf 1157560355305472038) (lf 16577667287) (lf 16577667287)) (node (lf 1144052310303523002) (lf 9529868302) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 12282224787) (lf 7600761203478323494936) (lf 12282224787) (lf 12282224787)) (node (lf 12819325083) (lf 9371873840927309676616) (lf 12819325083) (lf 12819325083)) (node (lf 6376087639) (lf 16778535034) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 115454224400404) (lf 3293461) (lf 3293461))) (node (node (lf 10551960966121102983182) (lf 7896026204447548293148) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105521) (lf 1044923633363648520) (lf 2105521) (lf 2105521)) (node (lf 1621357445551554600) (lf 1107960283043086344) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293509) (lf 9224416956638909235226) (lf 3293509) (lf 3293509))) (node (node (lf 89464347826477860678565896) (lf 9371927861033094037534) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965263) (lf 10805084180) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 891789696731332620) (lf 2023543) (lf 2023543)) (node (lf 3539321) (lf 137450094542886) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 40134926082057) (lf 711647908310794256) (lf 16778215474) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 9150422822457658785832) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12470404365078758056002) (lf 747686059164614682) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9372063017957968232630) (lf 115458116829196) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 96217938927759) (lf 8043465042451602014224) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 9372026952319524274228) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384921) (lf 141301337702468) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118423230) (lf 127552879132686) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 32437673631771) (lf 7379508360984463310872) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 9298122896727891165262) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 8559928836122088685576) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 1126027458379579412) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 9298140883638609985564) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 141296639967244) (lf 127008023060679) (lf 127008023060679)) (node (lf 7583948847) (lf 137448081276936) (lf 7583948847) (lf 7583948847)) (node (lf 3424599) (lf 1125990074983792676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900803498022609028) (lf 900803493190197272) (lf 16509747268) (lf 900803498022609028)) (node (lf 1433647) (lf 9371909852132142661672) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 747687708901818404) (lf 51132995625029) (lf 51132995625029)) (node (lf 136904835801273) (lf 1098956382188765198) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 82209907429036952849072136) (lf 9371720687753653223440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 9150666024534118629430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070931) (lf 13288128545) (lf 14967070931) (lf 14967070931)) (node (lf 3252619) (lf 1125984577425457172) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 6641539521041959993372) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 9298276023513268551766) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 6125012661583527231496) (lf 2105553) (lf 2105553)) (node (lf 3440941) (lf 747682203894595610) (lf 3440941) (lf 3440941))) (node (node (lf 1026919682631073957) (lf 8855220868584682405918) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595147913) (lf 141296773791758) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153054011328954544) (lf 945832893064839180) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3211625) (lf 9002956954059747770404) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9887652997286160605194) (lf 1080950779503992862) (lf 134154512400466) (lf 9887652997286160605194)) (node (lf 11879702701) (lf 7600869301964008489006) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 91270270042150) (lf 1761367) (lf 1761367)) (node (lf 13946306041455445885018) (lf 8560027918612425900046) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 46732801155093) (lf 7896134284241535614992) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 8855419042361449857082) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 1126015366369067090) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 1098969576328445972) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280076) (lf 9371702679952213475356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 88519813005320) (lf 1564857) (lf 1564857)) (node (lf 15638257831) (lf 9224110701968642834440) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 10335322138) (lf 3522875) (lf 3522875))) (node (node (lf 126456052383911) (lf 7600959365160463040542) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027432077) (lf 1098966829294845966) (lf 14027432077) (lf 14027432077)) (node (lf 139104933028053) (lf 7305649320498383061004) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342709) (lf 945847186716393510) (lf 3342709) (lf 3342709)))) (node (node (node (lf 918828891648401540) (lf 1144009971319816227) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 108862456250418) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 891790796243107854) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100066162573458) (lf 9371648634557661675544) (lf 100066162573458) (lf 100066162573458)) (node (lf 1548349) (lf 8855401035659521736776) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 1157562559563251828) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 135247849619476) (lf 3473689) (lf 3473689))) (node (node (lf 10671579279) (lf 8043618171436002656284) (lf 10671579279) (lf 10671579279)) (node (lf 581699) (lf 17248092168) (lf 581699) (lf 581699)) (node (lf 128108474212521) (lf 9127362568) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227975) (lf 9076897047244492931098) (lf 3227975) (lf 3227975))) (node (node (lf 128104447402149) (lf 7600842277067709333544) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448785) (lf 115454224113684) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 1098955282677383180) (lf 69826975031351) (lf 69826975031351)) (node (lf 3244411) (lf 557106) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 141841429446666) (lf 3391869) (lf 1044943972181000242) (lf 141841429446666)) (node (lf 97318121808009) (lf 9371729708147047514152) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448521) (lf 270356) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 1044912086343778316) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17043571204107) (lf 1080973869248479267) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987412501) (lf 9372062977818008420398) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 141302814277682) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606779068) (lf 1107963581578117134) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1253401) (lf 7379409281792660979736) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 9372026963314640552008) (lf 4094074925) (lf 4094074925)) (node (lf 14967070927) (lf 6124949611188743929864) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 1098987168514752532) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 7527172387765978988572) (lf 1318945) (lf 1318945)) (node (lf 1459212463588810818) (lf 725157614727577612) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9150666052579048063176) (lf 8560235080896750436360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457357) (lf 7305658340891777351716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 84122371432581) (lf 810727101253836816) (lf 1107994367903711300) (lf 84122371432581)) (node (lf 1523886) (lf 9371864816135868874792) (lf 1523886) (lf 1523886)) (node (lf 133605092925651) (lf 891801247240732698) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440393833) (lf 134149814779916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 113260302041231) (lf 7822122127965194256400) (lf 113260302041231) (lf 113260302041231)) (node (lf 34638307680295) (lf 9150485880549023481910) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 1056836) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 9076897040647423164430) (lf 1056889) (lf 1056889))) (node (node (lf 32437673615371) (lf 8043618169236979400728) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564735) (lf 9372062995410194464846) (lf 1564735) (lf 1564735)) (node (lf 1827033) (lf 747672307484491784) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 1126034055449444372) (lf 3162407) (lf 3162407))) (node (node (lf 1315079681179164706) (lf 6420223629252828135454) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 126458200178887) (lf 1157552656979132428) (lf 126458200178887) (lf 126458200178887)) (node (lf 1648386740367212622) (lf 639588116256112652) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 3440993) (lf 1098968476817063972) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1812045835) (lf 900805692213190684) (lf 115462009143366) (lf 1812045835)) (node (lf 11745419407) (lf 9372080988917983051816) (lf 11745419407) (lf 11745419407)) (node (lf 64327135043605) (lf 1157533966891794468) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 693632411296284686) (lf 2056315) (lf 2056315))) (node (node (lf 97316510998665) (lf 7379517363785671557136) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639449) (lf 8043681238323460374586) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 1157559257941311558) (lf 14698569883) (lf 14698569883)) (node (lf 3326211) (lf 945846087204503572) (lf 3326211) (lf 3326211))) (node (node (lf 837756402579759250) (lf 7895918118056491204636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325175) (lf 9298276025712291807322) (lf 17114325175) (lf 17114325175)) (node (lf 194620672196642) (lf 84671522357256) (lf 194620672196642) (lf 194620672196642)) (node (lf 3277107) (lf 84666959151130) (lf 3277107) (lf 3277107))) (node (node (lf 30239724216359) (lf 6863008537417445982238) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296258696) (lf 88520215904270) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577880275) (lf 1125976880844013580) (lf 16577880275) (lf 16577880275)) (node (lf 3260783) (lf 9224416962136467374116) (lf 3260783) (lf 3260783)))) (node (node (node (lf 95117487743109) (lf 1080956277062393896) (lf 134155988795496) (lf 95117487743109)) (node (lf 11879686289) (lf 8043618181331607306286) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 1157533967026012198) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578660539) (lf 91268994875406) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1243039680132513813) (lf 9298275985030361579536) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1157562558757945448) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 115454224252948) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939724) (lf 7822203199355556839452) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 88519813251080) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 9076545756577952743432) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 108861986488346) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241189) (lf 9150512888952648220702) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 90170758299668) (lf 14027448519) (lf 14027448519)) (node (lf 139104664330421) (lf 9224110704167666089996) (lf 139104664330421) (lf 139104664330421)) (node (lf 3342711) (lf 108862791794726) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 11074084997) (lf 3539325) (lf 1044950569250865202) (lf 11074084997)) (node (lf 128104447385737) (lf 8855256902879259574312) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948557) (lf 134148203487252) (lf 16174948557) (lf 16174948557)) (node (lf 135805995245751) (lf 1125976880844406796) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43432789811215) (lf 1117024657037197347) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 9371864822732938641460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385241) (lf 141303753916466) (lf 5973385241) (lf 5973385241)) (node (lf 8523833439) (lf 9002902898769591320590) (lf 8523833439) (lf 8523833439))) (node (node (lf 12416393353) (lf 9297870665461944008728) (lf 12416393353) (lf 12416393353)) (node (lf 8389107757) (lf 9150666036628746534988) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 76974940848136) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 14093533204) (lf 3440925) (lf 3440925))) (node (node (lf 270353) (lf 9371864809538799108124) (lf 270353) (lf 270353)) (node (lf 12027664488512367419458) (lf 738678858970333196) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9150666052579047833768) (lf 9224317867551502254088) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227987) (lf 9076545771971115532324) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110511187370117) (lf 927820693310300176) (lf 1098993765584617540) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 9298086847040151207976) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1089990970954121427) (lf 1157552657918656538) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 113643749955257345633878072) (lf 738668406630416398) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9346855575561) (lf 7379409277394614468624) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639143) (lf 9150512902146787754038) (lf 12416639143) (lf 12416639143)) (node (lf 52232909905947) (lf 141303619682372) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105593) (lf 84666958954516) (lf 2105593) (lf 2105593))) (node (node (lf 10404368998033204142090) (lf 8043681219631762702360) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341883) (lf 9372026969911710318676) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 945830694041583624) (lf 1810649) (lf 1810649)) (node (lf 3326247) (lf 738675005847797786) (lf 3326247) (lf 3326247))) (node (node (lf 125905692598437) (lf 8043537107742221467678) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 1098966829160628236) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 8560181053094384680996) (lf 3162467) (lf 3162467)))) (node (node (node (lf 42332338626571) (lf 756691603313459230) (lf 134153707094086) (lf 42332338626571)) (node (lf 7583703087) (lf 9371864818334892130348) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206611) (lf 17248321572) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732002907) (lf 8559982882616152113166) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 7674638256168252850312) (lf 7527172381168909221904) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 8043708259921224646714) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 1157552661676752978) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 1107975676205760532) (lf 3482023) (lf 3482023))) (node (node (lf 981886983952621714) (lf 9297870667660967264284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9371806279240076607646) (lf 9372081028500401651824) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16242229476) (lf 738665109035188232) (lf 16242229476) (lf 16242229476)) (node (lf 3424565) (lf 10335174682) (lf 3424565) (lf 3424565))) (node (node (lf 1324087980348203042) (lf 7822257243650597011486) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14631420108) (lf 891801246435426318) (lf 14631420108) (lf 14631420108)) (node (lf 68727597867093) (lf 693631312992616460) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408241) (lf 9076897052742051069988) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552868493) (lf 819750793317302307) (lf 9224480049914646020200) (lf 112711552868493)) (node (lf 16174686353) (lf 8855337970971087274030) (lf 16174686353) (lf 16174686353)) (node (lf 14564384979) (lf 11141390374) (lf 14564384979) (lf 14564384979)) (node (lf 9372081034555501002938) (lf 891790796242960398) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12282224793) (lf 6198808653873847435288) (lf 12282224793) (lf 12282224793)) (node (lf 11585104751533025091610) (lf 8855365006862502707272) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832738461) (lf 16510099574) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 135247849472020) (lf 3522833) (lf 3522833))) (node (node (lf 52228882915343) (lf 9371756723147742019612) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 891801246032773128) (lf 1515681) (lf 1515681)) (node (lf 66527500509225) (lf 1044909887320375304) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178821) (lf 9076743924857162055706) (lf 3178821) (lf 3178821))) (node (node (lf 57727112224777) (lf 8855419026968287068190) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972559) (lf 10804936724) (lf 14966972559) (lf 14966972559)) (node (lf 9150688575524852891828) (lf 91268860657676) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3449251) (lf 127554489745446) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 22541666230281) (lf 3539327) (lf 1099005860212703282) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 7600896320263237877800) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948497) (lf 141303753916436) (lf 16174948497) (lf 16174948497)) (node (lf 135805189939383) (lf 9076689873965052117004) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961593097067841052682) (lf 5829855753602429288464) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134153036562613) (lf 9298113875234985246772) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384981) (lf 141300532297796) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 9002956941965119864846) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 972878685320454280) (lf 7379472332187444281368) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 9372081008709192351820) (lf 12685107357) (lf 12685107357)) (node (lf 17114587295) (lf 6051171642093026263048) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 15570108436) (lf 3408159) (lf 3408159))) (node (node (lf 1319057) (lf 9150548916650155622428) (lf 1319057) (lf 1319057)) (node (lf 1468220762757849154) (lf 88520081686540) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7584178255) (lf 9224416946743304585224) (lf 7584178255) (lf 7584178255)) (node (lf 3391829) (lf 945846087204618276) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261177481) (lf 1116971880478433296) (lf 1099005860212703300) (lf 110512261177481)) (node (lf 11611185293) (lf 9371900844932887904296) (lf 11611185293) (lf 11611185293)) (node (lf 1089990970954113170) (lf 1157560354500165658) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775456473) (lf 945833992576466958) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 44531361898505) (lf 8043492064049366286352) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 8855401025763917086774) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003542139091) (lf 1157540566243360838) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 10334978068) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 9372026936926361485336) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 9371927891819419615318) (lf 4228243487) (lf 4228243487)) (node (lf 1777873) (lf 1107960283042840584) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 9002749782979330211866) (lf 3457321) (lf 3457321))) (node (node (lf 99517413499013) (lf 7600842271570151194654) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1157562552583929868) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753663492304) (lf 747674506507747340) (lf 140753663492304) (lf 140753663492304)) (node (lf 3309923) (lf 9224263839749136498724) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42333143965709) (lf 927828389891694622) (lf 127557442535506) (lf 42333143965709)) (node (lf 3288670225) (lf 9298276000423524368428) (lf 3288670225) (lf 3288670225)) (node (lf 134154915848402) (lf 1125990077601628196) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827243630651) (lf 738668407570071566) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14161240211) (lf 9298059812248247402512) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 8043744288718243676218) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 1098993768604794962) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 945847186716147732) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069845) (lf 7379454319987958022172) (lf 51129237069845) (lf 51129237069845)) (node (lf 499769) (lf 725156514947497992) (lf 499769) (lf 499769)) (node (lf 134155989721252) (lf 90169080578056) (lf 134155989721252) (lf 134155989721252)) (node (lf 3359035) (lf 891797393312874522) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 9150422816960100646942) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1157552657113350158) (lf 1679437) (lf 1679437)) (node (lf 1675405039931916340) (lf 6125057699778824273932) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3178869) (lf 11140481062) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112711552966797) (lf 1080959575597105187) (lf 112711552966797) (lf 112711552966797)) (node (lf 1378131176279400482) (lf 9150512897748741242926) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 122609976631495) (lf 1157562554328760358) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 1098956382189010958) (lf 2072701) (lf 2072701))) (node (node (lf 14429708435) (lf 7895909108658213191704) (lf 14429708435) (lf 14429708435)) (node (lf 16845889723) (lf 7896161336625625464904) (lf 16845889723) (lf 16845889723)) (node (lf 8523604059) (lf 17249026170) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 127550328700948) (lf 3326229) (lf 3326229))) (node (node (lf 10551960982613844549658) (lf 8855256896282189807644) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105505) (lf 1157552656710696968) (lf 2105505) (lf 2105505)) (node (lf 1621361843598065704) (lf 1125974681821003784) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342661) (lf 134150754304026) (lf 3342661) (lf 3342661))) (node (node (lf 97318121824421) (lf 9372026940224896368670) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465169) (lf 17247535124) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 945832893065084940) (lf 69827109511255) (lf 69827109511255)) (node (lf 3187075) (lf 108856349327410) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1188972293469110281) (lf 756683904920084496) (lf 945864778902454340) (lf 1188972293469110281)) (node (lf 12550791341) (lf 7600959370658021179432) (lf 12550791341) (lf 12550791341)) (node (lf 1522263958689046594) (lf 1157516374034399258) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9150697582724241866934) (lf 9002956940865608237068) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113810124972175) (lf 9297843639466133225488) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 9372080995515052818484) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 127554154201156) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708849987774) (lf 9076842997451894620174) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 50029859676187) (lf 7822230218754297856024) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 9371909873022863589454) (lf 16980091061) (lf 16980091061)) (node (lf 1056857) (lf 78074452492296) (lf 1056857) (lf 1056857)) (node (lf 3195173) (lf 16375513108) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 9371927859933582409756) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 891801246301208588) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523702351) (lf 9076897037348888281096) (lf 8523702351) (lf 8523702351)) (node (lf 3539291) (lf 891802890871013412) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900812294115631236) (lf 756690503801831452) (lf 16778215492) (lf 900812294115631236)) (node (lf 3154436111) (lf 9150666016837537234984) (lf 3154436111) (lf 3154436111)) (node (lf 51132995624981) (lf 90170758414372) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812360888) (lf 1107963581577723918) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82209907429036952849055752) (lf 7822203192758487072784) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 9372026953419035902006) (lf 1515577) (lf 1515577)) (node (lf 138003676356819) (lf 13288874054) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 747687700647411732) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 6715326497336932417564) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 9372062999808240975958) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 693629112761401352) (lf 1712289) (lf 1712289)) (node (lf 3457325) (lf 747682205102555162) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284316102788) (lf 6862999530218191224862) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906121) (lf 725164211931660302) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577896691) (lf 1044912086343385100) (lf 16577896691) (lf 16577896691)) (node (lf 3309929) (lf 9076743930354720194596) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9887797112474236461066) (lf 927833887450095656) (lf 135254024044626) (lf 9887797112474236461066)) (node (lf 11879702697) (lf 7822230230848925761582) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 91268122558502) (lf 48934106587207) (lf 48934106587207)) (node (lf 13946297033705294348346) (lf 90169483231246) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 46732801187861) (lf 9150512881256066826256) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 9150566947541339553850) (lf 12416524441) (lf 12416524441)) (node (lf 14832853205) (lf 1157562557281550418) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 1107976775717404692) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 8043555121041219354652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 141296371138568) (lf 1564849) (lf 1564849)) (node (lf 16577781959) (lf 747672308289945608) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 1098962979258925082) (lf 3350935) (lf 3350935))) (node (node (lf 126456052433063) (lf 8043681222930297585694) (lf 126456052433063) (lf 126456052433063)) (node (lf 14832738445) (lf 1157559254183215118) (lf 14832738445) (lf 14832738445)) (node (lf 139104933028021) (lf 7748371178268217606156) (lf 139104933028021) (lf 139104933028021)) (node (lf 3211639) (lf 1044926379994939430) (lf 3211639) (lf 3211639)))) (node (node (node (lf 918828892453732493) (lf 900818886352986164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339638579237) (lf 9150548926545760272430) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650899) (lf 141300532297778) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227422780) (lf 945833992576860174) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 117658348617874) (lf 6198817661073102192664) (lf 117658348617874) (lf 117658348617874)) (node (lf 4094124085) (lf 9150548940839411433544) (lf 4094124085) (lf 4094124085)) (node (lf 6376054815) (lf 1126035157578367094) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 137447141310484) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 8855274910680699322396) (lf 12819095707) (lf 12819095707)) (node (lf 680003) (lf 1098966828892192776) (lf 680003) (lf 680003)) (node (lf 136905372803273) (lf 1098953083654275080) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 9224470999834437779482) (lf 3260743) (lf 3260743))) (node (node (lf 97318121824393) (lf 7822203205952626606120) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965257) (lf 115459526115348) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 1107962482066341900) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3277179) (lf 134148203774002) (lf 3277179) (lf 3277179)))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 13288128562) (lf 1204357)) (node (lf 128104984289445) (lf 7379508369780556333096) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174948559) (lf 1318932) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 9395798028) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25839664226315) (lf 1117002666804314147) (lf 25839664226315) (lf 25839664226315)) (node (lf 64324987297813) (lf 8043618184630142189620) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 1318962) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609204125884) (lf 1125977980356034574) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10330573028833030774804) (lf 7526983234382605828120) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094074909) (lf 9372062992111659581512) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 630578717978099720) (lf 17114587355) (lf 17114587355)) (node (lf 3293467) (lf 1107994367903711252) (lf 3293467) (lf 3293467))) (node (node (lf 270367) (lf 7822320292945868685340) (lf 270367) (lf 270367)) (node (lf 1459212463857246274) (lf 76968028700684) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 9150666052579048063144) (lf 115457848393736) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539277) (lf 7748380198661611896868) (lf 3539277) (lf 3539277)))) (node (node (node (lf 92918464454789) (lf 819734300642795536) (lf 1126008766681628740) (lf 92918464454789)) (node (lf 1417261) (lf 7896134297435675148328) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 1157533966220705818) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393817) (lf 135249326424076) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 113261375783055) (lf 8043483056850111528976) (lf 113261375783055) (lf 113261375783055)) (node (lf 65425170161715) (lf 9371846809433940754486) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711884953) (lf 2105412) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 738675003700232212) (lf 1056881) (lf 1056881))) (node (node (lf 50031738740763) (lf 7527172385566955733016) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 9372081009808703979598) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 74770146295816) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 1126035154961088532) (lf 3211559) (lf 3211559))) (node (node (lf 1315079681447600162) (lf 6862945487022662680606) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1646665) (lf 9395511308) (lf 1646665) (lf 1646665)) (node (lf 1648379043382935598) (lf 639588117464072204) (lf 1648379043382935598) (lf 1648379043382935598)) (node (lf 3490145) (lf 1107975676206022692) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1812062219) (lf 981870486713819164) (lf 9002956972751445442630) (lf 1812062219)) (node (lf 12819226767) (lf 7822230229749414133804) (lf 12819226767) (lf 12819226767)) (node (lf 102762974726248130400632852) (lf 945846092506480676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979499) (lf 693632412504244238) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 114908697043081) (lf 9371765723749927010320) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639541) (lf 8855337977568157040698) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855771) (lf 1157560357452955718) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 1044925280483049492) (lf 3350935) (lf 3350935))) (node (node (lf 981871590655615122) (lf 8043492070646436053020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 9372081016405773746266) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 9002704737087451774984) (lf 1892581) (lf 1892581)) (node (lf 3309875) (lf 891797393312727066) (lf 3309875) (lf 3309875))) (node (node (lf 10846928735012546469922) (lf 8043600158137004769310) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8560262142083443769480) (lf 141296774037518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846315731) (lf 6051225687487578062860) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112709673787525) (lf 927836086473162787) (lf 135255500439656) (lf 112709673787525)) (node (lf 16174686381) (lf 9297996778346138517550) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856315822162) (lf 945847192018108454) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 138005018534075) (lf 9002758783581515202574) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10671562899) (lf 9372062961325334003728) (lf 10671562899) (lf 10671562899)) (node (lf 33539064487963) (lf 9372062984415078187066) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353237) (lf 16375513121) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 127550328553492) (lf 3440913) (lf 3440913))) (node (node (lf 990895282853224588) (lf 7379508363183486566428) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 141296371384328) (lf 1548449) (lf 1548449)) (node (lf 66528037642313) (lf 74771354501128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 9076689881661633511450) (lf 3506497) (lf 3506497))) (node (node (lf 57727649128487) (lf 9371873817837565493278) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448463) (lf 141298250317844) (lf 14027448463) (lf 14027448463)) (node (lf 9298276040563618513108) (lf 747674507313201164) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3375481) (lf 8560235097389424853030) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 11074117765) (lf 3359103) (lf 14093533234) (lf 11074117765)) (node (lf 128105521160329) (lf 9150404808059149271080) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432081) (lf 134151224066068) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323415) (lf 7748524300655548481548) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 43433863553039) (lf 1144046255204073507) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 7822347327737772490804) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901705) (lf 137449758998578) (lf 8120901705) (lf 8120901705)) (node (lf 8523833407) (lf 9224263827654508593166) (lf 8523833407) (lf 8523833407))) (node (node (lf 14563877001) (lf 6641584554839210524696) (lf 14563877001) (lf 14563877001)) (node (lf 8389107741) (lf 9372026965513663807564) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 9076428662987640897544) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 1098993765584617492) (lf 3473693) (lf 3473693))) (node (node (lf 1319071) (lf 8043735265026314502172) (lf 1319071) (lf 1319071)) (node (lf 12027664488512367419458) (lf 1157515273583230988) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9150666052578913616040) (lf 127552476479496) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277139) (lf 9224119724561060380708) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261111941) (lf 954842291477176336) (lf 1108000964973576260) (lf 110512261111941)) (node (lf 11879686309) (lf 9371873823335123632168) (lf 11879686309) (lf 11879686309)) (node (lf 981902380739747986) (lf 10805788698) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775554793) (lf 78068681179150) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26939175854093) (lf 7526983229984559317008) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 9371873831031705026614) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694811) (lf 135250735710276) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 891797393312530452) (lf 2105585) (lf 2105585))) (node (node (lf 10404369013426501156891) (lf 9371846792941266337816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228309039) (lf 9372062998708729348180) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 1044909887320129544) (lf 1810641) (lf 1810641)) (node (lf 3375401) (lf 7748371185964799000602) (lf 3375401) (lf 3375401))) (node (node (lf 99517145063557) (lf 6862963501421172195358) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 1107974028415385612) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161873) (lf 9002650696090946486284) (lf 7584161873) (lf 7584161873)) (node (lf 3195235) (lf 108862657576996) (lf 3195235) (lf 3195235)))) (node (node (node (lf 42333143932939) (lf 783713199668355102) (lf 135253218738246) (lf 42333143932939)) (node (lf 3288703017) (lf 9371900847131911159852) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269854716114) (lf 1098968479837356068) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732002875) (lf 84671925010446) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 7674638256168252833928) (lf 7822320286348798918672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 9150512904345811009594) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 14094180434) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 1125990074983677972) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 9371657643955939688476) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 9372081032898448162936) (lf 516157) (lf 516157)) (node (lf 16443580645) (lf 738665110243147784) (lf 16443580645) (lf 16443580645)) (node (lf 3506485) (lf 1098962979258777626) (lf 3506485) (lf 3506485))) (node (node (lf 100617059377319) (lf 7896044219945569435678) (lf 100617059377319) (lf 100617059377319)) (node (lf 1687756) (lf 1157533965415399438) (lf 1687756) (lf 1687756)) (node (lf 68727597867061) (lf 7305604284502109274124) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441009) (lf 9224471005331995918372) (lf 3441009) (lf 3441009)))) (node (node (node (lf 95118293049477) (lf 927837185984806947) (lf 135256305746036) (lf 95118293049477)) (node (lf 8855234388183685070992) (lf 9150485876150976970798) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 17248337958) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663316666) (lf 945833992576712718) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14429708441) (lf 6862891440528599253016) (lf 14429708441) (lf 14429708441)) (node (lf 12685107355) (lf 9150512912042392404040) (lf 12685107355) (lf 12685107355)) (node (lf 16980353181) (lf 17248993398) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 137447141163028) (lf 3178773) (lf 3178773))) (node (node (lf 52231030431771) (lf 6863008536317934354460) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 1157533965012746248) (lf 2105529) (lf 2105529)) (node (lf 1621361844068098120) (lf 9127215112) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195205) (lf 9224317877447106904090) (lf 3195205) (lf 3195205))) (node (node (lf 57727649128457) (lf 9150566932148176764958) (lf 57727649128457) (lf 57727649128457)) (node (lf 122609439662223) (lf 17247387668) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298262528114529304756) (lf 9076545758776975998988) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3473785) (lf 134151559610406) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 40133852274697) (lf 684626310546522128) (lf 16375513138) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 8043618178033072422952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728595) (lf 137449758998548) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363734) (lf 9224263826554996965388) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9961593105863934074890) (lf 6862873421732043227152) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134152768102564) (lf 9371900851529957670964) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384969) (lf 115454224400417) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 9076743918260092289038) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1269787) (lf 7379481339386699038744) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 8855401038958056620110) (lf 16980091067) (lf 16980091067)) (node (lf 778333) (lf 639585917232857096) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 1099005860212703252) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 8855419025868775440412) (lf 303139) (lf 303139)) (node (lf 118211393167559) (lf 141296639819788) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523751503) (lf 134149546344456) (lf 8523751503) (lf 8523751503)) (node (lf 3539285) (lf 1044925280483164196) (lf 3539285) (lf 3539285)))) (node (node (node (lf 110512261243017) (lf 1134986279256350736) (lf 1108013059601662020) (lf 110512261243017)) (node (lf 12684992653) (lf 8855401018067335692328) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 1125988427864424474) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 1044913185855012878) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 26939175837705) (lf 6420223621556246741008) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577454263) (lf 9298140897932261146678) (lf 16577454263) (lf 16577454263)) (node (lf 16846135515) (lf 1044943976006484038) (lf 16846135515) (lf 16846135515)) (node (lf 3219847) (lf 1098962979258581012) (lf 3219847) (lf 3219847))) (node (node (lf 120407194837147) (lf 9372080980121890029592) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 9150666042126304673878) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 1125974681820758024) (lf 2105561) (lf 2105561)) (node (lf 3375405) (lf 9076536759274302636058) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 7822203200455068467230) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 78067540328462) (lf 128107668906183) (lf 128107668906183)) (node (lf 140753663492272) (lf 76969169551372) (lf 140753663492272) (lf 140753663492272)) (node (lf 3342691) (lf 8560235096289913225252) (lf 3342691) (lf 3342691)))) (node (node (node (lf 42334217707533) (lf 963857187447529502) (lf 9003056058540317540434) (lf 42334217707533)) (node (lf 7583703081) (lf 9372080991117006307372) (lf 7583703081) (lf 7583703081)) (node (lf 134155184283858) (lf 1157562554194542628) (lf 134155184283858) (lf 134155184283858)) (node (lf 69827243499579) (lf 738668408778031118) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29139004497941) (lf 9371846788543219826704) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 9298122885732774887482) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 1157559258746617938) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1044926379994693652) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025421) (lf 7822176177757792567324) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 1157502079175065608) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577798375) (lf 9002749773083725561864) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 945840589646626842) (lf 3440955) (lf 3440955))) (node (node (lf 100067236446375) (lf 9297996769550045495326) (lf 100067236446375) (lf 100067236446375)) (node (lf 1495245659191222340) (lf 10805690382) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1675407238955171892) (lf 738667308058443788) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3277173) (lf 1125991174495420454) (lf 3277173) (lf 3277173)))) (node (node (node (lf 774704907479523460) (lf 1116988373152940067) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1378133375302656034) (lf 9298086850338686091310) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14967038163) (lf 10805084210) (lf 14967038163) (lf 14967038163)) (node (lf 14020102025499227619420) (lf 1107963581577969678) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905043) (lf 8043483061248158040088) (lf 14429905043) (lf 14429905043)) (node (lf 16845856923) (lf 8855392028460266979400) (lf 16845856923) (lf 16845856923)) (node (lf 6376087583) (lf 1108019659557224564) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 557076) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550798350) (lf 9371765730346996776988) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 9127075848) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132506789404873) (lf 945830694041976840) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 135250265948186) (lf 3162439) (lf 3162439))) (node (node (lf 101716168335525) (lf 9372062969021915398174) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448841) (lf 108862456250388) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 1044912086343630860) (lf 69827109511223) (lf 69827109511223)) (node (lf 3195259) (lf 115454224400434) (lf 3195259) (lf 3195259))))) (node (node (node (node (lf 1188989885655154697) (lf 756683906732064784) (lf 1044943972181000260) (lf 1188989885655154697)) (node (lf 12483674284) (lf 7822320299542938452008) (lf 12483674284) (lf 12483674284)) (node (lf 1522266157712302146) (lf 88521021210650) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9372063017957162926262) (lf 9076743917160580661260) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 113811198713999) (lf 5829873768000938803216) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772796967) (lf 8043618185729653817398) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 141302814277700) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 134149948997646) (lf 2105473) (lf 2105473))) (node (node (lf 32437539397643) (lf 7379517368183718068248) (lf 32437539397643) (lf 32437539397643)) (node (lf 12684992669) (lf 9150666037728258162766) (lf 12684992669) (lf 12684992669)) (node (lf 729121) (lf 9002650693891923230728) (lf 729121) (lf 729121)) (node (lf 3260709) (lf 16509747220) (lf 3260709) (lf 3260709))) (node (node (lf 29140078370853) (lf 9372026939125384740892) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570236615) (lf 945844441829752844) (lf 117661570236615) (lf 117661570236615)) (node (lf 8523702319) (lf 639588114242846732) (lf 8523702319) (lf 8523702319)) (node (lf 3318163) (lf 945846087204765732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502148) (lf 774704900767768604) (lf 1108019656671526980) (lf 900812294652502148)) (node (lf 11879702695) (lf 9298239969427482083368) (lf 11879702695) (lf 11879702695)) (node (lf 64327135158341) (lf 141298250432548) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812229816) (lf 1125977980355641358) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 79724190736521) (lf 8855220860888101011472) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 9298276005921082507318) (lf 3825655861) (lf 3825655861)) (node (lf 16846151899) (lf 13288611910) (lf 16846151899) (lf 16846151899)) (node (lf 3285391) (lf 90163309215764) (lf 3285391) (lf 3285391))) (node (node (lf 102815008776339) (lf 6862900449926877265948) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 9372081014206750490710) (lf 17114325179) (lf 17114325179)) (node (lf 9445732885817342951584) (lf 693629113969360904) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522861) (lf 91269800181786) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682362613892) (lf 7379508364282998194206) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1044953874766045382) (lf 738678859104550926) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16846332147) (lf 9395404812) (lf 16846332147) (lf 16846332147)) (node (lf 3342697) (lf 9224317882944665042980) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9887797121270329483274) (lf 954855485616971816) (lf 137453047332946) (lf 9887797121270329483274)) (node (lf 11879702673) (lf 7600878309163263246382) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254355) (lf 141298384650278) (lf 65426915254355) (lf 65426915254355)) (node (lf 13946306040904549089338) (lf 9002749776382260445198) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1243022086335823893) (lf 9371873810140984098832) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622825) (lf 9298140900131284402234) (lf 16711622825) (lf 16711622825)) (node (lf 14832853197) (lf 17248878696) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 1125991174495322132) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228684) (lf 9371720694350722990108) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 725164211529007112) (lf 1564833) (lf 1564833)) (node (lf 16577781927) (lf 747672309497905160) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 1107970178647883802) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 9371864810638310735902) (lf 1384489) (lf 1384489)) (node (lf 120960239378572) (lf 1157560353694859278) (lf 120960239378572) (lf 120960239378572)) (node (lf 136905641074869) (lf 8560027917512914272268) (lf 136905641074869) (lf 136905641074869)) (node (lf 3252619) (lf 11140628518) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828892453707908) (lf 1116991671687872547) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538661834789) (lf 9371909855430677545006) (lf 33538661834789) (lf 33538661834789)) (node (lf 16577650887) (lf 115459526115378) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025498824769596) (lf 1044913185855406094) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 117659959230610) (lf 6346391613663047041048) (lf 117659959230610) (lf 117659959230610)) (node (lf 4094124077) (lf 9371909869724328706120) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 1157562559697469558) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 945864778902454292) (lf 3522841) (lf 3522841))) (node (node (lf 12819095695) (lf 9150422815860589019164) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 1157559253780561928) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803241) (lf 1107960283043233800) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 9224480007033692536858) (lf 3293511) (lf 3293511))) (node (node (lf 101716168335497) (lf 7895990182247599030312) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416017) (lf 141301337702420) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 1125976880844259340) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3309947) (lf 135247849619506) (lf 3309947) (lf 3309947)))))))
set_option maxRecDepth 524288 in
private def p34911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c87446bd884200143c787c70d7944ee0bd8146a27314ec29b800b079144de39286d58fea1b5289ad0d3039944ce003853106ea0da40a3806302cd43a635586a90cd2131c13a472d8e5a43a41c9513188f60e92897c0d5001144b614381a6901f1aa4288853e8f33121c27e86a50bea0cdc1ab875f0da61c4c3cc880f02ea119c2578692a257098c0d48210a253121c35282c3065e17e41ab862b221e1d8a893c52907e144961b085290305448e09c8008a24306440b1511f8a421a4c88487a0a23b0c6c0c8813b02c5445e0c884e3222d446e0c8831506720dda88cc5bf0a99445e282853e97372e645cd83768b771abc2dd4be797ce2f941bb51158ec20d5a889c2110436156c0ee461b8c36152c30f51118da21eaa887c6cb0fd5443640387388f4f0644276807502c91e5640387948d9f1b3c3d38520a2171cf43e98808a21320444075107900e1d2a62bc78d0e071f7c3814b8f8a5a0f22486c5830c85242e48685cf12152e365c78b8d06ed315662a8c5706ed44160ae828d0e1a1d363f6874ca207170c2a6429383520c6414951018ab6153287fc31904c60dda5f5c49d08160f225f4cbe917d60dda87ec4eb0d0d1b8e3ef86e28eab20443aa50fb8d46136c1ab815d0ec243e6403870a8fa30d5c3e887d30ec943de40387cca1eb1e34863c7df0ff52d1e11a8076964f154c2a64b21a1a6072235bc6b715d31ebc2a24a1b8d5e1aac3548b270b322c8250cc0d30995196629d85310012002c1ef46558a760dd41b9806d0195191e35586a90c8e193c32a8659168d284e35786ad1436284c2b38a188ca7171486346478d561aa43238ae10c9a2ba2323c6530c8e2b7a3a2c745072143ce3cf877e8d8f1cb421086c70f2543c68588724a1df1ab429b85310b9611642228af88d731ae438150dd8d5e1ab486e50ed8d8e1cb2875c72d072a43a63638780a1cf0df485b46e18ff21b82861c1992186073285dc199055242ec85150e586f6066435786ad0b0a161c1d381df072207243a2c77f0f3e1caa35fc7450d7e438e35e8004a1c305a408150df8d5e1ab42b5856d157543661be90d8a1bb15ac2b68b36a1b7034c00450d988ca42de1ca84210d871de43fc878a84eb1aac35482750cde19a42df85c30b8e1b0c6444ab1870e1ace3b686b30d631ac400246c38a6214dc227836103860dbc15d82e519a233ac677837d0d5a1aa485182a90e8e1b0c3c88ab1194d428e0cc90b6956310fc20e8ab10bea2aca391c6c70e45107e1be841ea13b42643c4427584ea3222030c04500c142361b7836905292396002908d034d1bbe3fa86ee84eb130c25586ab0d5209d42a5866b05ca23943948cd096ff01140a881308e53152c2a381990d5a1aac1b7836906fa428c210841f08b610dc2f390d504f21d0c3a286b70d7e1c9c3d990cb17ba1ca42ab8ce10396077c84e81e916fe003486bc295037d1ca61be81c303321abc354836f06c20aec67c8465198a0fac39485f5157a2abc2ca8544a197066486550d58d5a1aa414e82a90c3633e2851c37d0a96151c0cc86ad0d561aa43c587910d6e1b0c3bc874704f209dc14e82a904f617a467c855d0aae186c6628ce108b60e4c1d58cac965f0aa4591c46521a12c461be85cf0b9a09dc867841e957f1e7c3c84a83887e113c59748e599a20df425588e50e8e1b0c3c8841f14ab10fc65348e586c20b9425581c303321abc35686ab0d520dcc13b90ab157e435486b8b49169e16642cb8a8316460874124809f079629544728b1100ae2eac8518c4ca1af0df42e890cca19343242a250d586fa174c866c545083e43263d98b2b8f8e1e3a55fc5cb0d5a1aac3548abf16562d3c2e990bf165d2cae2e586ab0d5214dc29885d10b9e114c5984abf8b961abc35585370a62164c55f85d10b9e114c5954abf8b961abc35686ab1692174c85f8b2884eb130c86485bf0b86199c13a8cd08e531abc35686a915822aec2cb8aac84eb33ac86681c306c20dbc15d8199095609d435f8729044a08ec0e6427586fa1ab435587450f1e09d455f841ea1a7151439387f90f5d43361548ceea193130c25586ad0d561aa433582e521920a74154861919dd432686690c906f20df464d50d186fa108413c90cf8f221e7c3a350cd83321ab4354854104f21d1c361879119a21084866845b0c2d43360cc82790e8e1b0c3c887430d6e1c9c2a0842108b60664677846519820e941f58bd9219708f40e650c98332429e2a290a704f1431e35686a9218b11f430b4abf8ba2174c55f50c38e4e1adc3a18278a183036c60850bf8a6e14c422c50bd82a2039285dc1cd217341e43a150b7855209e285ac7b30a8942ce3a090b18fea1c6a851c53106ea0da40078235214542be85590a70a8942b635686ab06de0da414885e8a1570a0c13b46dd8fea1b72854c2850a8a09dc853c7b3214b1f1c3a246b98fbe1ae2851c16300fd42862fd8a84a13f17e4592509d98a20794670509b8d72001284cc7f50ed9425e07f8009212b00b408a5093839a421e8438726a12315143da908f8d861b04002508d8e361fd4358406182a20182845c39521131de4843c6b7210b1ad400250838a8a0e54840c7af20ff1fe43bc46bb8d7641f63d8854494b71ab43558a5b14ea173c53b507b8fbe1ec283cc7f90e4d41de0cc81cc84e7066c1395075833609d220dc37d0835) (ReplayFast.packedGroup 6 0x459e3fc87dca2cb0bac853515b832e066c61f50f78d5a1aa487b511d8d5a1aa42ae8618a20f154c2f451058d5a1aa41b78361057616f42ae90f788fe185a526c5f1076a2932860c5290a6e12043548aff16273304668846519dd2c3e6448cef06de0d8488e4aeb8ada290255ec553037d2abe29d853707922abc51249df948a159c4ef4aaf8a7614dc1e486ad0d52337c6538b7b076a2c1c511c56914452a3600c8b74949b0eb465c4a258d5e1ab42c786a9169624d45208b050ada277e00d8b74931b1abc356853b0a6e0dcc1b782110782156c2c2493186d20d840e788d981a21fbe17c82248e73173c86046ed870e44f40d2422d8406161a040c6a906d20204626836f181608b464445178da21bb2116c29105022a32040c6a90d5a2c4c3578b0f0102003c1168a250ad2145c0de855119bd145e11a8080851742042a2422d810201240ce86a90d5a2c4c3558b150d5e2c3c34f851715d6123c1fe8567045a29340d481ad151a173c18482c70c5a1fa4364874b05161cc46708cf90b091cc635686ab0a6e14c42f485eb0b821142116c253061a08b42d990f70e71145e3548517006a1cc446c45178d521ab458986ab162a0dbc1b485170b96173c14a8a8c8a2f02040078049033a1ab43548b130d562c5429b837506de1cc446c8517131a01fc26d830f03522a34163873701ae2af239bc1892209145e29d837306ea033404180810092067435486ab162a1abc587869f0a620da40348a4d04a60c345a9822d0e6e1cf436986cd0e2620240b1867f022e145c0b9817b13bd1cc60558081001e2aba040c19d0d5a1aa458986ab162a1abc58785370a620dd41b783690e62159c2b48aeb144a2c2c46c8081031a1fbc0d48a8d0612059c4c69107022a24c406b8c0aa20f0b1c00980371262124c06b810b051a441c37b47ef8d521ab458986af161e1cc42b38aeb0ad2289458588d90a620dd41b48a4d1756014c3f740818d521ab458986af161e1cc42b38aeb0ad2289458588d90d562c54298837506d2173c54681a9035e293404087ee961714ec1ba8373006a033a398c6a90a620dd41b4873122b61fbe0b3898c8e631fbc35486ad16261aac58a85370a621cc42e684591615458e35586a9055233fc8afc66b15870bdc13a473199be1abc35686a916262894165858f033a1cc23f7ccdf0d5206743568b130d5e14c41ba83690b96059c4c6915b144a163c16587318d521aac58a83690a620dd40b3898d061e136c29b836f0fde2364398801315851cc635786a9161e095c3558b150d3e07cc39886c9100a19fa3f7c6af0d522c3c12b86ad16261a7c29d837506e6033c009803303e624c439a84930d9a1fbc316515b8d52456c5468cdf0a760dd41b981a9035e083452680cf010223628aec5510d5e1ab42ad81fb0b0d456e66f85510d5a1aa458986ab162a1abc1b7836104f6173c67585e91912152c2de858719de07ec88ed11d18dd33e61b783610ab6155c6388cf9223b0aec5b7c2a907e51eb63d6854496d7121c3164ac3802a2af2560c70b100e1bda55ec11512612ae61b783690b960a6a559c37306d200240da8aa9801608e2040c14f044e014c0408baa954f1abc3568587006e16122c7c58f0a8e16322f8cb6f16d60eac5ba45eb8be215242f5496d81b603644b64a49801e0022508c37306de084c10c8977801a0022490c19d05350fce1f990bf1421122e10681bc87e71aa43578abd0d5a2b041f98aa70ace123c1fe86ab15861a7c29885cb22b6153c2c2854b0bd22acc5248253061a16cc3e687cf0d921b2c40287eb0cfe18b426d84cf09ae0b344bb8ab91552248488e848a9567456c2a786ad0d561abc1f985850a9617a42c7836f06d2452a508c6ab0d522b0c3568ac1156617341f9915b142233aa8adc6a90d5e2af41f98aa70d5a2b042b38cde94231abc35686ab0a9e179c2a5858487e71aa43568ac10d562b0c29d853707e6004c5088ab30b9a33ac1e48ca70a9e179c2e08cd10882302a557c23500f528461f980130a6e14ec1e0853106ea0dbc08a845101a611ec07f48c781a20022441c5c10a990fce5bd86a90d5e2af43568ac107e615a4508915d22be00dc01a8921118e062c2498401155e2aa444186a9175601548ad4aaf8d521abc55e86ad15820fcc2b48a11006a231c01b892122be457429d8531155e0f7a8add14112ed2abe35486af157a10043568ac10926062c441c049017a1b9c36586f90211122e32c915a87e71aa43568ac10d5e2af43558ac30d3e2dec66f83bb22ba0fcc3e786cb0fd6457c4418ab30b9a122c31648838d521ab45608b7b22be337c1dd8ca719820e9c4418437155e121c1c9838522c342643bb515f85960b34508803712412abe5bd8cdf07761aa43578abd22ba0fcc3e786cb0fd61ab4560869f0a6e14c431685cb08b10fce35486af157a1a7c29d85310a5216cc1fc83f308022aa455788c707be02fc1f8515d84ae09645088035118d456e29b837506de04528acc259080216ca8abc3090cfd45564038804a2a714ec1ba837300da033a8a8c5cd0916134c3168447888e1e543f4513d8e421dce3cf877298a3322c89e8c508dff1b4437f514f888230428a6c0752281452e0d48290a29300bc0045147870645162a2876d22871fd43d651418a620dd41b48166a27f0da41b0827505f144f61408c10a1d3)) (q (ReplayFast.packedGroup 6 0xdbc06c8115126902be1ef808080631aa4357818903de1ab45a5869f0a7614dc298837506e61bdc3f48031126a124c1668109020e004c06c80cf165a238c00b8b05079211642e585650c5900c63f481ef0d521ab43578b4b0d3e14ec1ba837302e22ce424380af11c6033c3898031006629042c782cb174a300c315815102e502be35486ad0d5e2d2c0b88b39015e0b2c1558a40815f1aa435780af153605c459c86a90d5e1a7c3f486ad1696121c29b837506de0da408a84fd001a109414d85cb0c5913f61b786a90d5a1abc5a584870d3e0da400486cb052a172c31442ab86ea0dbc29b81150d521ab43578b4b090e1e8c3558b4d09b6062434f803700562c141ff852109fa27d4073800882e31aa435787610d562d3418781890d5a2d2c34f80ef01d603c44fa83f305860cc41ab86a90d5e1c540c481ef0d5a2d2c29d853706ea0dcc1b7811505561ce4471803101961c4c2c7808318062e940a881708e731abc354825514821b4e015800885571abc3548033006e238c12a8a40815f1d8438a86f70d561aa43578b4d061e06240f786ad16961a7c29d837506e60b1c15589350da614642438b3901de03c44fa83f306620d5c0bc80830196238c39c86af0d520d4c057817901de27d239cc6a90d5e1ab45a586d3091e2c142438b390a321bdc1558935058e1d8438a86ab169a0c3c0c481ef0d3e03bc07889f507e60cc41ab817904aa02cc520803716ad1c4e0188033144505ce3d187150d561aa43578b4d09b606240f786ad16961a7c29d837506e617e41f980ed13ea13f42908173010602c406588e28d971aa435686af0d962d2a369c6a90d5a1abc5a582c70d562d342e7869f0fd218a431686f7055624d429b837506de045421280090d9703ac0748b390bf20fca212c02d0056288a155c2c70312124c06b810683df1aac35486af169a1ab45a58049111e24d40c58493059a07bc54d86cb084a1aa435782ab13ea223c49a818b0a620dd41b48163022e448c39c800915ca200c09d832b0da62d0c38984f702e91ce635586a90d5e2d343568b4b03de2a6c2e78309084a1a7c891800915ca04ec5a184cf0ca219ea39ac7d30e6907be0f7842506de0da484682910aa608d40de41ef83de0dbc1b4829122ba07e40d486a90d5e294c21281ef0a7614dc1e48b050be215841d083a30e7203dc00447398d561aa43578b4d061a0aac4fa81ef0d5a2d2c4478935059a124c0c5869f07e60774198873911c6094400b896d86ae04243b186f98fda1be239cc53b06ea0dcc04f80cc884b1aa4357888f126a0dcc1b78369001e002c39c84250436153c3a8c2910e611ce635586a90d5e2d343568b4b0a6e14c41b7836922f11096005888f0d5e1ab429d8537144a44e41e085590a9e161a155c88f0d5e1aa43558b4d0d5a2d2c1b9836f06d20aac0798009001e002c1488a9b0b9e3144398854f2272086c51242ab83de1aa4357888f126a1ab4155855f0c3216f42e286ab0d521abc5a686ad169614dc298836f06d20a54229873885570fcc35486ad0d5e2d2c4478935059a124c0c580490d562d34298837506de0da41558009001e0a4454d842502c61b2e4cf84db01ae2bac5608106884b1aac35486af169a0da4155800906de003c1488a9b06121d4400586ad1696223c49a82cd0926062c34f853b06ea0dcc0bd80cd11c610940838bef17762d7437c82a701661b2c336c76306ad109635786a90d5a2d2c15580090ea217e459c836906de003c1488a9b111e24d43558b4d0a6e14c406b80db133e2cb409a813708a210945728b430cda1944138901a85571aa435686af16960aac2fc80f516710aae06882aa8ea3323435786a906de0da4007829118a630541408a9a855707bc0e186a90d5a1abc5a5888f126a0b3424986ab169a1a7c298837506d20d844b681630b96267c31484db061e1f9c3f486d30d921d4440282ab0cf60c9c32282f915c907be35786a90d5a2d2c8bd800901a207bc4fa80f301ea0fcc59c861b0bf230d46398c8d04ea44fc67f82eb15c907be35586a90d5e2d341b4917b00120344298837502c6267c187888f126a25b42e586ad16960b34249818b0d3e0dcc1b7836118221b2437b87610fd204243168629002615942f98219057629041f981ef22d5304635586a90d5e2d341b4917b00120344298837502c6267c18784db111e24d44b685cb01a6062c024869f0a521c2c402815b0cf6047432284cb168525b635586a90d5e2d343568b4b0a6e14c41ba836f06d2034c068829508a6058c54d8b2d12da173c608517b8d521abc44789350d562d343568b4b0a7614dc298837306de0da4007800b0422289489c83c10ab2161c2a7917988b20a6c39ccb2d0e722a6a8bbc18b021602f48b9c6f90fda1b9a447d1770ea71abc354888f0d562d343568b4b0d3e039c8b980eb01d2034c06889f5133e2ce41f9861b090e17e41618331186a3364646811d02362c445728629227e1fcc368c2ab0da21d4a8bbc00922eb14dc1ba836f001604528b9c53106ea0da40688162a2e31fc48b7c7a90df945b61d58cb108ca326a546c56b151945ae1988356a2af0ae430c4aeb861e0572526c5cf22ad17c652685f1192a0ec464f4a238d5e1aa4511856715d5288e35786a914462c123d0c8110f411ba637c87ed0f491b3636686e89023204438951698e86) (ReplayFast.packedGroup 6 0x9408a4a1d945228ac2b38a1c94871ab43548a231485293634585aa878b1ab435483c4948b1abc3568a7514e6159c5354a41963a166458b43c5878a29042fb85f514c1290635486ad078a0fcc2fc8a7e947f05ec05447c18ff21f0251cc36f06c20aec0f783f2944b159c51c49f5855232024f9cb330c962cd23dbc7b70a89278e2fd865e93bf2d2451f856d1605276629d8537077d26ee1548c88936b1aac1f98a9f0c922a824d1c6570ca205c245fc597117e02344dd499f8b46166c018499d83322c824c9c6af0d52279c4f185991369262e2a290810721257e5358af30b322bb24adc18901b20b2408545d98bb217842a6494f863e059a49bc265019524d6283869c878b298c8508a7c87870f0c29a83c486470c8c342416180160582474c40b09be14fa473c413019522ee35582db0bba18fa0b3c19102cd22a6187867c911f170c16347eb892e142c202853e8f4314843d081788e97063402a84d902b91ae614182871dc504ae00286b902551ba616684930a421ba408347398b8619aa396c72d03951cc612282248dd7171445d42cb859607ca0b8c17119d6329c60581710d561aa429b8531088a1baa37ecceb189a0a1c60546eb88b22cc2369c7a90dd5123e12c840101710ff63f887a90dfa04260c5810882e31b4c3a583fd0e721aac35486ad0a6e14c42478937154e152c0b885e6891f1aac35486ad169e124c166874b0026062c2e586d30aca22a21fec74b00261b4c2b287390b961aac35486ad169e00c4357869f06ea14c41b4800700161cc40b389a30312223c584858f07fa123c0158027126e23a416682590c5a1fac3f686e7017a014c5598a56911f1aac35483690a620dd400581671346062400680130da615942e586ad169e00c434f8373005a00a449b88e9059a124c12c84010c5a1fac3f686e7017a014c11c8a568e971b4c2b287390b961aac35486ad169e1a7c1ba853b0a6e0dbc1b48115126e223c3a5873107820a6c473800f0521239e35486ab126e0dd429b853106d2231c0b189a301b205c459848bb8d5a1aa42ab8616911f1ab436987390d5e16142ab855b161d1b4e35586a90d5a2d3c01883750a6e14c41b783690da6058c0b3888f022a24dc45d8b090ace2dd400b88e900c6231a45dc37506d214c4369816702c644e4463488f86d214c41ba86d302ce058c3f4c00b118d1b4e35486ab0fd22a743568b4f00620dd429d853706e60dbc3698115079224dc5848567111e2dd400d8a450436034c0d780088da71aa435587e9153a1ab45a780310a7614dc36985670ad22c2452283bf005e00d414d836f06d2452c03b46d38d561aa43568b4f0da6124c16680131176268a471c00b00111b4e00986ab0d52268c0c485cb0d5a2d3c018869f0a7614dc49b86d3077e00cc01b829b11d229140248259080215a416580bd111e1bac23d87a9167e1fc45b546d38d521aac2e586ad169e00c434f8b0907fa159c247888f01a61b4c5228257059618b43f587ed0f9e16ca369c6a90d561b4c49b488f8d561aa429b853108a2223c59848bb8312172c454c69f0c5a1fc43d486fd02111fa639c827b0e611ce62a9854f0fd21ce445490da8ea7089c03f47398d561aa41ba853106d21ce43a9816714ae2c545d58059134522a635586a90d5a2d3c018837306de44e48ba800b161224dc10d89de8fd3154c35586ad0a6e14c41b7836908a21fa2447cc03193e110466648058b8242b23e8c5bd0a9e0b1e2ab854c85370b1c14d86a90a7614c41ba837306d2059c068875301022eac15580cb019e05ec00486a9055600943e8880388f603f23f4c2910bd51f466688c0b0d5214dc2988451194e11044c98059149d1d8602a80808e97062c1668493020e45c4316471190161c2e3d487108cff14ec29b8425874a0e7c2ac83c8858f0b1c8828425161d0b1e14d82c722ba19fc46346c98b7a153233fc53706ea0dbc00681ab022a2aba14dc36906c21c2c17c87530b7e19142e5874b006202041fc853106d20dd40b286ad0d561aa434f867f175626844d1895f0536135c33b82531152201436487cd0b6615a42b3895b1616262a3a9c53b0a620f7a389c7390a99121e243899d1306049c4a7470b8e261c2c3a94487890e276408e8ae08ea714c41b4837502ca19fc35586a9134626744c1865119e91d2e39c854d0aba1584587473986e60da42a982388e271aac35485bf0cd51c2e29885290996170411182250e1614ec1ef470b86e60d8416383cf0aa60fac2a6856104911b2e1f583d28cff30c45d58151181513f62b482cb0fa216ca243c123023627ca212c5bd22390b1e1b9836904710aae14d88a900b222ea14dc05500ae257a0f7cc6b19c60aa4642417380621ab43548b0711ce2a3452140318d5e1aa4298837506d207bc0188167133d02be211845080631aa435780af00621b2440286ab169a0c3c26d86ad16961a7c526867f15722a6a0b8d0db08a102be057800d0d521abc0b981711536035c49a8753001105ce0ce80310d921d2c35586a90d5e2d3418786ad169605cc54d817182e2172c84641738b9e0b1c14640af80621b240b885cb0d5e1aa405790bf165905c635786a900621b2440286ab169a0c3c26d869f0cfd02be35486af0a760dcc1ba81ef019e238c38586ab169a136c0c4853102e22bac02a80ae82e31abc354853706ea))) (q (q (ReplayFast.packedGroup 6 0x2c4c4ff409d871a157c677838d048a075c2b0855f0a5214dc240855b0d5e1ab429d83c5133e02740fc83c70be243042cc8ac70bea2c0204ec1df071a15842af854b0d56091429485370902001c2ad85470d5a14ec1b9836f06d2086c58480e7052217a41df803b013a0f3c520895f07aa1bb4232916d19991bb6465915b196a2fe46628c45192a1bb463e4b09871a0914110837306d22bf605180bf047123661c6836906c22f6412288d9044a002417c8afd02f62c240514afd86d20d841c68bd9048a089417c88d90012157c2b085370a5212040bd8aeb81fa20140514aa983562aa410d46ed8502110c37648d9871a0da41b0824511b12ade06882f8944328dc57e8569144128a603983de91970dec1bc8c948e37069c2a291430e3519fe0cb86ec871b152c35586a916160e342ae854b156e2bac0048a2908f610c433f83eb073d19fe2a385370a620e64465867e945300242ae836106de0aec298852907d60f4c265817b1452029255bc38d0aba2bac36580d30a6214a406884ca936b26d44d18ab695c312bc5704ab78d560fcc4da864b156d2c5635786ab00622d043258ada871b152c35586a9071a2c2e3358b0385ee2bc613a8c6e945b28b42b58af095cb16642cb8ad695b3019411c4ad786f643ac83b495f8d5e1aa44af474586f61d1483b46c18d561aa436089a315b2192456b4ad58fbe1f0a569d0790edd2b26345865e954302ac05249f38ada2c7a360c6ab0d5227cc56a46bb8cbe1aec3fd438d962a1b041c68cc093070b94853438d8d5a1aa41bd838d01a205ec0048cf51306186c07e829d0efe20140a280a305ca08ec5648c5f0b2228ae0cd90a6940316442a2498381a200240bd845b0c2a03ec40280a507c231bc2c88982900b45d41ba853b06e62a823bfd17522810e361bd88050aae1abc35686a90a6214a41b4836105f2132c3bf829d0c36116c67a8a0118d6317c6348c1d095e0bac2108adb15ba2b843c585670b2e1fe43bc838c9403191c4ba898383320dec841497587c20f4a3bfc36906c20be4112823b0a5214c4265837b19ea191c5158c5f0efe3072402c5570d5a1aa44028983199631f465c836906c20be461382eb01a625d2402c6ad0d5220144c1c983161526ee35786ad1401260e06a8b02900b155c2a586ad0d520da41b082f90446089411d847d0c360a740698431100a26ec5648c6b18be260c60e4ac98b2228ae1bd81992269284e1758c2c93770dec63a8c39176a06640229092900b151c29b8531046a20124c1c2eb12eb1ab450889d91426277c2b5856915911dfe0cd91648d832c5429b852906de0d8415d86c109022ae429b852909021d84354853109961dfc4ba89bb055231d46348983183926ee294853109961aa46488c211902260e3458465095e2cd24bac5290a62132c1b4836105f21ab43558cff18e6323466c8c35033212bc1758adf15ba1ca658887288eff0da41b082f9044a08ec1b782bb0efe2cb2360c56306c20dbc15d86c101aa0dd429b836f02f6002407d8975005604524bac6af0d5a0dd429b836f212a163a360c76106c20dbc15d854b0a8e0dd429b85310d82034c07f800908620454465c00d100b201422c477f87e61a2c67a476186c20dbc15d8ccb198e31945728c7c8d83034c004845b06d20d8417c8223145608ec2b1836f05761aa41ba85310d821dfc4ba83e10142027c07d917502ca26ec63a8c5f183a2e4c34582eb090e260c46583cb0ec126ee1bd82a9072a32443bd85910d161f7c3e185aa92eb0da41b082f90a96151c35686ab0d5226ec63a8c5f183a1a2c175817115ce0f4c21185e715a6173467c477f81a6002422d836106de0aec6398c3503321dfc1f080a1154e03ec022917517611dfe67f859106f630d41e780731762011484846c186f60d841b782bb0d5e0fcc596868b18ea30e40cc81cd14c21cac3cf877f0d820e540028597008a047c5da806f12e92cb667f8c73191a30d417590c294570d841b782bb06d2089417c80d514552c5635686a90a7614a41b9836906c22f845e18bcf178e06641bd8aeb04920fc4112859105ca0be458a8bd316462a8c22d8a7d94fa186a551c37b03322a8a591c4ab07a52c5606a8b15160718545814b218b322c7a520c6af0d5229045384b158d5a1aa4585c47d0c352bae5758be0960f08ec8614aff8d5a1aa40188b3d0ace2bfa571caab0bee2c62563c6af0d5a2cdc2fb8ab493ff288c4ff8599146f1abc51b4a43964633324efca230d5e1ab44ef864b14262b8c2b68ac693bf1abc35686ab13bd28de51b90dd15f5288e35686a90062288c521856b160d29be32f90f5084127fe35786ad13fd29b62b4856b14dd28065408a010ada29b2584c4c522652c1632490b69607152c2628434945705ec51580a295d70d841b782bb17862f7c5e38ae58d162dba55cc0d102f6040a51dc6ad0d5200c459e856914752ace068817b029929f614e90a693ff29f44ff856914f52abe22d8aa786f6422a35ac7790ff21ad2552c465154743242104aa1804a033a506c6af0d5a283486f8aa30ad22a9254ec79f15371e442104a6b86f633fc6488cdd0552119436381cc94c7298c1548c3f001a2d9a531cc53001a2e02530ccff2176324252bcc6b03de283e8618c84941b1abc3568a0d141e159c5054a53a1a6072a515c00914530dd429b836f01f6) (ReplayFast.packedGroup 6 0x28540cd8a0087370e6c51d83c50be60dbc1b082ba878b03ac23d83c494770e6c2f9809d010614ec294836f06c229b41f889ff057628ea536c22501d60274041853b0a5244fc1f88a5f898a0f4a51dca5f0d5a1aa453c85f714e90e6e112809d0d5e1ab41cd85590b1e0e9c5218c6513fe317c1bd839103361de43fc87af142a280617b8a0118e928561b48361146e0be24f0c53b0a62277e11a83de873717cc11280eb013a020c1ba836f06c228ec15d8a4318d6267c4ef8a1513c20bdc1cd912513e7034c08149df873227cc4ef4a43847a027251dc5f30ac528de075854b145b1aac3548a0d898619a23f0c7c70fc1069e0cb81a68ffb1f1c3fe4a058bf628324fdc3750a760dcc03280ca93f31abc35689fb14ea15a453948db8d5a1aa453c85f514e917c60188a850ad22812075c0eb08b6027404185f10ac20d841b982490aba15641b7822113f2236c1098219035600241cf89bb006e289e15d810091b7027404185f10ac20d841b98249044a2c0c2f8855d06c215841b782bb11b60274041837304920894075845b06ea14dc1b482f901a2425a50ac6ad0d52267c11e8c6b18e631d43458031164a15a451749f9813a020c2f8856106c20dcc1248225044215641b7839911b6084c0d589f90011236e04e80830be215841b08373049203ac22d855d0ab20dbc4f9823d11b2236c67149f386de0d846358c73144617ec15d8a0c93770dd4294836101a2060a0f7c4c904e903ae04e80830be215841b08373049215641ba853b06de088411289f303de084c10c82350356032c00489bb01d60f8451b49bb86ea14a41b0813f030507be4f983e1013a020c2f8856106c20dcc124822505ca15742ac89bb0736267c46c8c6b199a0f4c0cc84ab190a07bc86849bb93e6027404185f10ac20d841b982490d5e1aa44cf89ba93e717c450a89f281d70e6c075803a942b027404183730ac20d84124855906de084c10c800d001208944fcc0d1141d27ce04e80830be215841b08373049208942ae85590d52277c520839b13c231ac671823d14f21a2c5618ce493c3257c35786ad13c2288a4efc09d010615841b08373049215742ac836f07320e740e98c6b19c608f446dc2bb078917c629b85290be2157c240809d0106152c35586a906ea277c33582f7224a2c4c46d49e18e5227cc52248db8a5214ec04e808307e20f3c2af855b11b607540e88a6d14ee28ec1f18597158e331a46dc09d010608844fc8655145a278404588da93bf14a429d809d010617c41f8855f0ab6290c11281d1144e280c1c689d913be288c2cb8a14944f17c4521822503a214dc294855f090214ec04e808307e2156c51389d903a629de1f18cb8944f1abc35686ab0d522b2c58b8b1d16322c6c51385690c963392538cae31639290e2f8855f16260da41b082f90a6e14a42f8855f090214ec04e808307e2290c0ea83d3028605040814a6d8d5a1aa458e8b19155617dc6774a4386d20d8417c85370a5217c42af84810a76027404183f1044229041e783d30caa050451bc9f9145b023c04888b28be30274041836106e609241128b030be1283e89f8c6e8be31aa435685f1146e116c30d829d013a020c1b0837304920894172855706d20be406889d9142228b446c8a0f18d528b62f8855714222764516809c946f0274041836106e60924112854b0d561aa451b866905ee12ac89f8c6518d227fc8734a37813a020c1b083730be2092411285290a760fc42ab86ab0d520da417c80d113b2284451b88d919723394666837b07c629e45828a7691b31ab446c4a37813a155c516c23d143b020c1b08373049214a429d83f10d5e1ab463589ff12be288c39489f38b3227ca394c6af0d5a28722f8c09d01060d841b982490a5214ec1f8836f057614dc24086ad0d561aa411282e50be21d8451686ed071a0f8c0cc823d078a29e453a8a77191a336432487288be30274041836106e6092411282f70be244fc4ff4a2d81060d841b982490a5214ec1f8853709021d841f18a40944b13243344a1593be1ab43558a2d0c9628542b48ace871b332c1c68cfe8ddb1bb46394a21a2c63242501ccb919c6119466645f18a961aac354866905ee12ac89f8c650be231ca4ffc3e318c927e635786a914e226ee53d859714fd23664dd8a6d1406159c4fc46ed98ca119463441d38d5a074c51045f1a1b231a21c6c46519b9074e3568a3721ba289204ec54b0d561aa446c866909862364354854b0d5619ac04e8bc7071a157c5ef819b0ac22f3c1bd866909560b942a386ad17a6119421087910f3e1d1c13b827b0bd22eec1428bdc813b1aa42a586ab11b219a4261838d0ac2156c4ec82450d52152c35588d90cd212ac33582e50abe027414e81d319de14dc29484810be2066c63e8c85190211944ff409d8a520e342af85610a6e120404e8009048a08842ad837306de075c0d5821b005603fa04ec0d3000e0e3412282210d52152c35588d90cd212ac33582e50ac2151c35683750a760dcc1b78369013a0a740e980f301d202a405183e10dda08d40df80cf052a00fc2f383a7086e32245218b09833609e2521c7470f3e1e44521841f1969290e3a187f90ef2232e1bd83908ddb2364354854b0d5619ac334838d048a12ac172855f0ac2156c29d853722b62c241e38cef0be317c465c8a43190917c629b85290902)) (q (ReplayFast.packedGroup 6 0x1cc1c8868b08ca288c5e981cf07c622fa35ac76d13ea280c29b8529090219141bd853b06d20d8417c897301a20fc400483d3073627640a0810301fa45d446d8391991a2f7c5d8819b07c6010c00286b50721236e354868b08ca288c5e981cf07c6237446d49f58eda14dc294848106f614ec4fa86c1044a12ac12283f114021aa458e83e317b127d629b8529090219141bd853b06d20d8417282f912e60fc41e984ab13ea28063458cd917be27ee1f190b693eb16441bd86a9163a0f8c5378bd292e7027412281d303b224c40bd8aeb00111db60e68c730e531a2c5874727848a28fa323c2390c3f01cc00441d3848a07720e6c6ab0d52187c2a48647039a457c66541cd839a191c4c98cf4839b0dec323861f0a92070c0cc836f06c20aec4b990e919fe28841f980d303a6116c0e687f90f5e15142ce859f15ad074e323861f21d233942a481c306e60dbc21a84c513b244fc0e98223035a084a13ac9fb04e91ade17b82248c8f191c66046538a8a1ed4853879f13462a6a323c61f0a92027435686a90ca6191a0e6c37b03320732323c1c30d6e089411d86470b222854671868b1471191e4fa86468d6f44fc50980d5098a1ada0e6c7790e4e0e544cf81cc8ca7186430b845b053a0dec0cc85910e52194c1ca47298b220dec0cc828a8d77164434586ba8d6f0dec30f854903860f4c1e88433086a0f841ea89d9086e116c50883950eee1fd43b68387193e32c43458a228ca7267c89a461f8e52187c04e854d0b8633d230fccc10e5202742a685c30386194c07585310a520dcc1b0861f044a092435b83d3099603440bd8a368d6f089411d819907c21ada30fc729013a153432980eb03321ab435482e5227e03442c88a2f07a612ac0a08a370ec20f8c5e98bc7214e187c551476183321ab435485450f5e1fe43bc8a01072a08f422d8760945f1ca404e8653227e153407583e1145d28de00480a5100b20143064a2f81a2066429d852907e205ec004860d100a028c11d86b79402164435b460d81f6183407e499384ea0bdc39cc6ab0d521ce23b0ca7d178d1ca64b9872901aa070c29d852906de0d8415d8a5f098a0fc40bd80091326051a394d13f038609d43b0836106de0aec4b9809d0d5e1ab42a685c1044a08ec3948a150b22324467f8cfb055218941f98593157528561bd81990a8a26743d781e503d21fe4393907701a6298c00449f583860d841b782bb0a6e14a42408373142925ce29b85290902070c1b9836f06c2284c15d8647142a0892323c1c306c20dbc15d85370a52120407581990a620da413a84cb0ec2089411d87290446191c6488c3919fe29841c68a6b07a20aa409187a712e5191e294853104ea132c0e1836106de0aec35786ad0c8e1b044da89f5186a336464682eb095e2b7456d8569133928760bd814501fa1dfc0044a1595720922509d13f14260f4c0a08143038614dc294848106c20dbc15d81029427070c1b0836f057614dc29484810a762ae489341a183360682507c09d0d5a1aa42a686190c2e154414e845b0cb24344502c4ab07a1187e14e845b0c3d280635686a90ef21c9c1ca8a0120ed27fe2a886588ba731cc0cd8c6506f61aac35485370a52120463486ed072a1de43fc87430f16108420e84ab0ba609dc17289a30cde31d22e9c4370d5a1aac13d85eb18e218942e98b3a87230dec1ca916d072127ee35586a905ee07bc33749f588ca27d22e8c5d10b9a2a624fcc2eb095e27de56e8b1115bd268604e90e50a9226824f3d0890721279604e865318be31a460e8c6b0d5a14ec29b85310a520da41b082f918ea132c17584af162a2b742b383bf1589068614181a09343027435686a90c32185c14e845b15ad237e89f86ad0d520aa42fd85f918422684573811b13ed1ca6672872919091b963cf86e48cb30dcc1b781d50cb2084238dc1970e35075604e86af0d5a14ec29b858d0cb20f020e9c1d3144503ae1bd837d1969027607588df06de15840ea83730ab20864109800d001203541b0809d01060924507822493271dfc07d48df91be07540e8855b01d60dcc1b783690442089450a80d51552002246fc09d010614a429d83f101d6297c1b0809d01060dcc1248a15044923764f3808b11bd23664f2808b11b922fe35686a9117e427c1f948bf8bea17ec556439b86ea14ec1b980cd0016032a0eac0eb013a020c29d85290736156c2b083f111b232e453b8c8513f222fc0ea8a5f033602740418375224a30b40238aa712bf116c08148bf8736156c2b085290a76027404183f111b2157c6718a7713f222fc3548221044a257c50a82f719ca1a2c0188a2f14f200240eb89fb11be022c546899301da01024fcc0d301d523661cd85610a5214ec04e808307e2157c46c8cc707c622fc1e248d987361584294853b013a020c1f888d914460f1451b83e30d16332a46cc39b117f15842ad89d887370274041837306c209241cd47299426295a2f8c6250c010f163578729078a15b42b48aec878b1abc3568b1f0ad62bba0e9ca0503a50e6e075809d01061abc35686a906ea08841cd83c50ab215746398ce3047a23641cc89f9079e297c32a9125117e17c21e2c39b013a020c29d8529078a29b4639855707e227fc4fc8c6a9403116c14e861a878b0e6c112809d14863194639837b0aae27fc50e83a707221de43fc87af18be) (q (ReplayFast.packedGroup 6 0x264c30c82b918dd03ae6608035071a45748ad80eb0a7614a432a83f107a612ac2c683e3039a2f4c5528bde8b1b0194294853b0caa0fc41e984ab006a0e348ae915b0a6e12042c686c119a22c4c14e809d0d5e1ab435586a921a2290417281cf0cd615242c346c1991a4364640458d8caa14a41b0837500ca14ec1f883d30992060c1c68537090200d404e858d0d6b080c0ed465580ca00d41c6915d22b614dc2948481013a14c412281d30e62076414e82e50406195425586670a9a153c2bd8cef089e334423290d116ce322c63c843f075a2bd232ac20322ba1aac35486690a922632329d07f0e3916361ba853706de0454080438d80ca0e3413a8c64871b01941b0836f057614dc29484810a760e341f883d303de31cc5e183e30ed90e36032836106de0aec29b852909022ae4578406580ca3302149c1990e59019601a809d0d5e1ab4354853b0a6214a41c6806505260fc41e984cb0572034430c81db0a920fce3298584872308e41104293813a0e42032c38d006a019463a829317c20f8c1f9429380ca31d40cc838d1922337401a86b50d820f8411d89a080cb0e3401a87d101d614ec298852906e60dbc1b0806507e209241e783d3044a088432a84ab09960b940a0814303aa077c14985910b1a0f8c4cf899d17851636356876118d22f0c62f8c710336296c50d8b1111b101961c680350d6a0f8437680d102f60024013823b134231ba013c09d0d5e1ab41ba853b06e608840518065019e009c014858c8ddb0e3435a83e1006a1f4435686ab0a6214a41b4836109960be4112823b134231a462f8c71183a066c4fc46b5806a0dd429d85310a520dcc1e783d3099603440bd800903aa029403386b48d8300d41b48361044a0b9417c80d102f6283c004880501450fce11e89a084f3066c14e8278871b14ec29b85310a5212041c683f1079e0f4c265853b0a62034400483df00e645d4111814101f90e3629b8529090225cc29b852909021abc1b7836105761b0463a8c9119fe0e3415483f315ca2ad2360c36106de0aec29b8529090200d429883691572132c17c83d1044a088c36087a70dda0f4c0cc823b136a1b0455c809d0d5a1aac1f080a111be439466c8c8d186a15242a784af05d627dc86a46538a7614dc8a483c08b3b0b941138222839b16742ca8030806b33040e680350d5a1aa404e85c521890f1612280a8839b00d40e6809d0d5a1aac35483c50b861ce433486190c2e0b94255829d08b60ae462f8c690ba7066c86843c5878a174c22d85290a760fc41bd877919ba2f841f186528ef314a429d83f106f616441e984ab0efe066c2a287af0f6a1fe43cf87790f220e541f1842117a51dfe1bd8c8113f62f1a2e9c5d3006a1ab435482b90c35174e294853b078a0fc401a837b039a0dcc1b08c7518be31a41248bc30b220f8c11282e50ba6116c329cb23216d174e0cd86ad0d5229f21e2c035013a0e4401a837b039a279463a8c5f18d216440bd80d1033600241e2845b0ba218343bf8545028e1ed42558a9c8ba3066c04e86ad0d52186414e8652878b066c06886ad0d52186c50e829d13050e4615c81d2806b1aac35480350722171c5064391806a0e440e6853b0a6e14a41b4836119fe339463a8c9111ba066c61c82f9044a09141f88be107c6011c1df8aaf078900d601a83d3095617442e98ce3199a2f54389c3e321b1174e01a83d30956174429b852909020dec2e983e3178e2f4c5ef819b08ca1c4a2e9c0350ba614a429b848119de14ec29b83bf0789174601a83d30a6e14a42408391039a02742e885d311b622fc333854c8ba700d41e984ab0a6e14a4240837b039a31ac62f86ed18d2174c0cd871388421e3c3e387b313b215142ce8afe8ba325cc63a40358a6e14a4240837b013a1aac29d836f07c20fc42e9824503a607641128221053a0b944b987130b7e0a4c01a8c8519c6280c6668ce1033609e43a187470ff21e7c3ee87910c02174420e40358a6e14a4240853b07e20f842e98973048a0894389866707a216fc04e81d305ca0bdc11081d919a233bc1bd8465053a1abc01a800913b206ac0398aff22b627844ca4035853a1abc07980a300da454c01a899515fe066c4f0d0a70b26167c53d4713813a14a429d83f107c2174c0e9829d048a08941728537090225cc17b822103b21aac354837306de19a42a684ab035a456c10d8cef0e26321450190d119991c4e8ad82e5053a14dc2948481013a27d4004914900161c4c4f0846522da2ffc66b8c9b0c4a43ba4fac37306d203cc57e49e186f61abc57f899521a2429c64d859307562bea4cac36906ea14c40b186ad191630845f78b970c4a05444ca4973848a08941b4836112e60be22e9c1cd18d6174c62f43c58eda1abc35683c513ea073c5208a450bea2c8245fc09d06e60dbc12281d30152029c11081d901e606b4004802704351db645f86ad0d5229c21c8c53b0a520dcc1b483610c8a0e443b688dd05f20894111824507e20f3c06989e10c8d27d635686a900622c942b38af291b7027412281d3015203cc46d48dd813a14ec294837306de035452f83f1048a074c4b9822103b2002407c81ab0436009c05148db813a0dd429d8373048a029c10f81d90012019435ac027019d0e46322837b0a7614c4294876d13ea280c35a8225044609141f883d3079e132c068800913b2) (ReplayFast.packedGroup 6 0x9da5a1c6ad0d562d143258adc968342641c246c38d860e5259fc3a508b62cf64ec83d2967718942fe4b398b22451a59bc383227a069a59ac3a5084e0f4a599d0f311952cc60ef8b2f844e068a596c3d507052c9e3fe865e964b16448484b23847a0722590c047211d2c7655f8773087e2c6c51fca3f07092c6e21f841a963345141c24b17a2aa1d9258ac7e121692c460cc907c96172c148a78cd6960b10fc2228bfe80bf010c02f475186de0da43a84b038b26151257fc47f0c352bf6867841e95f7192c3d44af58e3a41e40e54af38042232c578c6db0f012bbe0fc81d895db0eac5094aeba2c2232a509c8cb14261dda573c3ab228d2b9616a864095c702845674ad784c216e2567c347030500de01b82dd02292b2e5e48bcb0a7d2b1e2e384c701aa10ca2b8c6250ae12b0e1d38588956b2afc2104aaf88ca0e52556c67b22aa4452555c29d03b5290e2a8820d0776290c0de83a104ce2802554c2a903952a9622d8aa3886e10c254ec45b086e10b254dc29d20ed2a660dc8a8d86ca0dac14a4a858632096c1bb4a7f84f629ca53ecdbb088a387253dcba1173e0dda53ccc2b18520dda53bc2a9038d29d621f85d694e70aa483a4a7183be0722537c40d0b7529b683c81c694d710fc76d4a6384ce16e252bc55b14ad298607d849b0901296e232839294af07ec0ec4a4d851e2af2522c4ab083d290e2a8820d07761622520c41d147f0e9c22d83a29477002c06547638ce219ac1a28762947319cc33483170d0d28de16a863e945f0e0c516d13d0345288e1d58382944308ec83b4a1d8ada180225ec1e9039512d625a84bd0a7d286e85889e2942b171c21a4a13a1320e0a507c55b141d28463598382941f0804506c2ad03b5280e20685b89403101c2dc49ff84f617aa4fdd0a5161127e6221841c93ef16fc4fac54f0a992796852827693c7078c0d149e18e320d5a145c28b072527662558420936b0b940a249a1850641d24cfc7ef0cd526561d58392932702fc01e498d87620e4a4c1c1f9037125ce31285d48f771eec2a2495b87261b0e361841c929f423c49bc74720e924d614781f715792436142907491cf103c06648dfa1320e0246ec7790e81236e13d81b891b30eb41c948bf887e110c76048a99f4a1104765480788820e1a402c1ed03451fee0ef81a28ff3093433647f5957e1c823f7c3210d0d1fb614087d48fbf110c14287dd883a433c83a47d78b7e1a0433846df88821ee202fc0ad21361b7c02f47d5a0ea1f4e85981a68f8f10fc20e47c386fa00123ddcabf08391ee620e87b5a13a0e1a3d9c5bf164d1b1e1be86c68f630df453744fd84ae13f23ccc1870f311ebe0cd90a88dd3062c3744737860e1cda3d5c18921f51ea60cd8b108f4f066459747a58d4645423d1c48d12b51e7e56380308f371a8c454476b85ae43fa3aec6ad12190e1e1bc83868c5b1a94316462b8d4a18aa0adc18902b505660c4815882bb06240ae46938d421a4a1c0c37907010e161bc838487070de41c146298d4a18a233cc6a30cf1068e0cb81a2871f0dec1c7439386f60e4a0d2c197034902f60c680bc8173063405c45b38d4e16ca085c18b0215041e0c581068cf71a8c33d46778d4619da33ec6a30cf91d6e3b5875a8e7f1dac39f47198f521c62002c75d00091d263ae87488deb1d7437a46db8eba1b6a383c79f0e0d1bce3cf86f28db31e7c36c47858fa61e1239ec7d30e791e463f6879a8f07201c3c1478f8f8e1f5a382c7c70e091bc63e386f08dbf1f7c36f477f8ff21eea36bc7f90dad1de63fa87d48edb1fd43dc45458f6a1512290c7ab0a411d9e3d285208ecb1e8c29043578ece0d5a362c76506ad00163628004883b0df420e442186fa10820bac18702e905de0c381768177063405d4769833642aa13bc19b04ed072e0cc81ca838f06640e341c9833207221cac37b072905e60c3817882c306440b0406f80de253a3b1c6a912690c8e35583228ec3065449b475f832a239a247c18d091d1ce635391588e67065c896472d813a43da376c2d722551bae0078b468d831aac87e40cf832a033a064c195019103360ca80cc81970654065415f8322057a0b2c19102c916e635785b88b6f1abc2db45b58d5e16d208ac19302291a1e35586868c871ab4321469d8d521a72320c6ad0c8118fe356863e8c7b1ab431e4183831e060a34dc6a90d351a6635486988d0b1aac3424659863e1e9a0f8c1f106ae1d8c32ac7ed0e6518661ab852122221da22c6c75f06ad10ae1ab876b0ed10fce0bd80a4871b02fc03d4375817e0292032c545214e1ed43d8879f0fbe1e443fd89e3084100d62a2907b0f85009e01a8065004e11f43754027804e01940b1c5c71459009e01a816300ca14a429d802707e20f3c1b9915d06d20d8452f82f9044608e403990da83ab1644526402782c6019401a80d3001202740e9824512e603e4013416380ca14ec294837306d20d840b183f10492297c3f7416380ca00d41b4836102c6297c1e782f90446034c0ea8009035619620b1c36106de0aec0328035013a0dcc1b4838d098a0f2c17c82250446027c0508163001203ec0819175084e0fcc2a64163813a0dd4298837306d2001c21581630a9a01e41f9c55104710e360328035013a1abc35683d101a607544ff83f2852708ec11240eb86f60a4a032c09d0d5a1aa403280eb0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x125c25280fe8aef16ec342857713ee1a1a357c00b02cd1aae23f83a48d532b0408345fd894e190a2e6c90f141203644a8453f8aa206ea29dc4c307a114de110833b044514c626f84e5086514a603f807904ca033225ac201055e076a013c02715090e6e01384b486ef009c474436f804e1faa1b4c027222d0a66013876a852f009c88d4275804e14fa0b1c02706ed027614c8363052d0206005810f0f3d0166232838e804f009c0b18cd1013a0164013854d0102170c67741a18d660e12040c027013a01642a685bf19d6322452a86ab004e1aa41b482e50cde12ac1118227013a09d420f87890f2642c43bc874918de020483a8973053a337c0ed915d03be0684626436983360df4013809d00b215342df81630d5e1aa429b853106de0da422982950102302c13b8443214a2a5c548859321690dce255897486c30f54018c3e1079d009e0188cf5004e16443c28c8918de066c1b985c519a20df41cd8ae90a8a41e455f90cb06c22f621cdc29d0bf90dce3948cee86c3009c04e83eb167d0a6e17282248063027401881dd03b20a6c4988008853700c4112836106d2027417c82e5044207641b98a2903560f445c9823909560a6c5828c890dfa2bf466842ab8bee27c2032c19b00c90a6e02c82350ea105ce08e8980806309140188009137605cc0698cd082e70da41b08ab71912088c0b9829b083e1e4c3a480d1082e33d402c86ab0a6214a461884cb145a0bac5a18adf0d162bec677429b9912105c3c28cf50d5614c429480d11862132c51682eb16862b7c34585cd19de16f4675417399ea12ac25783d1186245340a440318f0a33d4018868b19de16f42e28c8919d633440408173044628a465383d1087e12ac4ff864b15f905ce6448ceb0102334467a86ab0a6e14c41b7836905ca302c14a845308862bf43248a9482e3010c8474081850a302a018c245073608ec0b9821d00622eac354853b0a6214a465383df06f20f440408a3d099604f4155403182e200c435485370a620dcc1b780490016003c8ba8b7b194e302c1bc8a3d19a211442208a4f12662384129830d002a08ac51a910d04361f342b2873882e7009c1118ca706f228f40b9800f191231346688ca70d5214dc298836f06d2302c148845108820a0454b417380621aa429d853706e60da411c829b22ba00340d590bf160a337c1e481730ad228d2514c53b0a6228a2516ccf518620bac5164a3d804e33d42c88785013a171459a8cef19120f840cd8034945b30c467a86a90a6214a466884cb15c128965338a690c9229924ffc5d7083e26c655f87d8935f069c3fa841e93471d2413b4939870a44f40d2488b83be06fa404c501066e447a396c72d070d1ea649c89b1024626ba3cfc0bf00751c3e17b82228d9b1b34387478580b22d9a3b3c1df0ae91cb60cb91448d5b0664529469f83d2072233bc47f057517f635686a915fd17de56f811b133517d623d84348ba31b8404b438d80160e322cfd0b1034915ee8878766806b00d40ea4463887e0e1222fcb1516990fe685a83d7a14a41d21cbc773070907be5168384839b0eac4c541b38476088202cc549013a1ab435586a9036633d433481ef18de455c5c08cd1036633d45128c310d521aac2a486690cd60b942558b530d5a1a7c29b853119de15ec6448059006205c40e683cb01020fe426b839708be118c367876510161e0c33b83d70b961ea4541439782e2334435686ab0a6e14c4210878b0f26459c3a485fd04ee1ea413d8ceb08a217aa0e6c0271702334404e83a5079e116c1ea8ca70dbe302a02ccc89004e073417284ab013a1abc35685930b3e01641d28b1f08b617dc2e9405999ea322401381ef18de0b94255809d0d5e1ab435583cb07d62f6402385d10842174c3c6829d0bee1c0c3cf81dd161a2d240988397043a135c3cd8b0114a220241fb80590f0a0f622e8cc8905ca1abc35686ab0bf617d45848abb15022c345a48747039e087426b8707147a2944098824f061a01643cd910b045515ee6688cef0ba230c4255837d216a2cac2108b130af617ec5158c888ba3066c644457b82e200c4255837d16a6027434f907d216a1c0c5958421083e116c22f846309a60e941e583eb01022f641fc80470eca04c48aa879a83672e04668837d0a921aa429885290c8a16440d98c31099612bc01383d30e5a0f84677868b11161aec57482e50f82089411d85aa836716445c08cd106fa15240688c89036615ec2e88cee8af7066c2c8837d0d5a1aac3458ae90f6e42d40b891670e922cac2fe8421083a17344d1843719d627fc13b41b39912066c2c88cd106fa152404e86ad0d520dcc1b7845b0c2e33bc589868b15d22c3c1d183a500121f041f085ab047607648a4857b0366086a5d0c199172f434c8654a258a921aac3548a248f631a2c3d84b93898a0f425c0c09d170244c40134b81970211ec0134b8181a6152421a809d0012131429d85370a520d845c0854f004e0fac1d18183079200b407e4b8181a6152485f843096eb00e42bd803a96df116c1c74b6b846a003c0de4b67813a15325aec00d03f200fa5a3c00d168d2d5e2e3854c969f116c2104afb8c92192c35686ab15f609dc675827b0b7a17a25a6c68b0bf92d2e0f281c8968f07e40de4b0b850e06923bdc77b11952c165858cad160a326c2218bf4968b15a457b4afd95fa) (ReplayFast.packedGroup 6 0x284a1e3c3e314250afe1f18aec849b14fc5408ba509e207dc0cd879903760b3c16d828f03b615842af83c3049a35b46fb801b1ce109360cd82bf078e35a46b38d731ae20eac12643c78336006c1e342bf8336341c6f98dfd057e37ea3cccba5150218f60fb8547141913c60fb82d905a61b940dd4485833635ba1e3ce6d1cee39d415fc3b1049b1894443408f95022e9404781f704970ab40eb40919066218c00c8884803702b440b882900362072047c221174a2a044178233045e058c19c81d7105e2a04119822f02c60ce417a833d05e60cfc31e82350a7e2e940fc81a9035600240478a551436033c20483c4811f16dc5d28b1f105e058c19280830192023c04885230a4e13c4292850b0a0a1a140b283c7049a092c045887910f621b4435887710ea21c443982bf061209643cc424b909e216c4298857090a092a048cba5163e020c04783f10a5e100c50c83d0811f024442a808f1035024640c8823012220b240cc08b011e21ba125c24b031a100440c8599112120664138819061e0c24420482789b6133c42348198d4e186415f859911010afe15f82c310fd09364198823104e20644148837106a20c41268189061e159c894463d974a2a04119853f14ce06b40d481dd0a96157c320863d0a5a127c5e7c6850bdd299e0eb8ba48a7f2e94540882f0aa207ec2ad8a670b0e2f1c5e5853f104a088229fc23f043a14fa5e5c223044a08cc1178b0d8486058a533ca81174a20bc58685510a7e08cc41282250486058c5e38ad70822299a5e3c55b03f60b540ed4825843a295a29fc1fb0442088c444853f04860b3c41243f5846a0fd2130c40704c12f0e2a8888e9777154c364426184c225442dd43f58442088c29b83f4909713ac4254bb584be027c0654bb1887e28a258bc52307bd2b6628386650d312b061a4833f0449293e1a08a4e94870d245a149838cde219e33985bf0d0d212e37e88670d0921161e783d307420e94421c5031581143e2878ace811f023c046884e907f14dc12443f5801e08d45b581b107ea0702412c31102c51ffe58b867a8e0315640068a4287eb0c441fa454385ee052a269c22304420cec1fac25d02c50ece27681668637107c4d8897285f7003410481be84530ed41c141b1846a003c5b582d70381015e0cd81990636316462e8a81046606c402b83e105f600042a18223079e0f4c172831505de0c4418b82f107aa12ac79d81c11fae003c0068de71da235747e9815116fe210c41f884110961c0438382bf0dba42643ff805d07060e1c32f83f504a20ecc269822886372a0411981b105122a040d888251306074c4448057150208cc27f831b001e0f840cd8223062a0bbc56c8933176221145da882907c63fd46b483b5200921160cd8e711c8a345c7178e6d076205444224bb5815a0f8c6b44bb19be60f8c6d24ad987c220bc1e183a5092e0f242938ad8930707444c148258466094c0dd4821815a008227fc00d03f22e02114c4ff066618620d8ca810a8e2e940ed81b10aa20d942db823310d2074c17d819b04460c5417787c901923d347398d6f1bf202b44108819104a20cc0a88228975740141d68ff8974b066c0cc8fd4970306f418c81be96cf11fc07f488983f6156c0ed4867862e088a144c1c104a70c441114057950208cc1b2819b04a628042dc85b710ce103420a855111120a2441680571bf1094e1298b0e930708cc1104869968e07e4372c54703b50a26119828886370d9406480cd001e103c0e0831b00fd0a26375800f06360702129c23b150208cc17d836503360664111831505de0c447ea8f4d048a39cc37287c91bf221246b780c9015a20644128151104208a60cb819b04a608a439d874d16ce0afc1444849801a260a3e4c6eb001e01fc0dc840f03f20332372ca810002066c2a188691092169c3e486e5012e02ac02986eb1bf12dee18a822296cf210c029882696a70eb41c14b438a221a7259fc2dd01f52cd60ff81d6963f15840ee4037894a00da58ac58304352c4e2ad89f6961f08941898220961b08fc1338220960b144434d4b0185de2bfe0a28afb863e088a570c20303b12b6656c83d28c071a2c3014ad9879e24cc560c49706ed2aee1788222952b158454a4ab784420ce4556c2d115052a560ec82d1044a0ce4542c22504422a0e131831302c52a060cd81971f3129a6222838494cf07ec2ad858a94ab066c7394a5383ae293e19c822492a308bc110482f833606640c8818f032a316c4a886eb146a2e545b2882f015a286c5e2482f949e066c5f68539032a063c0c885330326206440b80d9105e0344528c0fd015e051a527c19b0332316c4a88a3516ca06440ca86eb172a2fb460f8151145a20640568bc4946b06540c9800d146928f60a880ad103128d60fc8038945b06540c78a1a945327fc1c34a1b848a028a355c55d0d5528261ea838693ff427420f49bb874e01024bac1e30392286c39249518336065c61e4261880e09842dd49338ac20e822a0c5430a824212498c495121f142c13a48e984ca2b622d0c19906f61dbc3b9907f20f2151446585a10391238605f800b071a1fae03c831f22411f36067878584be08823b5c609146d1d7624c86408a3f146c28e851f0c960cb4556475181a611f42e284308e730b7c3ae4729844a0884189826504711bf61908684894f129c17081148d67)) (q (ReplayFast.packedGroup 6 0x1ac436a802303be078c0f68c61193a156c0ed829d18ee0a04139487d83260644478836d031e0d9c07e80af125621d606e88718522246a436c5390a5606540c7853d0a6608ec045886c838f064c0c78905032223c40a289230236308a0d7c1250016003c00381af038e21c443a828118ed21d60c9818f01f60a74417836d06ce31dc148887d129d21c60038193031e071c092800b16d203ec00a800f035e14e4295836d032a0d9c29e853310d231dc1488281137e281c04281cf10db028c56541c7800e0494007800b035e063c0c9886d002a071c06c80d7070a1dbc83c80fb053a21c443f887520ee2d8a43ac195031e21d41b6818f06ce021414889be90ff06540c7823b010e028c5ac48778a9e18bc2c541c7800e0494007800b10da00540d7836d03220d9c0e38b6490eb286c5ac487186f220bc0ca8191000a1ac4508877521620f541c2807d01b6089c0d3486d835e0db40c7819106e2064c43c8955042221b4437c1cf01f521b60c8818f128206bc1b6819506ce028c4b1808b178a071e148828112cd06be1b68195031e06441b8819316c2005407d81af1282255410881cf0146071c4b141af8326063c5b080fb002a0db40ca837101ae06bc50389bf0422073c0518a59038f022c5df41af86da0d9c148412586da06540c7819106ce0dc41af8b99110204944568941112226a45c480d710f226fc0d78b8c824b22045cc8379000e20bc1b68195031e06441b3837106be2e240e382e5110e0514451886f171622445aa8125001a21fc35841c7971222045cc81950322071c451887701b22e54462886b872e1d1a0e3cb8911022e641b6836706e20d7c43a889110d62e44438886d10de0a745aa81c7001a1c9443fc91f171921ae440889117122e641b6819506ce0dc41af819310fe2d5451a8041171a21e443581cf10d921fe5c4888117320de4417886f10ee24b443f8746925b23145ca491fa13242c41c280db0349231606b8272912306540c981df002a01045aa488d96821dda440c193032223c40c78905110e21dc5ca88810956001c07e845b0ba62e7c23d8b9d072627ec3be4887800e063c0c882e5023605145c54885866e24ba43fd08f010a28b45c2487981b2035c49c487190e22e2243ac195031e21d2438c87f110221c40ca819300822d5443b88791732001c1b6818f06be03f4057892b08822e7c3a882ba815f14e429980ae9103064c0c78905000e06440a3892d023a2e2a43fc871032a064c0208b55172221dc43c80070a72063c29980d901fa116c43f8015143e03ac228847b173921fe29c836d032a14cc1af88cf08a221ee23e82ba90f306540c98a0b123e00544624877800e063c0c9887290e32e44003818f03262e244388873853a03ea438c1df032a063c0c988711132241443988758476022c0518b8490e72e641b6836706e20d7c4398b55001a2e340e3872b0e4a1dcc858838501ba0692439c023226e071a438c1df1732001c29c836d031e0d9c299837106be064c06c80d712722e340d78a8908a203f422d847b01d62e72437c01317320db40ca819106e2064c45188f1002a2554435823b10da0a740e78211172206bc0e38b8912ce1cac06d839690db064c0c7800701f521ae0c8818f1282065445180a312c6022c5c24869800e14e41b6818f03220d9c299837106be064c5cd8c6116d2003c620821117e6078c4aa89a91222046406c8c2314a2287a431c1950322013402788a290b70ed41d58b6c90af0b4c0ed485588122ed240bc2d7102d20761da8625070a20742ba42898a8e08240b182330511214e2578420909f05ec55980d1109305140b3c4e302cd211e1dd83a090830f8c1d588ca81770b34249810922e602ea41bc08b066a05e241ac2d104ba073c10c4833859a18a2418c4af083d20b624e8495074520a620e8823a13a0e1240ec7730f791dee1f583ce8b6f156c2c4453f8abe440a242c2b303b9032620980cc812314141f8408f83f200342a8855b14ae06fc5a3805783b60d04167802680372e94242823f048a2a040478223046a015c4178bcb0dca032429f85b70336006c16984a703b615841e1877b10c6024444688850ada35b23bdca81174a121411f824500ae20bc0478bcb044608d4372819b1ade066c540808f044608d46fc8ba5090a091473980ad15022e94242823f048a015c417808f1796088c11a86e500360b4c0ed85610a7e0f0c25380c90336207441a88290ad22eaa00dcba500ae208c0ed856115022e94242823f048a015c417808f1796088c11a86e5047600040cd801b1ce637e46b79007015a0f8c1d8877b012d006e5d28485047e0914540808f044608d402b882f17961b94064823b0a7e00040cd8df71ce235b480280ad00360f8c04b83a70ef71b8c3bd4823974a2a04047882f055a2f2a372c00d10460b6416986e5037d209e11a8222904700e43af8b5c90330f241d14057974a1214121823f150220bc0fb81cf00ae058a270c34b0a2a060a242c08f044909362708684811f2e94540882f011e08fc1218245043a09340b18311062a0bbc42487c901922064242481b88162e3c1ef4819833639cc6fc8ee9147a3d32126cba51502093427880cd081e10241e744f190920b3c434424d95022e9427881f7049a003401c424d95022e940fb824d001e2dac0dc8547102f0b3c0ed4799875a) (q (ReplayFast.packedGroup 6 0x14f429983710326012403c8c93001e002c1088c4317ee11445b683c103c6110404388b9002e244a0bacc63032a063c0c88175173a01146128c7b10e62e7402280d1184921ce0a282e50146063c0c9823b10e6430a41dc2251006050c33bc36d031e0d7c0c980fb0cee03f2401c8030086011c5c54803970a01145de42738d520f3c1ea82730096200c64e883b070e11046004871a0ee2c24437c23b053520ee3b88b2b009612ac20f8441180d200e1e783d504e6012c20b84ab100620ec0218b9910de0e0c3b88b2b083e02bc5c4486f86da06541b88193074e0eac1da8b9d16aa24cc434c04100760034109483b879e0f5420b85390a5614f42998acb10d220ec1c34869882e1dc4595883b083d218e17282769007200c5eb483b81722ee2401c047079e0f540008003194630bc2648cf310062ce2415c5910a89200e65183a7076a2de43d8c19503261b36005803a84e709cc366804b082e14e4295818f0a66064c401829d0f61200e08080fb090203442ac89f709951ec6366827306be14cc1b6852b0096105c3d8818f0322064c00084ab1006156c4fb80fd0996116c0a282e521a2321a401c36d06be0aea3d8c0d109962c4c15d471588b603f2386c5910f611b1e36381c884e70f3c1ea82728e1316e42c746cd879e0f543e88273809612ac1398cab181e11045144273809612ac5d88ca2835f063c0c980d1057203ea0bacb9d00862f3208cc29d0201012e0ca818f035e02940ba81af0cca04641b6836706e20d7c000800307c2012c53d8b9d16aa130c5d98591173205de1d6898a80970f2c0bb804502ea06bc33285390a7a0f040258c9882ef01140ba81af0cca14e429e84c50782308c025c177009505d60d786650d520f2c0ba41af835e01140218272835f04645c28047035d05d608c8175008a2ea20bac15d02ea04640d7804304e606540c780a30476286c1e783e1032600040018c2918ce132466d85910a8a267487981df1376232a0aec15d1965012e0ca819110c6233402589848d5306540c780a48ccb06540c7835587d60292139cbd1098a2ef208ccccf023205d40238bd682eb1314617415d898a309208cc19503221bac0c7811902ea08ec122822702ba06540c880490a7214f403c877b00160f04043827316d231044ba8c6084e72de41d68c6312ea310a0f5ccb3075a078c51741af86da0d9c1b8835f14f613145c5417782ee131465983ad16e105de61283ad16bd05d60ca818f032201f40aec3cb014905663e98276824b063c0c980d3100504660ca818f014502e629c852b0a7a14cc565844117a102be1b6836706e20d7c53d84411731021e29c8195031e06442998193000e0494007800b010e228c44c88ad0232036406b88cf118211642ef85e50b96234c46a82cd09260c3c26d80b9015e051c468811d02b6308c5af8c190e1a21e488781ed0c5904660ca818f010e22b40c988990322228c092800b001e001c1b6836706e20d7c5ad8b5117e62f9c05c8159015e233c26a848d01f605dc0ae811902ea2f8c2808145035e235a08cc1951056063c4568193113206444518185023209cc44082c903d60c1c1a7c107038f1be4336415d8e2a1c5c87c86f902ba0d5408341af8c262b620bbc34f06a21aa40ae4159832a063c45681911146051c468811d17c502e60c7819301f9021e0038125001e002c05c815902ee2d6c00a836706da0dc41af8be717e6063c0c881af010e051c4ee8be3024209ca0d7c007024a003c00580b902b205dc5ad801517e60d9c1b6837106be2f9c0c78191010e051c139811917c505de5ad801506da063c0c8837103262554108886f0322063c4a08195014605dc4b14087824a002c05c8b5b02b200541b3836d001e0dc41af8be717e6001c0c781af135208441398195031e021c0e383fb94362ee20e3c195031e0644023808917c6276c0e38144810f06540c780a31366021c5dc41af97e60d9c1b6837106be2f9c0ca818f032209cc042811917722f8c05280a3028a0fec5178227035d0fee0ca819107aa087403e427386f220bc0ca81910d62284485883d504e6068a0acc12501722fcc0c9819111e2063c48281590232046c49183fb06f220bc0ca821d00fa0f5450843fb8326063c48281950146245c0bbc08b1771056605c815917c6001c0c78191098a051a0acc0070322063c09280b917c605140a38193120a23c429c81950a66114449584d502b205dc045808d122e24a40e3c21d035f0f2c03e41a1861e19ea0bbc18f0322001c05c8be3028e13240a28193120a14ac0ca835f177202940bb869b110902e6092800b0a7214ac0ca818f0a7a14cc0c981af120a068404280b910d2286c56540b98326063c0d78905032223c409281a10232003c00380b9183221f40a340b9835e0494005800f0172071c1c287750dea038c1408b64838f064c0c881c711e102e60c9818f035e24140c888f1024a068408c8085001e0db41b38875070a1dbc3ba86d70dea008c0718255060e067c48a8073124e13641fd815b0d9a02e20e3c36d06ce21d20bbc193031e24141af8709102205dc280892f0cca2c120d0c007001e002c0e38193032223c441d882f10e203740d0487186da0d9c0c98870910f156c4fa4881905e1ac48588195032228440d383d504e7089c03e41c7832620ec4178b691882071c172908f0e8e) (ReplayFast.packedGroup 6 0x1a7430887b28bcb1a74484869a85fb074408d8195031e22d429e837105fa09642e7c5b913d9160633d89f085fb074408d818f05fa270c2cc8195116a061417f83010cda1be41ab86d3069e1c2c2158797101a216408f882f06ce14cc2c086870b9617944f484d508910bf60c281d102360bfc180866d0df2166406b82fd0215112606c874b142211222c0c1d102360aac0c786490f3627c22bbc53d06e216042dd434f802e0ffc085832b82a202f217fc18f0d4e1a944f6857f13dd0bf60c781d10236065445a859906ce14f42998371002e277417e86a70d4627b42bb89f085fb07442cc80d7060206141a741d18b320db40ca818f030a06441b3853306e2251c453832b0b9e266c34385cb03a217742ed896b131e0bf416280db091a2d440e389590afe265c12c866d0df21d34085828d0026005c0ce8b151311071e00a8255038e042a0e8c53306ce06442e7899b0d0a1a1c2df818f128e0cac2cc853d06e2266434c85bb132e23dc3f982ff05fa0b9c4ae896b0bc615340e889590ad2320a0e8c36d06e206a410981d104491fce0c88195114e096424982cd0d4a172c295818506be10ac3f9890491ef06442e7899b0a660d9c433c8670d09235e2df86728d3314cc1b386850d0e16fc33986798a560d7c3e8869c8b9f063c0c889470656065445385990a7a0c0c34c89990cf2159446b8493059a1a8c0c8836d030a0d9c21587f30c5a172c2e7829512d519e633a82cd092623dc33786a303220654453852b030a14f41b8835f0b76265c12c842b0fe619e4481862a8cf3203433a82ab0cf2189467689098b8619c2482c833120717cc34e48f7855633ca477c53d06e216e246bc25104b2257453189968d3319d4155869911ab19bc67946998cea14e4295836d06be235434c863f0b7e19c246ac18f0326181c3028100855714ac1af86450d360aaa469c195031e22ac12c89d291a3063c0c889d5023a25fa0b9c18f032205ca467c18f0322064c477811d1205195e2478151020d192608d84db13e116660c781910326242408d88f68af71a9416684930af618aa2bfc53d06e215fc2dd42ab8a660d9c3228685031e064424382ab0c9214f41b885b915b6166432b8a24919b20440bc46578a660d9c32286850556192429e83710b722b6c2cb85990d1614cc1b386450d0a0aac3248acd032a232429e83710b722b6c12c818f13a206444bd8adf061e140419b8193124a1a8429581850cae0fc40418245119a31b48618c86919b0b044f081788caf063c1b8835f03260fac1248ced08fe0ae408042ab831e064432b864b055519260c781910c9205ce0b989d6918b21fc3c088ca9183130c29d842d09ca22fe4168274917b0e0445cc76f0ee241fc59588cb06e6107a45bc3490492157c34e48a984b608e2451c3a1074a0e9c22d8828913322fc454481990fa2062145c37b07560a2a448c24503b104de09b816589c60592442c2db0bbe190a067c265019d2206023800490ff0664002487d874610141d2487987a2100c1e94875a1c61bc485280e510e7048c13b486d800e44ea41dc441070a1dc459580849057091c12081629007179c16d85ee884b149429384248e8b0a04396c1a70e2b167413b453185ca088a139c33903822ab455e40af8806171c29885c7142a24c421940858882107a028c3790e59012e1ac82f51582260a001c37d2199000602584170a7214cc22880030956012c13983cb00020214028800104e60f84025818f032612ac057871480a30f841b6819503220d9c1b8835f21ce116c0ba8079171a2e645ca8291171211040284175831e064c00380fc810b000413983cb07c2012c2558085000605d438a8b9921ce105c2958195031e14cc0c9845b08ca2ebc46380a30202132c11d829d05722e445e1874507562e8a38ac27300020f840258195031e064c25580450e2a231c051823b14362f8c60d844121ce107c22d878b020241e454d4715918e308a0bac18f032602be003871521cd02160ca8191001e01e2001c53d0a5609cc000838907e10006025808502ea28b440184ab082e21b4057841f157e1324000804317ad0006000800310562eca05cc23b03a902be05c8043015d014620f8789213242c40ca819305020e1c41d8385123a230c0d28051074e22420bac085145a06540c8804b082e09cc1e58079001e01f411384ab02ea2ee405c8bbf10762f120bac085190e14f4295827307e2011c1e58191032a01e4007800700fa089c025818f095605d410e814517c6308c60c844110770a044d74175963e0a6c14e818f0326000438a90d0810b09cc1e5804b06da06540c8836706e20d7c25581750ef609240428bc100862e44375822518c2316c61d82e517d20a042208afc810b09cc1e5877b06e20d7c124804b010a20ea436cb8900862ee2042c37106be092420b853906da06540c8853300fa01e4113800f00160844228808517722f945ad81e313c643c45914085832a064c0428bbf18822d8411e844113fa246400a88bc810b0654042886d117222f40f1823d16b121b620b81950172110411e8b6903c622da042c417031e21b405c8441047a02145b481e3134921b60c78191032621d40f18957122626ac4fe887310f221b243ac18f16b221fc04289b690e7064c48989fd002e21fa0bac2730796012c0ba8c63082e14e41b681950322)))) (q (q (ReplayFast.packedGroup 6 0x12242498943128a252c2ef82cb1276121c162851e81770d9c29986850b7e02ec2f1854c8177042c00a8127024606440c7893b032623ac2ec894301b6301a039c10b002a049c0c8818f0246064c475852b06ce14cc1af84f309ea2514243869d0d36184c305860f127a153433886870bc2178c4a1893b01b609c45f64015832a063c29e8371017622ac00a84010b72274a00ac53d06e216e4085818f032202ec49f8015090e0484428882f13a6423c58140158216233c00a88d109260b34039818f032202ec49f84d1055614ac0c283670a660d7c05e86cf0fe2202c34e85f302aa18a205ec10b002a23440c78191017624fc26888cf09e612b44e78493031e064449f852b06ce14cc1af869d0d3617cc307860b0ce2153434385e30b9617844de8833139a035c223401580e6063c05d810b0322068400a815309e613d44e782cb090d01ce0c780bb03220d9c29e853306e21a9c35086a313a6121c4eb85bb0cf21a1a00ac18f0176064449f810b119e0aac29c836d091a122424889cd139e2724165848702de234c0d480150c82190c44286090bb626f44e281730612035c16283330f5500560b788d3031e0b2c0d0819511560d9c2998371032615942c189a7002a0b2405e86e70caa07cc0ce822313060f4411c8b8300e600e20d4c18f032a22ac0c8893f0a7a14cc024805507be272a0b7c53d06e205ba0d0c18f032a22ac29e837108020ffc4e989c902df15f42dd41538216063c0c880bb127e13440ca88ab119e061429e83710d9e1d94290880b21f21e5428b86ff02a6274c2dd857f0afa269c4e4825505920d3a0a9c10b031e064405d893f024213440ca88ab119e0aac1b3853304b2054c0aac5cb0d0e1e6c0b94153831e06544558191127e214441783670a6606844eb86870bb617744e689bd058a0c1c1a78448817702ec299836710ce02ec15588d481770644085811d0a7a0dc405d85b912f902ee085811d032202ec4b08195114213dc467852b06ce14cc1af869d0d3605542f985c311a2124c0b784cf13021a1c2e588330fce204441b40bb8176042c27b811d119e14ac0c883670a660dc41af869d0d3617cc2e1815511a2124c0b784cf13021a1c2e58153106622dc3f38083119905be08588cf09260b340ca8191023a228420086a709ee06141b385330d9e1fc431485cb02af1a1c3384155831e064c19482cb0201054e0c883670a66133c266898112f2176434340bb832a0644085811d1142233c0c78353066e05ac19a8331090e25844b788ef065225f446884010176005433689528217042c29e837103a2064c0858925038e2b7424982cd05fa06444bd81951192063c4e8836d030a0d9c299837104b2100416085f70d0a1a1c2df816f02aa0c1c185815302ae2a1c52591770bc6004c00a8a1703521bb4880821a82df064c49281951192063c4e88191066e05ac19a8331090e02ec5328a9f0cf2004c00a8835142d05560b7840104b218641ab815522de041a0b7c25902dd0b0612c8493059a0c3c160816f82de05b41ab86d322de195a160c30f09b6100412c8493059a1864290816b0a2e123c0a886e8838f0bf40858193124a06444bd81951192063c4e882ab0a720db40c283670a660bfc0e382c905820b1450b8a9f150e15fc1948adb090e1004280832b0d0e18fc39c85f70be62b1426d849110110cae0c98925032225ec0c789d1030a172c2ef85dd15a217dc26a848d0ffd0bf6085853d06e21a9c0e8c5b915b5071e085832b05fe071c0c98925032225ec0ca88c9031e2744155818506ce14cc1ab911522de455417e8a17002a1e8c56881d10d0e17dc1a8c4db0f350bf6085832b05fe071c15582fc8657063c4e88191066e0cc42438329153d0bfe0c8810b12f6063c4e883670a660c1c1878a870d2217da17ec193124a06444bd81951192063c4e88539030a0d5c88a916f22aa0bf4562873903a22b4424680d9020d0bf68b786d309220d3a0e8c5cb0bb617dc26d867a838f0654464825504b2285c2bf8ada82170aac0ca818f030a06442cc81d102360c0445a810b0a32147428d848d0912124424989e913d627744f781c70596121c17e82ff0856095412c89ad0aee27b217fc539031e0b2416289ad1386177c39c42fd8a720db40c78815101a1a4c2f9863f0b96176c2c042cb8a560d7c302869c838f063c0c88327065a271c19484868217063c0e8811b032a22d4180859906da06140c8836705fa26b400a825505920bfc24388ef13da1a9c20081c7064e271c19489ef0ad2042c8bb80bd01ae1b9c4e1910f0caa18b416585cb1241042e1648255002a063c0c8836706e2012402981510f52042c11c86fb033a1cd416541c78592095400a8357038e1b4c19542ff8b320b240ca818f023622d412a80150602061429e83710d420cb40e3835702a21b4c05e84010b9d0bf60c781d10236065445a8599055606140c883670a660bfc17e835105820b3416289c713de270c2bf89ed08020ca424386070be618244f584fb0d26204c36786490d2317743434607831e064408d8329090e065445a8401060214e40c288bb146e19244f8866f0b9633f433d880b0d221b3a194c52b06be181c34e42fd83a2046c0c7819105fa0ca4193832d1372271c243866d8cda1796295835f0bc919b60e7852b06da0d9c299837106be1a1434386790426) (ReplayFast.packedGroup 6 0xcde18a9120838f11a4416843080a313f43f883370aaa15e472e805117ae15242a3884506ae1e8c521854080a3176c00d83790f6e014439183d5038e069c0ef8368903b07b440e485987a621e448743378fe20cdc27e484790d609da3cfc2ad167e076a38bc163055e18fa37fc5230a4a116235fc52f0a6a116231fc1ff03b518ae3ba83848b471afc13b43378a920cdc0698431086a1404250852501fe03f415984c50305140621888470869108e39a8458866f11b42aa85650a8e11f472e85db0b46034c507863f066e076c0ee81df0406121c08a83d501f62e4c56743378bb6168c07c80f105661a7419b845908461bfa19bca931382247454b82cd0926140419b81790e2e443c315868b0f3e3a8a2d1c5230a4e14342858459152e2a3c2cb85a315222b5c52e4369844e151c0ec88370a9211ec195867b10fa0da403e885184be03321b4c369085a13a422c45db8bb638ec1408e74838f06940e385db1ce9211e26e8458906f11a41db8322906b0c4c03e45798a92151c23c8323065615e41db861d0c2e0ad4582853b07ba130c22c842c906706941ebc3d70e3d1a6e1a4869a905f053c03f48159a320b2c7444813875a346a407c40907e11fc627e87f11d26203c74f48118e461d243e6480f9cba15542ed85471022176c40748118eea1c8c3a481a503be076c14e90751ce5203e2a38387070a0f541d383d1079e12ac1f28b1d0e421f640d285d503be188c0ec8ad70b1d1fc63f88e92901b27fc1c247f18fe23a7a405c0e900111fc62aa8e8b09fa39742a385db1ce61fc40ed829d20ea1d1c404c773157e1ffe1c387f38a36107a3f8c1df040624e41d68d1c8fd723742eb47e78e421d1c3e6c1a50f93077c55590748f771e243c990b10f571d243a247a98cf60eec194820307ca07640ed8ad70616163a2fbc3790a8a1dcc2fb81a889fb13f471c84451d3d1e5e0cb87b70e461e5a303c6071cbd1e5e0f189e30366267227ec4fd1cba1e5c3d485910a92151c5eb8ea30a82130c29d83d310f20f741f4880f08d223023d4c79700a20f541e783e507a212ec25985470aaa2f5c3ad82748f2f1e5c3cf87a38b223a8a3cfc5490a82130c1e988790f3714441f8479780a20f541e883cf09760fc4204805107aa0f442598379032e15143b9838517263a2c1d68d1d00161e563f5807a8a3b119427944fd9cca397427e8e931cba399428e85910a8e15545eb8ea3108a0fa41f2875b04ea0f743b5c4b707a11d6e1db8471074514760cc851c8ea71c840d245db850639ca27ece8b1d26066428e85911d3e13f47518e730506176c1e988790a421a541f845db895612dc57e82e50bb6089411186970e9b096c124474b86f215143b980030bef12ac2fb47398c46175239ac4dd0dff13941e8456997b611145dc45078ad2141c74a4569887e15a237ece8d088a38ca20dc7b508351bee08280228ddb43cc55f86e9872a0f8459e46e787560e148b08a5a8dcb0eac369caeb07091b3e1d686bd870a45841c944fd89fa3a82350c1e313c607240d9c227036513f623284fc8d33065c28e469187c20ca2057c4c30a7602bc1e9467f89ba09d233dc3bb0745115e23f83a288ab115c29684548cf30bdc339466d88921eda32bce710e8a38da324c1e5075624e2321d0ed145618b643790768c1742c4852872c8c13188c30e4607888a38b2302c27715fa1d1c2fec4ab0ee617de50483d08a43152429083d08beb0a742f2c6890c41178e1d681e3127117861d685df91720e122eec6510bad176e2a4899f0445176611b8aba8b9f0bac25785d28b330f7413a4581899600522bfc2830af515f64d885d48af70bac2578afc8aef210c1e94569888a38d22a0c4c30a7614861ee8a388a3f0f3c1e983d5095628a228ec00300a2146e25583d507a11466222828706f242d43db80510de21c8c1ea851781ca1ccc0a787528a0f10fc2208e3a89fb10743c5878920fe42641c38361072913de1e983cf09560f545d84289801a0a221fcc19b07f113d611a87c889e70df43dd445f8b22117a273c3791421054e0c58152899b066c35e44b5832e42ba258c6a509f90b0627282c0895b062c2bd448f83362202246c1f90dc909ce2a982728913065c847448786f219fa224c37b10fd111e02185408857090c52940cf819e1f321abca95163d0d4e11f8950842f002c3cf41558926055205dc5570175085610b836b04290d3e2498832866b034c2fa43318aae12d2195c56107490ca62ac8846864715841d1408f946a023a170c2e10bf90c2e24c876a860f13ac37e406f89d201ba17fc4ef06450bf61ea83ce85970ed41c241f583b607740fb81f516190b1620480ca85831144155c53507bd096619084e70d0907462b0854c838f069414182811c7506a622180028343157c15c81dc82e70dac1b2829082df141c34d4155859a18aa0a9c493059a25b2093d0b90395048e85e86ef0d61042e2af854c81b719c433785c31685035e3ad880c817b133c32884b08177153c3178586802b063c0c88149002a30ba039c4650d8500560c781930a560d7c00a80730d3a183c308810080e70aac1b38533130633ca00ac2ab06ce14cc00a868711aa14cc1b386870bc900560398191021600540938195031e048c44f88ef1292100412c86a7032623ac15581850b9602ec4a684cf060619ec40586cf091a)) (q (ReplayFast.packedGroup 6 0x3be42a78ef48bef02fc01c44d186f6220203dc4d1088223441f086e512ce1344468844100f61544003894701a2006c2fb8e9b0b2241a411a82210bb224124a3c4d100f61544068801b2026251c7b8496789a223441f084410dca01ec4b0c5530aa241924a3c44106f624fe023848f117b2ac43c983d5140a02123f9c3ab087e177a268c7f3079e0f5426883ab00f624fc21f88bc927f154c78e47f380f6154c26883ab07c2232c3be8b2b0eee426478e843f0fe60e02268c07b0aa23c52256c43f1e2d0f1e042848f0f250ea63c9808482ef0344755407b871205dc041807b078e15542b283d5071205dc1bd801b127e258422086df11a20e1c558846508c20f843ba8771008e1bd4595878f128e021436983a901a23cd414280e501c6175426884ac92c703447534961871205dc1e3893f1d91257625585d2927f006c1ea837b127e11041c387750e461d24002804701a21d147a6493f80360f541bd8487008e00143ba893f070d25660688eb692af0dec55383730999254e1d589518882177a4a7c48f129b1e043c986e8928f0344795483b81a23cc2243c0d11d690f1e2a7838902ee0f1c28b854f071205dc1e383d507061dbc83f883b11950f1e1ea83c70756404c1ea83c707560e9c4a68f15000e0a042208487070e077c3ba803f0dea251608280e28f330344759421787c6232a0bbc079125a05dc3cc854f128a23444a383a7042e25324a3c54f07aa0e0c3ba87230e923c544a383830ede41e40f28b4b036628ba10bc0bf042e039c05249458a9e0f541f08945142625361d683ab1b1d25161f083d5128a284a4a3c94712971d1476c8931945a24c24a3cc8712623f524a2c3ed074e1ec404085789263151c12281d311222adc39849298a9e3c523ccc17700f2246c3cc84f711a23c723ccc3d507c21e646b78d97087e0a0c1c387750f571c8c3a4872c82ef01e43d5817690770f8441d48cd95d62d4a3d5c7ab1077234476447ab8a9e1eaa406c24503411eae28b83e107aa284a28bc3ab1f8105de03c83d5123635541d683830ede41fc465889907c2147a03cc92d0a2e01e40bb81cd81a640aa0bbc54f02ee24c406983cf07c2001c6c383ad11961ddc36a90b120aa07b43d541778a9e0f3c1f0837b003624c47dc853b0a3205dc1bd801b039a354a03cc517125a0dec48d8079101a40e481580d50a763fec7ad903d0b2224a2406c0791f4514662c88fca80f30f3c1f0880d0a320eb446587770daa42c447783cf07c20eb446587770daa1b4c2a380790156027c01081df03b220ec0698fea9077111476c4519803620ec6cb80070a32034c696483b8b22361c29d8d9a901b35541d683cf07c2232c3bb90991d92245c0698fba8a2f24b41e783e10a2e153c40689311f4620ec8198ffb1af607b44668ef6907740cc1d88d7a901b145c496854f07a224c44a283d10956251c1d6883b101925261228220928f363c1d5883b1a612516255892f10763b22498c0bf00f1145e48d8516919b232c14088cc901b0f3c1f080791e2a02ac1d881ed15e5145e4068fa32072145c77b48ef800e078c4f188ef004120361e884ab126220344a0c441127f10fc78e493187a212ac498893f075a0f442558d310f76021249fc93f127a203249fc3ad1add24f6220843f1dd524ee21f880c9263226420f878921320e14497c3ad1aa924b609d8e8a924700ec01c83a703be28ba3d5c02111de201232bc4410f76021425583d107aa0e1c3ba85298e461eaa09dc657124501ae00383d1079e01e420480cd0a520d9409d806a92570ae40ed48cd8b3e1dda32bc07b0cae203a45dc3d307c22bb23d6d0b50c161eb2407c0d31d25195e1ea880f07a60f84740854f1cba22ec3ba87230e922bb42a786569177288c4668386901f0f2c74088d11c7101ee1e783d10a0a203c03cc007124a01ec03c831f117524a617584b49237034448d448788820a042434927850a038a492c00707a204ec03c491b9236248e0288e8092431d244004875800a21d43c9841e923702fc47b85551236064c073810f014a0fb42bc491b800e2dd247bc0bf000e0f4447b88e0923307b43a9c4890ea5245e1d68a68922b11041c24913a11e0394090841e921f0eb44654909888a416a482c09f00ed240e1d686d291ef138c03c46c18d8219c2477c227015601ea28bc44307a212ac20f87890dde42c400382870a2d239e21f84411e09237609080e491ab08ec54d48d387c21b4a468c4410a3d0bf61f082fd09cd233e3188578919b110471b48c9875638da45dd12100ea22ea035d12100d622ee27183d091731254228407780ee01ec2769120916f08c411148ab88f60e8a453c57904ea0f941e748a187a60f3c28184df099522161f4857890ff01dc473807e90d706440ca807690270eac40948678ef220de00d87ac8fe31b6439047958a5e0fc2129c31904a51bf632983928c0f069485885910f59166632988ca89fb41d43ea8743044e41e4510822086d3433c20e4051813a13f41b480508ad31e041c944758672058a1b4c5070aaa15a42a38369106e1ea423a857907a20f3c25983e504e915e61ed859888eb0fa423a842486d3181c2bc86fd0a0e10dc2a48433098610c422d819706f200240058369075a0e4c83f87a315d115e6069850688d30f6c1e784090f290da668884451a3d071e2a48547038d) (q (ReplayFast.packedGroup 6 0x271e06989c693a325842a880d320a925860698fb88277258409d49cf9fda153c7f74397888a0e5a4e4c0e5023e09da09dc13b1f8d035e06b82ec936726cc82a492992523c724dec37b15cd26c6759854f1d6d21c6876874910e101ae069806b136102f600d8ab080d701ac05e902a80d701ac4de8045139126f60cd89bd06f6001448949bd817a26f44e6c55120a926f64de80bd1f71272e0238dd0937f416c2a98fb8937b034c05e900f137e26f44e480451355272605e89c781a23daa4d5c281032e0dec4d549c581a637d24e1c0d31b7526fe069806a818f031c4bc49bd817a3c324ddc725216201e2035c0bd00d6386a4dcd02d0a9e40a24dbcf710a9e3dd24d9c54f20b526c605e900e935f03940278386935b405c2a790129357423c39648d38476028a05ec0bd11a526a60218e40934f152438782f70d6e132445483210ce1234e4698ffa92370a1c80b48d3817a0dec46985510a9e246c4d38ee8824701140cb82870245269e220801b134a011435886ef217a405c1438f98934b03447a6491b80d637e2469c0bd11a6246c22086c12025246e773801b1235255e022800492370dec48980d1000a011475548d3817a01ac6db84411bee1b061d588d289fb1bbc3a040bd817a153c2a884fd06f61b044ab8ec101a2246a4abc6c1017a153c27e855111320dec06889a711751ce60af86d1862a2bea360c0bd09fa15444d246098aa61524264870f05ee0f4411986c0895b00e43af803e817b12b481986d11352154c05e80d11dee18240228f5a8c13066c1bd85490a8e112484290e312ae1f6c83c90a508b61194438829d2072110c14288750baa18247af40bd8aa615242a380d11dee02f439c8443050a26ac85e857b0de61bbc3a387d90f1241d413b89730bae175420e841f053a0b9433a862308b612ac23449ab9e7a24c472340bd817a40e24d4c06b1c0d1b4625686d0934f0114799491b83363e9444c8f2d050a246a3cec72b0e8e21c2368c4fd1f4502f6142844303360dec0218875000a438c4ab87930fb642942328461083e175c2ea827720ea02f416183270da21e724d2c06b1bc1265e02388749237011443a42fd85fa2312256c9970aa612b41d589410bbd12b64cb855312360dec25688bb008a267e0688f7093370a1485e44ad888212b24ccc4411e29265e27e891b132e0eac4a88ec8932f0dec763844101a23cc402288ba923713f4035891b0756262c49685de9317154c6f049838eee12ac84c8b2d07a1099e13385ba925b110421f8dc091a7234c468491b80d6388a45dc19b108f2ac4002869587aa1e4c52283d08b43010c00244fd908e066c035837b0a92151c45d854f0b4243cc3798abf130224b414085290cae1f6c48d84fd211e1ba414e82a9008a116c70486951c15246e48d8281130637a422190bc8b43153c2d048bb9176211a4c1ce9f12623fba496c19b00d60dec84780451b7d16864b585a0917724b445d494b808a423a496c19b00d60dec8478045125a031c703492d9b7a195c702491b92623a0245dc96b117625e478a48bb833625ac3a387211e2a3bdc4a589831c710e5e1cb897c908f121c06886571eb516864be8f1c812b1b8404a44f58e8e09da278c4c307a504e62228846818f0eac8798773117501fe57a807880f708640dc406b81a601ec81580c7046a04e403f8827066e1bac110806b00f6416c29b855109e224c405f90551e1a3fa46c383ab122e07a42d044f18dd6097c11a8007049221fc27a84f104a60a5209cc007018e08d4413886b044214dc0a182ef02720f4c43c86eb013e097c066824909e2058a063c91b018d211e14288468c87190c3db491b81a201ac0ce807b0712265c4c5892d123624c48078f0d1b0e3fa414184450bc5262e4cb819700f6262c7b5499780f6416a4c5c981201e25f6141872c924b0a0c27e47ad85061eb215fc4c907a501ae069806a8277153c7e0406b8aa601ac063c07b1f7101ae069807b00d640aa03cc281034901ae2a9838900d6020c03c83d51262262c511877300f625e47f4406b9316154c03d8389027640ac00d83ab12fa244c03d806b1e9214a4758406b871201ac1ea82be80d70f441e7806b124a130406383f08c6315242a386310c2d262e069898a931f078c57a81a49317153c03d90549313011c8484983875625f602384d109ce1e044a3c3d50062232a396c7210e8e1cb2489c3ab0f021dd445dc8cb06c2288a3cdc28109f9181e29d84c307aa22ea234c6710c3a410a03dc6070aa6034403d8389000e08d4413822105ca01fc23483370dd640e477b8f5b1ff6110c142898315fa12ac1e98521013e1e6a39cce8312623f8203fc00707ba0f44271807e8c0f01ec7d1807b1ff601ec06889470c0e3d6c00d837b05021eec4b586f32072110c48946958c3a110c39c4607928e01ec7d18ffb050203447ad897d00360e241bd87bb12d643cc4c0892d00f224c47ef869503ca181c81e469589fa0a7403d86e908b6119434a81e5034a261638e871f20f242945a588cf90de09da34ac54f0a92151c81b8c9d0c42187434a88ce930740e481e84430af526061bd8b2092ff423c4bc497d8a9e40ca4bdc01b0a8925e60f287210e5625d60d181b3169525be2a387e692db32742a78caa92d71d1c390874491b71d240ef88db04ed259e819854f2071251e03d8ef6920b) (ReplayFast.packedGroup 6 0x20444be457b850211042bd482381a23cfa09cc55d0162115c1d388230a9a170c2de89c720be0bac786813920b5208e2ae8457074e02c42a685c30b7a28a44ed8941137e208c41849bf86f23c844df8ea293b703441bc8f79090e16444ed4b03887e000a57dc591111516061af853306ce0be42c040378aba034401b4af5850a15ea577c04716492b763b982ca95a315748814ab3a1da1c8c4ba4ab188821d2a556c4410ffd2aae1548a1294cb16740d345f7800e17da1ebc2811122074c0ef829d07ae01e252eca29142638ea52bc0d11c55295605c80d117c502e6499835707c202e2520c0d11d75284639187cc8c2f284430b4a3f84f61f52509c19b1425288600d874a9427011c4f84a0b883a2afc3ce4a0581a23d424ecc3d513b1278e0688eb893ab10ec21c861882db12bc0b649d381a23cda4e8d0b50fc2180a128c47f04a1205e51a88169393034479c49bf891e25f2451c441114525fe0688f5292fb110451246438332190a45dc62f0c2d222e2208379147e151243ac48f144903de07b81da84b317b412c85e8905f17b42f4868108a1205e27f8aef03f22d1c0ed81bf04b60d0440b81628f77222c0e5405794ae07ec0df805703791d9633886690ebb0cfc34e475989d60f7a3aac3f5046a21aa39ec2a90f3903d61f586650ef60f4c1fa84df07be102c207839f01ea0d52396c5ef0bce0b6c3ae459f8332262201bc0370342167c35587178a262b3a385c735085919ae33a827b0bdd05b617586ba816301ac058816d1e0514c621f8a6482db02c40b6806b085303447b2416d80d605b4058900682db034c0b6865701622ab20b6c06b0162034c8228441022e19ac2a9904d08aa0a140b68e130e7205440228969085206dc29846c5850a3ec2335c0b115b9192e3a0877912e5168e4b587bb0de6278c042459f8d5600dc05081a0872f110416587c30ee9065e0cb81e5156502c60588ee9016226940588a050162110400d8a5914ba39ca06fd099106d02c6058848701be2aac1cb40df8162151c1cb84170882290451088a30dea1d243ec859f0b960a144868a7508aa039407180df04ee175416683270926168a31fc5490a8e11fc30e45a385ca136c18186a3044a088c2d180b705da19143258a970b1b0d2458240b78eb21d548b7870b0b1a04240ad80b70092215446145a3836e02722cfc0b101a2274c79943978162271a128c4e10c4105b60038235104e0b9413b87470de61dcc072882f070d02c62d180b1087e29641cb8379142638e2058c39713aa067449485650aaa29642d181170336151c1bc8c091c72301c602804712fe211476c83e113920d5c01b823b1e3e00d4790816d1a6207b435880b10b3d05b611f82430a8e19ac0b1816b855a18fa058c27d04fe011c0cd83790d62426c45d90b10dc610ec21c81a30132025c0b5816d04a21b1430c873d016208aa2d1c39713ad10a60cd828506f2168a1cbc397085211040cd8379050a21d2214ca59148214a41bc848f1cba154c74f43978a8e1cb42e58445050a1c5c4e8819d13ba25f41cb809d0eea1f6c37983a708520e1c2ea80df217a038c07283a314160fdc26c83d90d4a124c56880f50f0627040b687648e2f0a142228a5903360de44078047091e1dd43ed87b70d620b2c4b986ef0b221c5a396c19b06f226fc140872d1642034c5584717a17a10a452a466b8a8e21141f283e90a921c5c1788683148619aa01bc2b908fe00dc22b4af385ca2c224e4ca590a8e063c422835707d22b3a01bc1db006e0402214c54708520e1a43ac875144229043a386f5139129062208a4095db164482f4aeb8a8e1ea42aa4ae7862a057a56fc3b509cd10a61c283d5074e0f4421483a295bb01ac7d74adb850a0fe256cc4451dfd2b462e58a5900a236a2566c44521792b2e1408928889b3a6c2a78e9e873709d41cd844d08592b160f680789583094c40b8290905f0f544174ab7a096153c8264ab3a10e2c8a38bc23f0a92151c38b8a3705e21a0c13a84b70ce123062a383a510fa15241f488c0956329647494a558a8e333c82e905f1c3629546c34aad80d64112555ca2112d52a7e00d90909537006c0024a9589920f42549c23f0e2d28fe2798773147d25d60f28974951f06cc0d14a87895e000a3ebc2f10fad19e65218678950311047644679899219e201ac5910069299e2208f0294cb20244be471784861c5a34ac4410d2929761bc8881148129662a38a288d2b011c1bc88810d2a2ac252aca3714a728f425f84b7114d27664ec83d092ff011c4bf4a51808e139a525c3791561291611082e5160d29062a38a24947b0f4c44283d0946f11bc517c3b9074515de332857694530fac3328844944b1e4c3ba8a16944311042a38a198ee62afc50bca410709284e02388ba92670f4c49983ce942318741a28b0492670f2c4998843065528361db846f0745282e2a38735105a11422bbc77b07d624cc2bb832a8c6311bc3184a0981a63fda502c0d3201d27fe220892893fb110c20f49fb81a23d124fac0d11e9527c6847879c93df034c7cf49ed9f46154481949eb81a23cd24cbc19b132d27a60698ef293c70394090887493c340ac06a8f5a8f5b066c3d649dd85061eaa4edc19b08822c621fec43f09e5037e0c4818b01bd05561fe815493af034c78649d59e3a154c76449bf81a626fa4e9c5531ee9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc26232870c82f3006c14684af00362c0c097816d06f205e2032c4af05d6019400d8003216a151451584370cd6260414e854b0b7a074c71e4179895e0bac032801b1e46157c2a28a2b13020a740e98e3a825f1644097857f05d612bc00d8179051b1104543417981620de40328a451db904be2c884af00361a242bd816d0afe172c00d82eb095e0de48488003216a28ac4c4804508761c148528b2b0ffa0a7c152827710a6197439b8461061204bc14681790e321d3a2bdc5910af605b425782eb0f4e15fc08b801b01620de48488003216a151457487b71312011421b90a50ffa1b643b990790e4619ac13b865d0b7a09ec33a8e3d0bd625d478c86371826370c47b88ef1a6918d61bc89568aff16442bf84af00362c0c257801b0c6a1a2622080028c6b02c41bc8ecb181e151443a83f51b8115fe2c8857f0af60bac0b684af022e006c1bc8edb16221e9c8488a2b216a151457487b71312431c7918045181e38ec14e8b2b0db21dcc83c87230cbe3704429868908b625d430d8f170c6a23dc4778d3291ef02fc47b857907da060405248ef875a2d4c1ea88ee80af156c02b4a458b7a29dc001416d948a02e477180b90b222914257801b01620de4175816d1606000c85a8f071e0a10dc2de866a94ef10dc85a866ba14a1ff413b866b0cb9042e2de810a94bb09145878a5c8ff71cc41228b0f04420be411387fb0855297639881d306720be2522c0b914ba12bc042878d0e0602c40038755200e29147094a5da00e15ec7d74a4585d62dfa315c4490c55284e2c89050908f11041e3480f88ca214a3e4c3f51b7d1a560cc8694858b164482940b9882e02e416285610ab21f24407899b108d26962c88f9a908f11044238fd48cf319e435b48479f32404c739880903ca1cac591480f8882266c40748178b223de2407c0b10036321c73983f51bf2010c1e347f7a0f242c44ba465b8d16196a3e4c0f51dd10f5e02283c786f2211a162c0f5134a3ba45148e73008e001600d800482730fac15f40f5858a03d41e3879b017204e482e40f5816202e409c83c706f23ee407a83d68f370aa43cd4447948a088a1ebd05d0552271c509880e878f02e41e385611fd10f1e16283c70172066c1bc89c71fd21f241eb8b21101d0f1e05c8fb901723fa405c80070162158440b82c503360de44e38d87088e1edc1e3848f053a074c40744478172333c4e38561016215dc3fb8357101e111c056823b108a1b841f08045012d0f1e5158adb078d295e2558b7e9297077c56148a3888a25ca43ac37912951fde6678fb907ea386a1e3c2eb20b6446482f42c593ae02e63fb86570fee0b1409c8875078e0de405c82a90fee284c162899b1cb90f1e16283c690eb274c4cd893f1cc118b631690a28fef02e443a88a30ab21fdc4ac81e51e2925664ac90a305ca088c11282270476068c8788a7692b31d0c3a0907921622a3c53b48a390ea02e454882a903360de44ac88a302da0de450980b11452297488c8e3e92b30aa40cd80b106f2228c4ac9119148228a452b8591172d2a4609c8875033602c41bc89e311463c8c88c8f2714522bbc71e49d18e8e29ca05cc9d10cae02e252ac7930eea2ab205cc0b9058a3e2a4e8c0b91db1228e21f82830f562892445c5af0b621a3c346861890eb0b1476440b9858a02e444588a313a221d24f8c591159127462b0819b15f521d62b089bf0aee398c22088749147222c2b089bf058a066c57d89c8911715841628139016215342df8455013a15844df84410336312c7e38357050a08fc4518a011486222c4b1ca910b262a5a05cc2c502720de44b187f70172066c0b68f208173158405c8399016215342df8f1c8fef04e478f40b982720b144b18ecd13a23b3c17584af0b221a2c386865f08b61fdc40087c10e9202e45848193031e04624e8c139058a15dc4b1856101624464765843f10ea38b24b1c561033602c41bc89e312c60e644ac91191482164483e8ad514a925c62c889d08e9716b42d345a181a23ca21e3c0d11e650e6621f8b0714490b1605885a10ac215642a5813906f20f1c07a82c5133e419c5558e9a858b02c42d085610272152c1e3874b01ea0344220819b06f2001c55888d107320f941f48b43055227c449f8bd70f460fd46d6873902a201144b88397096e347413a810f007e00ec10282c493e3066c6178e4f07ea27c46e94b439eee24fc75049f1808627c23a5c1390b42152c2b083c701620de407a8b50878f02c40cd8ed901ea31b473280d108820fd479f874b11a22c941f283e9078e0f441ef84eb0ec90f1e1bc83c692e30f441ef82c109d625c43348a4f0d3924fe220819b06f224fa1e3c4ab078d2ce662b8b7e933711041f5877b07a60f542558b388b4328a45a180d116aa25f437a8441033602c41bc85a110ea2f5c3d183f50f6636b44cd8e9e8b432cf472783f50b42374a5aacb431452121c71c85911e421ecc4a0887496a33c7c2438aab1c712d0e0cd888b1452066c1bc8487131238e25a0c2a921952cfe84390ca90eb0de443a4b3d81a230ba59cc7b501092cb60688f76964b16447f94b1d963a13d23e4c2810e421d1c3e48078963f0a0483a874912f900161bc800512f92c760cd908e963333cc7e583f51c512c562c88f7c961b16446a44b078506204250bc5911e41276e21f8a168aff10fc2bf49bf8502) (ReplayFast.packedGroup 6 0x16405b8953000e02c4032844106d204bc4cf888f165902de09780b908510196058805900ca14fc0cd8441025e191420b82e90592274c23286e7083a20ec3c487930ab61bbc3bc874922322b042dc89eb08aa0a143ef8a750baa234436f80e501c609dc14e82a1054e1a8c26b86270602077405b82ec8593195c0cd406580ca066c09786570b410196174819b00b2254c220812f01620b2441d888f00ca274a164c19b088201640978645050205e446885e30dea1c8c3a483e101ca038c03c907504ee1b0c18082c9054a117417681090df21d5a174c60103350a268798946833704bc243416d877a02020a9c10f0bed04be00380b102a61d540978ee91bf2011422080b10172016480380070e6e3f5429f82890699054e0a982e902da11040588059033614fc097834da0321b9c80942e982da066c097855b0036283c52a84d1190e39cc1228891090a2a120cdc19b025e404c7ea80c71f31066e02c80b1111e05b4220812f11a20f84039901882db04bc77441538172401c097c007016201640b685a3025e0a240a9844106f21d540cd84650dce21c436f841d1c463a6c1ea878d0e620f4438182e514ad066e00380b10b4601643aa812f0a7e05b4220819b07ae389a144c05703f6156c5078367037e1ecc14a412f82da054c22088d107c20a24372812e851305b402c88d107c202c40a98441111e01cc144412f800e02c42d1875502a605b40cd8fed025e01147114289800e02c42d1875502a605b40cd8ff1025e0114713415382a6168c0b680b901620a2405880b920960d4c02c853f209e110400388090fb20ba4826828511450ba649a8cbd17960bc41fa4289800e32f402b4261895602120a9c16d088201644048747017202c438c856502a617cc7f282a9121a19748264153822e05b402c80070162168c3aa873911a21c642b28261088220243ec8747082e066c05c904f127e440c709804502a20e5c144834d05ca0ba41738455209a088c1128cbb197e32f47458d8313220a142ea8233105616bc2d884b112d2054c10482d911d90d3614482e5044608941198cbd1d16360c415828f05f50a265848277053a09ec0e081bf045e32f47458d8305120bd434b817f048e0d3238cc16d0882202405c87190e7a3f9238cc059017202c4825888f209d168e38c816d088223441f0807300b2168c3a780b11f1614fc7e447bb820a04022d1c16d0882066c1bc82810b451d3e0b6844100b21c6403280b111a2195c1f086d307563f244478fc08e3305b4300c0b90cae3eba1c7c3e10d850da6232836885fb41fc83c88cb1296072214cc43f12b505b60b682fd0e1a3b6414c8ec908ca016405880070c02446449a855b1e2a0f1469888d90eee1df484c8b2b13b2288a17ec05901621eec14c816d00b2066c0588ec91e3e223c78a83ab071e011417e46018532066c0588ec91e3a10fc1eb838f980e1f2217ec37905f904a60948420853305b402c80b901620de43a785f30ff644643ff88710ac638e402c8a2d048a1cc411082f51e2a01642df846501620eac41484370532198c1e883d307aa0f845119161071d0a662f7860105321c62438c465129d1ffe05880590ff644640b6874f0e1a156c76c47fb8a623c723d3ca2d048a1cc4448822105ea0804541474f8e9e3c7c05887a700b11d3e0b687fb0e9e031c78c474f81621d3c02c47fb82da02c402c888f018e3c523ddcf1f0f4f14fc76c474f911e3c7a38cc29d03ad1c3623282a910e22532360c7930eea10fc3ff43c589fe28d40fc8b47045e0f12279c01b09e519762df85630a9918d600d86348c0317bc2f3827b0c4641d48b4860087eb0bd40b1405980b20fd432e80b90e1a290422080b1000e1e9c4e487bb0e32015c360874e8cbb034461b436986d210743c5879320f21d2432e8a728f7702e402c83f50e1a290422088d107c21b9405c805907ea1c3405887a713922904220897f000e0f8436983a7075a03447b98d49041a00fc0df8b81020a043413d829501c61f4437989d11efd1e9e02c83f51482195c4bf474f81a23dca39bc01b025d1c660688f428e1b03447b44695875607940754689874e188c2c5466b81a23d1a2dcc1890b71197613d82710f7516e60c580e086d311941b490a287eb0fd42bfc5910af7006c558426b881a09aa1fac059090d0f162158162851b162c135c26b0b7105b605c8f02825f11041bc84491179019623282a9141501660b6812f051a019400d80591e4211040bc87230e9213443a28e7880b3045c3fd80590e421104404405980ca045c1228a5d0e621fec587855b0abe0be419e871d1e363c9c1e2907f07560f8402c416d82da0a3603280b11632019400d8045108e3c820b6c12f00ca045c00d816d191e3f5c77784410d2a23441eb8e7907c237fc36983a7075a35d404088f682db01940b686571dbd05b6032816d0eea1e4c5568f2082f31dd43c987fe82db43b43a4872310e21eac4ba874505520a0c78d8f270fa23c92097c06501724142032c591025e01940b684af01620de40bc8085083e214c49e846502163bb20bcc01b219104be2c8806502da12bc00d8689025e006c058837917da3afc2a2887507ea36da097c4af00361a2425783791da22c0c85a8ae90f6e3bac59590790e46214c23289751dda1f4477340658b22006c1468179025e05b4058837900c9)) (q (ReplayFast.packedGroup 6 0x191e0c7819320fe41e41ca907708b604620f5c8cb15361e020c4c36d06ce001c86b417182e20d9c1b8864682e3321c06880d3032a063c50d8137044e308c5e48bf31932011c140837d09dd04de11383d5032a063c29e853313be062402c813701a603445b88c47185231fc07a81711966286c1d6864f17a105c602c8c6718fe03d40f5413780b2001c09b80d3188d02f61bc84450179006e00d8170861b006c18646bd80361de228ec01b0a390ff600d83fc878f006c1e346bb8036211a35ac01b12e11ac600d88748cdb006c33646af80362b7a33dc01b1605193e00d8a508b2f006c4404545803626f2277c01b11c913b600d898089a3006c26844e9803619ea145c01b051506a600d81a88007006c0014035803600d222fc01b08bd139e00d86ba89c7006c842448b80361ac220ac01b21350dfe00d90e28687006c3db42ff803642d214bc01b20f909ce00d8ae884e3006c553412b803604aa10fc01b211e2394395827120ed067e1d681848313187c29e853313be0d9c1b8823880bf006c02f4187802200220c2c01b09cd059602c8cce82c3006c847415f8036292a09ec85b16e60eb465b4137832a064c491413580361dd43b887730e921e3c2a282770c9e175a097c551025d03e6274833681db0eac35e40e983b609740ee40698aa2122a031c34301fd00b6016818b0312063403180e9112604f403480bf026901a609e80690312062c0c6802d01d2224c03180f911ea1fa4004800d005223c40af8137081203b20afc1890316063444982ef11d2057c42a822082bf06240c588f111ea03b6479839f01d904f60798062826f032c3b0825f043d01a60c4818b031a00b4074889300c601a407980630312062c0c6802d01d2224c1a1813509c2060c0b388fb0a2623e42cb88f2826b06240c5818d1126026c4bb872881db0e2c65d40e980c60d0c0768135026e03a409e815f01360c5411240e9826a03b4031802d030a04dc57380e8826f018c09a80ed00d302fc0628068826b03b4031802d030a04d409b88a701d30d0c112825f01361d7c01f82d101d104de03180ed030a0d0c09a82250136097c00580cb0a5e1abc1b180e881db018c076813702c2002c39c4161913e018a09ec1830a46058209bc135044503b60318343005a0614076800b026d03b60318343005a0614076813780720b4443940ed8316063418f81371136003435788a902be13bc35b8135113a03b444b40698686060c079852714760022031c18b005a06240c388eb027a0c5403184ef05fe0bdc8904063831600b40c4818711d604f418a806300d20ecc4834069805a04f40c3818b031223ac18a818d112a061403488ff04ca1fec14b8475001a0b543c3827319cd01a61ea802d027a061c0c58063031a2254113822110aa0f3a031c18b0312061c4758315031a22540c28063018a01a414b847511fe0b4448081b911fa067c624413d805a061c0c5818911d604f417f8a4f031a22540c2822301d20c7c3fd82d5059e0b440068787157a339a09ec02d149e06340c3818b112a06244758185044603a418f80690ff60b3c168800d05f62af409e85490316061c0c488eb0ce21ad40b2413d89de1a1a076c65119e103a6112822304be0c7c0b1402d81da00b4074813d0011059e20a87de827b1cfc03784e916f61aba016c0f1031a061c4058007001600b4012873f116222cc456873906fe228c2178167027a2bfa1bfc18d030e22c439f800709da138c3e1837e89db1b44357437f831a061c27684e3115e22d41bf8419192d229e03482229147228c64b8bfb088a334a451c8a317e2110c65448a3887e11046064205845e08140de489f81e60022439c31f02c6098c13280388f0f062c0c3890b12011cfe0c58189031a061c4758025113d1cce1ec87870e7e08aa23ac2cf08e90c361be908e849f110c5858733217a03942eb824f061a08ac885835090e3110c57a465f83aa1a2c32f47fd90e6107a3e2c8bf07e11e3639a878c880f101c56b465f8cbe1ff43e2485990763f6c7f084431da520ee41d8a6b1da920ee22284411fd5202626584df079d1ffe124825b04451fee132806904711f7e13680ca8f931b540f1891f00451f0e2e084328f5311c408a80fa8f4f152c1e88433086a13943c6c49510b11de61d889e68eb70b6407f41998332010c59f474f8e56432a3a5c169013119e633c82be8e6f15745dd4719887e202237cc87909da0f7a373c55d1f8503ae1d681e301d51b962af8a928737171c1cd439783320e5a35ac609134d19ee1bd908e899b0df4266466b86f623122a0c5c70a8112361b5848c8cbb06643e146278aba28da300c559141916e62ac875a8b47156433d44578aba115a2d0c00b132512c625884c11479135e1db8376896328f425c88a6871b2cc41c64487897a2b4c1654429888238e21fac6571c710f5e2ae854c877b003c3aa438f8776162a1b4c41114c50d361f083cc86030b9410f42fd86c20e0a174c54f05d1015e2a8805685d3156c3d442c98ab61ad2150c55b0f4d066e2a8854c825f083400681be8173237c3c4407387d60e92032c74b05f90166032812f00b2281405c866b08ca05dc220807280b3019409780b90cd605dc02c80b1111e254c4fa40b788ca01ce1c788d080cb066c02c80b1025e02dc03288d107c21104039853f1659019609788230336) (q (ReplayFast.packedGroup 6 0x34c1b6818f06be064c04380fc800314f429c8017024a014c1df8055023a04f40b8800101a6036208ec195032600ea06cc18f0326047407e4055831e064c00b80d301f60a740b8817508b60494029800106f6131402a813d0ad101561bd819a80a7005c069817100a603640c7819301f605d4213829d00020dec2628189001e01520c4c4c5053a00041bd81890337003402a4189831200420c8c161126d06262ad819a82e3005c069836706be00540c482f90b8e2854219847d02e2005c069853906da063c299835f032603ec15d855b13ee11620b8c01701a60d9c0928539032a063c29e837103260efc0c880fb02e2010451a87b1039e0e420c8c017024a04f4069835f06ce00540c482f9142a116c17283930efa429400b80d3031e064c13c80fa8313005c0698145831e06440a3411d88b60dec2b440558da2015208dc3e304e1036600b80d306da063c1af819302ea021e43d80fa80ab41d458482e5002a130c02a8281182e0bac5f1405586da0d9c1b8835f18aa0bac60c4053a1b6005e08d805519aa14e41b6819503220d9c299837106be114c14a8bfd050a005c0298c290dd629ec0a88969088a3262029c055023633545fe828500a60dec0c7819101a205140a382e500022c7200bc0550236063c0c9808701a2005a043c11b00a6021c08e8c670a66015429c845306ce0db414a8bfd19aa0a140c48c47032a063c0c98c2901b2077c01c8007002f03ec14e801681b306540c78b0b0e3a1c8483c84ed01b10626623818916e104760d7811d0b0106261b6819106e2064c0e181e3042217320b2c1e30ea504de3688768823704dc02a853906da0d9c299816508a60a546038443050a046c59e416580a6021c0c7819301f605942c080fd0c260a7422d860d00aa0dec2998189000228e20b2c18f032605920c4c4cd02c212ac3a38af3002905c61b6819506e2064c434413780aa33a208ec18f03260ae407d806b0a7d021e0298389023a021c1c4852b032a063c29e8a1b07e1021e1e980530712064c0c785390a56120408085d301a201ac14e811d02ea015425583cf010e0b941128223039e04dc0c481711881021e0ca836716120fec3a38077157e04dc0438c9887f70db41b3837106be2c243a38707157e021c6148a7b16fe2ff2043c421083e119467b844318250156029838900aa03442e98055035e16f406880530712063c0c980fb01fa18542a680d10a720db40ca853d06e2064c2a9854f077e021a0b2c0fb01fa116c14e83fa81b307244698bd080ab1604029838900aa174c29e853900a60e2406c83bf0b0201541b68195031e0dc40c980fb057205942a980878426010409e8009032a064c0208087043301240084165831e064c2c0805501f603f430a910281b316042ab89f680ab014c1c4806b00aa036408e85572231047629c852b06da063c1af81930902289a06cc55b2231015629c805300d6001c2df83890a560db40ca818f0a7a064c1df803b027a01542408641020220bc14e827b20ea1d0c83f81651932296c65740558712065400381930a7a14e41df803b027a14cc228806b06da06441b8911900aa157c02c821917e632745b48c6103d2255448880d9143d01561bd864680a7113c02980591945014e0c7819301f604745fb8053089e063c0c9829d0ba603f422d861507f616043d98c43050201542208c928ba714e4295818f0326120407e43c982c21d3a08ec053089e063c0c9867701f603f422d829d0ac200241fd8581023a0a742e585390a7a0b9458485d30f6644643a387410a9e2afc858841d0c9e012400583c9010e19945f98c4116d22b144b6466588822d6c1da8c008c9f12ac29e853307be0f421fdc18f032205140a382e512b901560c7819301f603f414e845b0fb9014e227837d032a063c0298bf7181e01545f1864f0cee15845f9843f144a123c1fd464f80b22fca02acc0f031e064c06880fb01fa0a7422d8055083a10fc5f94055831e06443c98749136a2c22029c44f031e064c02980d100aa0a1407d80fd053a116c327841d0f261d2458482e5023b0054255800109990156068844f031e06440c980fb01fa0a7422d90750e8e2afc21084ab028d014e1b3836d052a14cc29c8453089e047461982850886014c60c85311845014e0ca88c3032225a429e85330dd62e2c0298055148e277c545411d889e06540c8811d05020a146278cc30cca05443758bac8ccb0a141408c4f0a6614e42298195031e06441b8835f0c9e22944a186650dd62f6c5d6808b015a25945be8a3504911aa654d87928c9f1104655411d86ce0db414a85330a72114c08d8441088632aa08dc18f032225a44e0811d02362bf2227c18f032632cc227829d0c9e03ea227cbfd193203d400b86a90ac206540c7844f0e8e1b3450d8bd08d9b0de41b6818f03220d9c1b8835f02c20004023814714f1113e0c7819120ea2c2414082e5188e05143d98580802f326429c836d032a06441b38533032633542278bfd052a243414284450e8e25a4461891d0ee60e1c1c28055074e005c5cf86cd16e11b460b087468b0314ac2c046a98cee193e07a8c988ad32a6c2b4464781a230a4003806b0a7e06540c78c670c9e2f4435480a307c208ec32384e30002011400a8b9f043a21aa327c23d008e0f8c32384e2827b193c09e8c928c9f04f464e83b116d1) (ReplayFast.packedGroup 6 0x1ea408140d78ca2035c33e483f844a17641af43ef87de1baa3f5c2b902051046317854f0aae02ec2c58411078112c61d584b1154a0e4a3eec1ed03491e1e2af878687df149c1f7445381a6114a0f5c37b03d50d3e2e5834e802f0dec00b475389461d4a3aac00f0ea917c6221864a83730dac0dc45938b2617c232dc37b05fd14562c8865a805f00dc0174145806e0512037c00700dd136e2de87dc8667034428a42d18666136a102c00d0409085e1688216862f0c5c42c440389be100a27dc0d509f51d8606987608dd7127437546c58ab62b82336c37b0cd91ae61d881e90f1a2632354c37d0d51097e12f883e85c70274171434f90c6110c2228ff6820f124c08342e3842a0b8a0aac2a902a90b3636290090d723e4a083c2cd020e0d3a362c6c505020a0c78246c58d8a3b0a3d0c509067a05040c1450d8a1a1d722d9c2570b65184e25f83d28317062c27c87a08ba7174c43686128fa7137c28181ae8e1721a46bc81e51abd197e28284b707ca06ba083d171020d005e1f18591002e0e522c1c7eb04ed0d1e3e98768856b0de40f5414588ae11fc2ac82b9034224ac0818583068e0512157c2b5055e058a202c5910cbd0dc62ae85c508f215341b88617080a12cc385440588f20fa42ae8405074522362068a62910b1dcc55f89da9103171421a487b895e2ce4418428986f20eac2a2828912f521d61d88b33108d21ce07a80088fdf0d8c11b875e828b1aac23f855d028a2c1430d46bd86f61af2275c2230cde13ac3f7486d83c607b476b486b820203fc068818290d3353c7d081e91f05174e69785d31a45219e54681ba90c73b94775843f1dc1216e7628f0f05063b9242cc6630499215625f81c690a30eac53440d987560362134c0cd013e09a40ec484786f625ea422c86712e50056022801482e705cc1884843911a26520a7c0e5029e218c0a5483581ca053c0a5482f8a8e152c2f6482b8956000a40cc0b10a92131e1d584c7132911b61f383ce8647034c236810f01fd03de2b080f70645027e204809e8b030eac2c047558eaa02c400447fb8a122b3a04ac043015a025427147f9808a0dec00a47f182d2257a3f1c59112f5116642c81e30ae10c4618884588807141420181ae8fbf09741b5835d04f11f762ab88ba8f930a043e646a98d5210723e2c1690259192e142864b14e50ece0a68147062a0eca04fc09f10a10d0616782250682088a3dbc56103b51ece15484bc8b330ec42cc88048f631fc401047a7959e040a3c6caf10045104e203858e877f00fc01c8413077d131e22d8aa3070901be56384c70e1e0bdc037814a8ebf088c11082f305de1d7a3c3c47f057203fc170861c8f0b11c45174779847e1d9e156816285fb43cc3b982fd1195150e264854289f7152426284fb08691d8623d819a8ebf08fc0b145fb90ce175227dc549098a0004219419b8a92066c21a40c984be032226dc4fb0bf5056e26d830f02b51d4e29a849906460fc23a7c2f90676088203fc2a900fd085e19c82168e7f0b7c0b147358626109617a816287df0f041f784248e0f21b446346eb89ca102c0d74693862a20d22fdc5fb0d251b9635387f88da30c4419d8162837308bc13a81b88d9b0afc26482f701b51a6e1a9816305e60d9a33fc045135119de0bf817b0ccb0284327c225161e0be2229c47510f211ec1f583e9085e1cd42294647964e0bfa202c4a3080a06ba30ac17b01f5184e75e81e91d8d17c66b383ab1ad1174e0f28d248b9b2eac2c9c3b1076a3fd22c0c017119515e61d687c880c7018c0c1457191323e7c7dd84451d8915a62b88569128224222b8d02b2072110c77b456f888a36fa2b4cef712823c3229ec53d0502246a29ecee905063c7229cc3bb08ad14ce81e82eb1ff50d061a080268a571414212418981fa040c25081888a2b05ec07e44d780d61532017c2b908fe00ba1a5c5150696203434e41ff8b222e82017c55d06560c8c0ee81db001200bc0ff88190b0605142c6861a83ff149425181450d36186a0fec1fd03fe058a269c4d31a9a355c1428d2289a7134c6b882871a4d134e14182811a65125624a848089630eac1c0400180021e3223ac0010f4d1166000847488a700043e2444f8002135a213c0010961015e000805687f70004499439b80021b921c8c00107350dde0008a5286e3000446040af800202ba1b7c0010af10db6000888483eb00040fa436780022f2a1afc00110550d5e000884284f3000454242758002134a10bc001150508460008844839f00041ab40278002009a0e3c00106ed06ce000836e835f000413a41638002058a0cdc0010a8e0e94282887d0862071c33f41958ac21f8c3de8625032a164c2b8856f03be0e9c0ed8323053a116c2f841958c4a15843f187bd167617fc22d829d0746076c1d3876683270de406f83868197032c3b08784831f03f40c4c2d3022905d62e3842c80d300340344171875a19aa0aec22702b105162e1861c827b01140b041258daa122a08ec047061903662208828810f13443c0821680b70f845b74055812e06cc02d405386f6014c0e440018002321a029c1610e55005e83f8272802b2dfc38184148003000400b812501a6063c0c9805301f6015414e8015184a105c0ae8144802b011c04382e505d600542618cc8810f2c243a3816106f2324a02ac195031e286c5e64053802e)))) (q (q (ReplayFast.packedGroup 6 0x6de1c2877509a213ec6e9419b80ba15942aa819b1a1a06b6006806b0011066e02e8e2500d615240f483b503361cac39290f30ee61db416584630aea10dc70d86250862206471384791c25066e6fc805d0aca15540d681b7033612f414e869f03d2004c7128aa91c4e07bc0e58e1283df01ac0f741ad897a0a740f4856500ba01ac6fc8aa91c4e06b40f7cb6705c218fa0d6c05d1c4a37e40cd869f076a07a400985650aaa384c1e18a07035a072e0e590f30ee6206415a41cb84761d1c1808276833701747128df901b30a146df405d9b7e072c6fc80d91c26172c02a898b0502066c02e8ded03ca0aa449c8e27074e115a02ec19b053a37e406c8e131316151c0ed876103be017470d419b9bf2262c14081cb01b2384c2e5805500d6151c4198b1f20ea386c3a187470336459c3b9845b08f20e1450e8e26839703646df8441034b1d8470d40d99316172c02a806b0a920eac06c8e1b034a116c21884371b7e0e143b7877520fe1c8c3a488111bda37e42a387c8834b172c02a83ab034a10dc42141a5931606946fc82811b7d06962e580d91c36072c6f681ef00aa262c2a381a503be076c14e89950efa429483a8df883df172c02a83ab0df9072e2e5805513161a546fc82a90ea2389a06cc5cb00aa03644108ded08ba11940e584411b7d072e2e58055131607941d58ba70c920e140f7876f060a41e43bf8df91696072c2ba857304fa0cbc372910f0c5120862e5805513160eac2a38df910421194713892b03be36fc2208281127120862e5805501b303646df48119316172c02a8df903ca20643ba872300f236fa3b0c7611c25202e22d8ab88d53119422186a8900f11944a647d39c461d962a88de0889b37b44988dac856b343470d821f875a118a09dc3ad056904ae03588e281170a0438a84ee80bb01e4391897c80ab259c02a87d3112501563e989670a8e015455b880b125101564db881111061f4c3ba878112ce0de4035854900aa11344718765125205441bf848b0e0a1b7402e83e1072a116c04587f909560f4421a83d5100e26ca045c931139e220c09d896706f20b941128223135a08ec113821e80bb0f4c1e784ab07aa04b402e8169154101564db812b1252259c3e987811022220c1bc806b0916138c36e86e120f220841ca845b11c61d940a88055011641dc04c829d21c120864b383791106122c36e837f0e0a204403583e107a60f3c25583d51042238c3b2482182a204b4046805c8257259c1bc88830276273c494848b21620dfc85285470f9226b2045c23b01160894172812a90231f4c3ba89670ffa20844d9881110ae2ada410c8830fa61dd43c08967104201ac2a483ad033e0e1402dc3d5086e0f3c02d8430912f1c8439586a091071f4c3ba878112ce01ac2a38897136e011c022844d0eca28a44718ab711061ff244bc7d312ce224e27d89b314aa24a2441c3ad07060d844874857875a27fc1c24821956e204649487d312ce151c405c76112fa26ca3fecd970a9e363a3fac3790b2d1f4e09d87230fa6089c0d38acb13591f4e09d822305ca26b444b89288ecb38942a78e228da343cc3b98947070119d620787d28ca30c84454462d85b204522ddc553110516161da88208a4314842c289611f3a3e842dd85571f4e194423283e107a612ac2108abf0c591946232839521e618b639e8f908bf30fb40d745bb9f42156c7c1458b855218b22c2c05912c114be225846b0859148625680d31f3e03d47ca44ad80b23e8a234c44306fa265a092c12500450cde58587f513f1073616e8856824f0aa409340b183ca0cda035c0b100d607321abc6d1044501ae058806b069303447ad424f80860dfa035c24f016211a42c2806b06ae0d24058852f0ffa00bc2e58285088621c481e903b12e6073c3ec8a430de62afc85e89fd1c0e12ac29044698ffa151c1a4852f06fa01ac449858b008e02c414088110686164481e81cf047e224c0588547000e0cdc0ef81ed03b603dc6bd880b07720ddc2564337866e01e220ec23b039d0d2629787fd1126162c058834912ce16147ef823d03ca26ec5a543499126162c0588349121a1d0c83c90cb1fbd0d2605885490a8e11a414e8443050a01ac05885490a8e16441a487930fb627f420e85d70baa12ac22d86750c4617e41d2861d20860fa43b24349882e172c22a8443050a01ac44980b10e461d2413b82e506ae0f943a28225044627b412d85650b7609241ac835b06920a544b14469853a110c142837d03520d0c17f84f309561d243c7845b04ee175c2ea82e50cea194431185f908d1225e14089a28b0b16147d148958f82169a449ca5900d5162e0588e8084bf088412f8076866f1224390424f849e03440588f5a849f02c44f680b1066e259c20b824f0a5f02c47fd424f8ffa0a1c12743378ffa02c4504828101a6162a066c3370a5e0332090c6f3157e110c4fe80e502420c323fec0b11ded049e09389a08b1702c4127896689fb0aa44c7424f8f561f6c3c980b1205621c42c5824f09fa1d122c5c71f214a1c8437984430ffa0392035c0b100d640821d0c23f10fd0d5e2a38357074116162a9903886af151c1d283d306ae0f3a135c58b04d61612436c059138d21660f48b22851b0a342c244db896606ba1a2caa90552077c2ff86230b1d05be31784db0c3a0d140b747a98bd217bc24f8ae48cfb) (ReplayFast.packedGroup 6 0x11c5148117201a0f2414e82a920b209440f04761808e1d0a3adcb5700d602ba3a1c16112f11cfe79e855f1ebd1c6e3a28eb28b6b0bfc38d85b48e4b0aa4327471f847a0752305c63f0502182c17f471ba14a1c52388c6df121d1aae0e6821a8b3b1674277403783420ae401b86ab03c2144c571470b956a211a1fcc28307f104260848804842f2cac17f41d383a609144488731042e088237fc2830dfb12243f342cb88820b2a37dc2810dd51bde83f890e8dd70bfc1a190a514211b9614e857c871f080c1c745f783be17da36fd07f04e51ad63ff822489eb058427a46ad96560dfa352d0990c7d1a8e0b0872a896b0a0c53284b48d2b09cc3fb863e811b02344224581811a1602092c08d0249022e046808a81630234058424f811a093a344c08d1231005604680148cb302343f14095811a0252323c08d0c8d07fe04681fe832302340c84137811a04da09ac08d026904f6046813c8037023400d4643811a190a0ccc08d0331194e04686b4832f02340cb459f811a167a327c08d15b5165e046859689df02342774123811a048a247c08d091d00d604680348c930234588445f811a117a273c08d09cd1226046848889c70234271448b811a122a20ac08d08290dfe046837e868702341a142ff811a0bfa31fc08d106d0a5e04682968bf702344bd4273811a09ca2fcc08d1535017e046805e8b6b023438d45a1811a1eba2bec08d14550e361c685a08a6702343d640658f8201920aac49302a9059604681648a1f02343cb4161811a058225ac08d096911e60f1847889e303ec28780fe89ab03fc0ef86fa8933119446c4319930a01e20cdc71d0e3e41e485288cf039104be02c855100d204bc10685570632066c14a845b059e1d6a0cdc2990d12066a241c45b0b4511e604686ac88ef1714163c551058d037e04680df122d113e2af84d68867170444343f9811a0fe2217c08d0bf5100624c828c879302341e4437d85962b4c34f437b8aa60ef21bcc2b905910dc61e888790eb10cfe250849d00750ce6046899c829b21240a6432b850238ca031c06301f90c962e284330002220218ec05901ea403a12dc08d153d078623f8102811b11e4046853b03c215f41f0808d17260de412d903d1eb60f441b884ab207614cc202431786ca0922183c2eb04ed0c161f385f885b70f4418b82248313034c23b81810311096e2be808d0ef608ec0e783791fbe08f474041e1811a0f3a0c7c18f0205062e2a5818b0c820d8c16d8bce8317152c417831d0bcd046626f84e5085d02361be833f011a046423c8a5f09e2089458782f9067227ca08cc119011a0cfc11287a107a50466046833f0152023419f847909e2297c0bf864e811b15f419f837d011a0326205839e811b11e41be833f060a0234039854b0ab20e7c5f580d3086102361be833f073e0cfc1be832b06f211e41e984bb14be2b3c180848309e2137c182823b0dd6113c25184a5019216d41bd811905ca088c4ef825b060e196414382150492078440f8865107a217c430885d109a20e4192840109aa02340c5437b86f23fea08cc3790232430c7ef4305867e0df4182839f0af90c1619f847906f20dec205902107720c12312c49d08a118767848eaf05d63b8a18ec31d0d0909b621a842f0b821bfa133ca6f04da099a19fc33f0af9178e069842e867f0f2c229847882af0d6419f815686fb15f41bc837d08f640aa2bec37906f640821abc0d506ad15be5008a03079d146e365867506a9136e338850d0cd1136682284bd81a602ba248c3df079d11e61bc837d205511362ac89f687ef079403f43d9879e197c1e843a5879e0f441f2830087471dec26f86ca866b0cd423d854b07490d5e262847486a312e41e940b98172107a143c2870e150cde395869e850f21a414381ed1fb90cbe1a79010860b0f4c180c4bb09b50b86022839684cf29bc133836500ed0ad621f87b516350a1e0f1886883df07a42b9415b86a21c440ad41e18d4e1a8c3528b488397098c39f41b7a042239c56c9046804f0904123802706ad06960238da2833710fc2be87c6814b142c05241098ca6263202ec05d1bf103ae2c88e2881b31644706405d81d6066c0e180d905ca0174084828312de05842268223008e089c6e981a709f61c8c70d86c11c0d04260e181090899066e1bd837d034903ae6f680eb1c0d036670380d90e8e0de40b0819b1c3613ec6e9804701d611320cdc7490d82017206cc05d01b209da02ece0700ba3892084c7d31c0e262c71281091c361d841d5856f036d042670387d31316389421f81091c260eac2ef41099c0e1f4c0cd8ded13161d9403585490f0e389c3e98e07131638940cd8ded06f2151c442819512f503ae02e8e2501d6386c21f819b1c461f4c2a4854703c2072c68685a31b7e384c143810908ca389c0f787470fb21754311861d053a26846fc41ef887e1dcc55f83870a3627f20e5c05d1c4a03ac70d843f03361f4c2a381e303de384c1d183a7039624e20f0c05d1c4a03ac70d819b0fa6116c6df8109887e0a1c36f833710521f1c0f081e307ee1e2437780e501c6136424881090dee1e0c1ec40eb8ec203ac6868df903361f4c02e8e25124a01740358549053a0aa41918e2708fa1402075c19b0fa601ac2a481ef086e10c43a8845b1c4e03ac1548df883df066c3e9805d1c4a178c0e5c2831bf1)) (q (ReplayFast.packedGroup 6 0x48e138805911c6049a065c06700ba032c0918e6b0ec23fe2091c059018e09c44718d6c8197032c73584d109da201c09188971acd048e4718fff00d6223a065c05904e2238c0938d16816334d43e88d3280bb019c05881230196017425e8e03018e386202ec32900ba12f470f43298552111c1138329015e1fb44e143298fda36ea091c0b100ce048c065412982520a42091c12306520a0432b8e050633079418c43299b72031c6de4123824604a402e8e0b1b8611040bc87230e921002094c80708ca0aa439e874916122afc0944123861a0e4414887210e8e10043e8808b1b81032e6fc80b180ce011420d838903861d0c05880cb0722415426185c7015e14ec43c812309ae158c1949034819740340918ff88163019c022841b01960a4425e804520ba1f4405840cb8196403a20dc067008a0c343a387210e86106c20f87452025107e20d80450e863c5220dc045061a1d1c390841b0e8a01142fc88070e863fec36089ad111e406220dc0450bf2201c77483911e3e1f4478e40b7888202da200c7451b850f1e0b48100872305843a382830b3a1da21a7c979008e105437184490f3a253414e845b07c608f4351825103d6026404b8d7903be0e9c0b480ab055700f4003810280bb01744474271875a0bf444b4127818e134436088071b321ff444741238986171c29d83d307aa0f840af8a9d04e1032e26185c7015e14ec09184d6816305843a3834f01163c32040c6c100a9019e0e180b10bce032c1bb82ab14520fac36580810ab212ac03382871ff635ec2ae8897157e108420f903b08b610dc27e8127073e09ec81c84a3105d019e514855900cd0aae1558401078d0aae05884010556179c1c88e9b156610a40bc440181961dfc2f342ab8196179c1bb80b111c604ac1558059078f1d9474042ab877214d42ac84010b45032e2f380b10386032c1558a290ef60fac365855909560f1c143841b0816103c1cf80a70476116c363441b87460f7c3bd43c7819602c402c81868557032c1558d7b03c6094474042ab878e179c1ec80cb01620aac1c8881b08ae13da155c5e7019602c42ac89f70556106c0228da50a6236ba20dc30d0bf21b0444b8d1e8557179c2ac89f70162032c15543c78bce032c05885b9083613dc2ae9103078e011402e44f789ee01146808da51b62078c4ac44f78e8639c41488e9c8837011c3b086a31b1d0f1e3a1830d112e346a1c8c0470ec20c342fc86c107220154881911920d60a4480a43918aba225c6c982911ad90aae02385f90d8205e422086a31a65032e2f386130162032c3bd83eb07461b2c25582ab035e2154207839f06aa029c22d80ef047601040ef86c684271b2c255877b07aa070c514855907460fac309841709ee0aac0d7845110aa103c1cf8355014e116c077824108360104220821305ae0b7c4178f1c85571dec1d182aa8197179c05880cb078e0e443b2c76120650f1e065855913ee3a0402385a308b60dfc77b8b2b13f240e21c8cda70eca39fa089c03b007a044c3ef821284a3011c12840cb8ede032c1ec83d507221eb422083c7070e01143ba8ab31b551eb66cf87651c6d0e463b0899907211e86238810f00c5032e29a80cb0c4e1e843d68441078e01146d28db107ee36aa3d6ce2f1b3e1c2471e47a18772011c11e830d0e5607240ef810f00811dbe2ac89f70b46116c2dc83d907aa1dbc20b85070f711dbe4a0839080cf02041f5877b0386019c46885d280cf0f5402c800900ce029c11d8471073e0e9c3598383053a29b43b74081877202023c3c63502f1179e2f3878701611e5e2fc86c08f1314c481045e78bce27dc0589021200e14c482645e78bce1e240228e128f131e5c05885570f111ab6356841e8f2f1d0c8254789861a401c39e904e8bcf02c42f38787a09640845598a6702f11d7602c90208d03011c14845e78aae179c8038d8303c6413c03f8f028bcf408426cc05911c502c605884bd09b215642ae85e70d021e1c3ae461387d2184a3c3c1e520ba01fc786475d9c324164384c04505211a0680687651be9179e2ac855d06ee179c3bd90550ec23a4a31bd00d0ec239ba2f3c63707aa1a0482a902b03ca179c6c5807f1a591a0647183b9063a40a43b080811cf918de1ea900d1fee0c744718d6b0bcf08a43b9897886d7011c1e4429182c21cf20d9c54b0a8e112c31b842d0bce20bc0d9868305220dac16b87088723011c0af43298a9614bc1ef85230d020e443078668824721e42a5855706e20f7c33886690a461d72058c0b10eb60ca409190448f070aa40cc41239452440c4fb877f069e048c74a8e971b520a0c15489a10e8e1bcc73e8e350a0e42f2091c04702c21cac5a08e1f20c240bc788844502450ca63ad80b1208a0ca43bfc5b906ed0ca65148e930652017400d87210e561a846c34329847a011c03585490b460eec19483e107ca032c0b0841507921cac371829d039202640ef81690082126c1ec840306e2078426d434f9bea40441a781231dc902c63ad9045145202c4881877f1d223a5c73781e500fe38d23bfd1030a9a16fc11e877f16961cac02381608eff4164806905705522d0485c89a0816328a40588e928ecb01143a140b1808e08f4058812b0eca2d2c244872a8ecb011c6c286a383c609463518b22816308f4023806b0a9209445a5872b003637d40588dba84a3) (q (ReplayFast.packedGroup 6 0x110400141e38bb2109441f406f80de00220f0d0ed0e92162a0e4c45b053a040a0d9cd6711c637c20cbc55710ed052614e82b1056e111c118816280cb0a743f8401987c608f4032400b8016034c00c40758a160e741f840518b8e181c0284019815e002e00580191f71002e005814909922a5415f80750245002e25e8019001606cc0e181971ed506ce091814980160064033c4bd1ed500660338019152a0afc26481b300eb0bdc35b870f014201d40a441c7918e01c438341b38386065e54a83dd09920bdc35b804b116e09220c3c383070e0e9c21b84a8830b2a542a180750e1d057e79a87d11e61006600c8f3300323d34063cf5b0cae3ad2033c12300323ccc091806680ff05ec1d9406780ce006403f80c71e8a3ab47ac82810631031e0af8657018e3d2a0afc0c71d6501fe00c80671eb6159400c807f111e057c32b8f4c82bf3aac29889b080ff01fc22080b702f214a47a8407f9d561c3475c406780ce00640cb80670032061c0c283eb01de057c0f288d11e8a01fc7af418780ce00647568eaf00b2084c0c3419780ba06167aa81b31e8d057e7b1899b1eb1019e09180670032374a033c12302be019c00c81970086061472341978e1a05843a183910e421d1c38d8f77136e223a0afc12300ce00647a28e45018e010c7a585f90d823d3c3e888071ea1019e00c806702be065c091c0d10245065e7238f551b9a010c0b0872b0d46065c5a08d3f1eb214e47af415f80ce057c02c812282bf00646e9815f038e072468981e30a62394444b844d0db21dcc0b08e4d04520ed402680208393010c29887430d46350c2268d46838f373c7248d4100861a8a0afc0590366071c1ea818502be195c6d941858cae38aa0afc043030a057c1d3844108ae0a4475c41b38cae3aba033c01900ce06ca0e3c3d1079e14143d0865e8367070c4fd8f45152a13241d9817d0d6e1d34387406780b200640338123952a13241d9817d0d6e1c3c32886cc80cf39146e58eab00861aea01ec0430bf10066033800b003200f4091419b876207ba091cfa31d923554055c3ad12a100f625688e28033002c00c8067007a048c05540cb8552190a055cfaf1f923e8c3bd82a900b2187c223406780ce00f40058de1008a11240b0837f129a1e74378845b053a3e8c02c80ff020a3b240a8844101c1019e00c803d001602ac091800b033628a43bd805d07aa06cc7d38de31ab2019c06541b38ef60f5402e800b03660a440228ddf1a061cf43b9822883671c246ec419b9bb61c247d941239f5e03be2ae8a2881570064055877b07d61b2c25584bf02260e7c22d84710cea108428d80a70f1603bc11d907914e20102089c3b9038d02ae0058fae8033044c01e800b1cba002c322848f129a011c274872b06d60a7c00c409986c207aa00cc45b053a105437184490f96070c59183e3047a077c0f58099012e0e9c1ff81690156006412a81230aca0eac1558286824707cc397865522121f3c16885b30b51044e01e800b0246044c72b8f9d06ee070c1b58251055216e47d3862710d1044e0058113008e39720b2c29d0c85048e01e800b02463e746ec800b1cae045c0cc829d05523e9c2e1855d08fe1534310806b09c207820acc1e90b09055e02280471b41048e00581231b42011c08941238016045c33f8113801617e4540817881971b9c7d640c1908e02c655f90f308ca1ba2045c3ad05f9019e02286ae80bb156451440518a42135a01ecf990017070c08b80670712017401e803f0a6a002c26185c7015e14ec26b800700a2099c2b1846b0a5e10b42a0849f0942048c3088697042a0b8c2ec816306be0304118826e80a3130c1e985c70a6a14b40d980cb02ae1502005c0b100ba00f40458067022e40ac2ec803f0a5a070c063827100a23614785800b017e2384140811300ee0f541d38227166d014613880511b0d04a681687d1205d02c625e80b0824702fc19f40cb89860f4c29285350a5a155c0d9869d0a8102c602e803d0116019c7fb80c704e240346b5805182da00fe01f83cf07a612fc1b7403f87da0c141b7876a807b12f40458067007a00fc74880c71cf900fe01e805d0bb202c404581c3022e011c3b08f0b050205942778d85044e002c12f403d8162022c2b2803d1cfa011c3408391205e26e4447403d8162022c02e8067007a38d43cd8e97111e1f44028403d84e21764023868109d20e4439080c5007e00f447140c59b121f446c540b18196034c04586370196022c02e8067141239bc138804709d21c842ec80b1007e00f61f184e30dc207ac1d3803c807f077c10781a3044e09d201ec0070bb200fc01e810d015603140b1809705ea0a4a065c05d0116019c0578e6f008e13a444b88e31ad502c60698d6a8117019c02e808b019602c408b81c30252048c77b828102b20a1c0cd807882b3176400580bf11c601dc1138159034e0b9438e8225107e41e411d810d0bee0722091c5651dee0a0481d888f0fa225ac3798abf061a105c4b38569024d04864718d288163016406382710a62195c09488e3016234ba065c06700ba3fec02c827111c635ba045c05d00ce032c094812301163a04276834e8117022c7188e8505021f444b581211d05049e46e89fc8117159402384ed07221d1c093888f01162412093c96b1df5048e02c80c704e2195c093812309b234ba093c8e31a21) (ReplayFast.packedGroup 6 0x243c1ca8d4b08b6052400c415f80fa16040af8f891cb6377c11e804303321614271829d0459098e72f81cb8bf610fc2fe867a82bf155c03e85fb04e6096c87987c10a060e54321845b053a397400cc23d0a0a0062015c017004a3e8c0af85190abe068414382b9001208fc27881cd005601f410d87d10a421c5c201415782ae19fc6e3415f9f4614640d0823f00fa16040af87ef00e63f020afc58102be396c0648dde82bf00241bc801080fb0f841f183cf07a60f5425585450cf6396c3e88e5e802f00940af80170a320a2c1f18fa30712098c2ad8181047e01cc0e588e3046e088c290831504d201f41ed83f10a4a142c289818e8517398c720851b1cc1057e0af8016845b116c2954017845a3f2c7e48465002d072e1c481cb095609961e883d310f22c5c1f8422d9ca61c34730415f9f46057c116851904c717ec2c080b11f8508b60af8a0f0ebe060411f821d00e61fbc18f814b095614640e5d0d91cc203246f14181941e156c242827903b1057e1f083e3079e0f4c7318e6107aa12ac2c884650a8a0ad421083091cb6397c3c582e50ab6153c83f9167044612645a6888d1a2a188c11640259f723e647d181cb0a5e0092087c635100d00960878025022e06040af859105d6098c22d86e50205098e25781170b9e439c14e83e11142040a0afc0830a9a057c4af829d0f3a111c3588de5046e05220afc94d0c6a37944718d5b1d9e03ee1d6844112b5009608782990b22009479482dd05160ff40af402582f62c04012845b1572293c158816306be0994110402582f62c04004894d05160ff436d874904c603ec012829b0fa2354c1d6846b12b50a6e0828d57075a008c22c895a8533020c2a68f3902f62c0414c845b15720a7452782b1088e058c1af826584ca028a14cc17b160200244a686db0e92098c55c80fb08e6041414c8025821a00941af80a285330e246ad83ad00461ae414c81df1f8a10447e74263853a0ac4584835f0535043e1318f8d1fa2164408782d305bb116c321829d020606060c0867710120f4a169cfd11e6e12bc2c290e7008a0f8427b8520821f3e340bd86df021e116c08182d30665043e0bd800907122534876839511b20f846ac80a911aa043a131c70d09fa3e3a0e5c1cb101a3f220e5cfa30e620e2405282f508ca0b940e98245161e0884406894d0e922c2413b829d04f6075c13c81fd03960b7407f80fb0302125441788990d9e134a052c245161e088439880a5149e0ab417c816302f6099450d40a583a6156c1228b0f04421cc44068009099e075c17c826306b60cf4052821a8b0b11244a6456589564362039ca0f0ab601ca275c8d709d515367c7880d1cc5150e005853f1f1503ce12282210e522c3c05182390fbe03cc0eb4541848a1cc439480a3014e04fc19e86648a73123c794452f80163e2a295c6e10e96040a074c55f0572068414380e90d5613c2282c5ab0a921792265c4bb1bb10d661ac836504922c3a25dc043097505f62828795099505060be81410d6914861e988a110121494284818e830b061409144cf8e4e0fb4267451b895e0bac18445039ca6010c6ea44fd8162196221ac3ad04e641fc1c98aa5068d0f3627e850282770f8c09d426b84d60f321a6c3d50699000600084348a0713140bd83b3172513f626281c7172513de4718de289c3238c6ea410f82f6029607d8103021e0094052848089ab0ae426a8286899f05ec5308ab8881f0a74405440388063e7c6a88fbb01be3b12201c5710d86116c23287eb1d9a3f3420180df1ab1100e7cf84651f4d0fce207840307e512ee05685d109c5005617580148963119430144ad87c61c7a254c3e3155d128e3fa86c0894301141bf449d8016146223fcf83122a3af200ac4af002911ee2fd90f30ee612c223ac3e31cb911ae2208ec688a711041a34053808a014a0f7c3ad08a5014e0f483b1089219ac02987bf0b3607ba229c2fd0bf504a6031812888631bec786442d8ac2107a214c01110e5107e14086fc883712243a3871509dd1006031831d1ff50236221808c87ff110450c43ef9f7a0aa432943cb86be08921e2c4411d990e962b089be873b1bec77b408d850a02321ccc59103c90da622082eb10f50b0e2b0839880e7058c121848480c7034c23d806306d20fac039877b073e152c1618430871f1644107436988f6018c1f586cb06d21dea1c2c33315720b4e16982bb949e0aea0b0c1610e4220121c1ca4900d60ef21b5c1e9067109c61748270862f0884111833b062e1d3a1b4c39f0976044a180d03d006a40ea171c04304dd0326021825a80c7436c003847b05c6152c1ab8475086212ec03184a1074a0c041e580c88653073c1b4821085c7001c23d887d115644c41f482e3098a0ca4180436984760f8401a4361a14a0bfa1a7c35709f615321a4c5910b2e0d0a1a3c6a507090cfe11e837c866b2b742fd4329894a018a18cc6dd0915035e26780d682df155c0b74269881209a2171c45306690b464368348858712741f742b78a4a1d4a0dcc36503710aae281852a852706b41e242878abe24aa13ac19d00150556161815484e315641c7426f82c21962133c0591f21097e23e875101fe10dc4a2406f81aa01ba090c1211b71095670288e31af108560b0896a832f119438540bb832e0da405d4213872235f2107c635068507ce141834683cb))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc33183050282051c0b182310021051e156863903ae0b5c2f44143848a01b41108b0f001223a405383e707c2286c1a581d30a96159409f414183fa075c0b987a8827f0f44334861f0eb1029621f881c8133156c37d407d875a02640cf406d814a15041228b0f04420894118806d05f20d6c527842b067a01f4889406d848a0884112813f0286286c03683d0802f005c7d5413185be0b540eb40a58aee0292095c61d09cd03ee23280fa82270bfc85282eb161217d432340fd808a13a206ec89504e502161a88490806f160413986f71b0900a6240818e804b034c19240058052009404280fd00163e2c2b081cf07f6090c11f80051f2a3e7c07a8036800b0fec0e7823f048615840028f9100b200de0c280370f0a05ac52183d90cbe058c050c2f109d5001600580a11f4603d476488e3030a055c2b08004817309c42d18b1306160b22050c3eb0aee3e0c7c388d11d7902167cc80a101fa009406e80b9010a002c7c1822d01ea05e40c2853881bb15847dc8e5d1f463b2407a897d030a123c79940b98016394a050c0fd004a15dc042800b00ba1b2c3bd8d4b1f123e0c11684ab07aa0ed405c408580163e1a038c0a1076500ae0318180804b014401280631f5d00a603180fc804b009407e807100523e5475f8f9b1e5612bc7c88059010a266c4718b2b1caa093c6eb402981fa01c4015802901ba1644089812b02623962095cec9095e05040b2887105d63e0c7d2823d002a430c6ec82a902563e9c2ae86c88283395c07a836911c63682089c02b01ba03f403880250ac2073c108823b07c2044c01b83291f79044e17584af080a044c07a88e302820da40a34141806e378a089c0371f4d0376014802b1f7e3b3c73180470d763ea2014c02b01fa01c401283eb07a603bc2bb88a1095620241cf850906aa00a400480f51f523e0c7d382eb214624844f8402b81fa01c40128f391d4e164406e8f2d01ea238c01540dd9e72164479783eb11420e7c1d384531e5901c67cc80dd01fa00940388fbf1cb23cbc2c8804705d60dfc8528b09053a3e7c08981318b3e3e1a089c0f50ac2073c1fd824307d2060c3cf867c80e3037407e802502261644098814100e23b047168ebd091e1a0412886c11d9a174c3e88eca82cb123c1d44071895e01c40f28e5682830bac25781cf07f608ec1f08405028201c40a3c0371d9901c602382eb095e123c186837f0f261d1c38280711061050601b8e608263009479941139d9e3ce4731848f14aa3ea206ec0fd004a03261f586cb05562022038c13101ba0c1a012c07101fa3f2c2c88113004a3e547c88e5500b2238c064402580e203f47e581130b2205047cf8e5901ea238c012414180e203f47e581130b220bfc2fd8b2b0fd21dcc7648aad1bb2006c72b411387d61dec2bb86cb01de12ac2608113073e05047ca8ebf13363e420a0c45b028e10841f78f8681fb01447d7407180e2074407e8f951d7e26946a68f911f0211044cd8e55047a0df47cb81410b72109a0a0cebf1f22266c72a80c98192375a07ecfb91aaa0744131826d084e146406885b908e217ec3b9828b07c20a6407e8457074e1acc0b2847e81fb14642fd877301a2086c1e8814101fa040c08882ba84370f5430f822104760c0401a821b070d0a667d48ecf05963f12145c47101a20f4c1cf8141094a03f2136c011118d09a62ae86310d91099e0428b2b049d098e3bd8a290d9603bc02e85470a9612ac28c884b068643b43a482631aa23e1c7de87b31f6d098e00184370ae208b410d8a7f0bdd07462b08577039e0fec560823b07c2074400882630012099c7ca41d187f6073c2c6823f048615dc2b084270fde14b415b882d02c6101c34285eb04d217240e88555076e08042c74269855e11bc30d4263802221cc72b84cb1a9d08e642c801b0e55071e11d83e1097501c60288fb5038e01447618fab1f3a01c42558398828f2afc32c407180a23eac7ce805907a20f4c43c83f10a26051c1d980710011071e0288ec31f563e742208fb50b22231c008882b038e0f42116cebd08823e0a10dc3c51f4d06261c4818080a306247d1801700a2062405780168313005c0698f990a3206247d1821b11c611d400b8389030209cc1a1907f121e34542478d388437062410d851904b5086e00b83890302055a0f5c3ad05fa19620c4cf9903123e8c00b85190292086c7c581eb0b8a11f428081650645086e2fd892f05f9062600b8fa30a3206243a887d1086e145c1a34189829206240f5c2ff214a09cc83c85fb079a07ac2c584f70d623cda0f5cf29027a13820c4c5c1001200440f58751064a13740c4844b035e0dbc23641eb868610d46a581e11ab1033e20480ce834303542628324830303542628a5f10f20fc4285826c82bf03541e641498e6209140e98221161e0d5c2ad82f906b60d74215833d043608e403ec0bf1435005e7d1807d002d020652184ea80fb01647dc4017802e3ee2012c0c91bb9005e0128fa3002e0614005807d1cba02042ec8f8b11c60684074823f00e502061f181570a8607ac2fc83ab010101f60c28f331cba011c08d85f908ca0f140bc402b82ae096a00bc0251f46005c4d2802b1bae238c0f78d4c8057032472a40198476060200bc0251f46005c01583590a3201f42c0815f11c600643888d52803301f43e882630aae17ec13990f30f82) (ReplayFast.packedGroup 6 0x2d40398011014e0132000c5c100021f0a053c0f31e060a0421981811b063d94053904a809b01bc008804d012e3c0a026c04d209102d6037801120a202d407881811ec903ce06988e281e30bac02380f2816b004482280110f12408c32b8f04813f0e84110407380e60044709403187aa00c425d40978502025a039c2e300e5025e2c885b480e700440378f091c2e010c10a404da04e195c7844011809a0044031900f1ff616442fd80658ee62afc5568ee8809b01bc80d801180de004474080650ac2018c0268e990652051474b404d8ac20e94161804d065201cc3e88e3a80e70e9471e406580c63a4c2b0821107c2073c11d804d074a38dc5db814a809b0e9471f4041876a1b643b98021009a08a2017c2eb095e214c0328b08802301bc017804100e6018c04b80f5008215840e78211047e0024121809f016a0ca4008811101e21804198836d028e058a078c56100c63c440788f6c816b158403180b51c4204447b78f1301e3011c20f40b5816a01042b080631b1a0ca40a28d8a812f018c2b09031042210741f080971c0604447ab8047091e1bfc3e581d50251025e04b80418b460ba410182c9077603dc07880410b6e238c0b34073805e01bc09f807280cb0194099413f8ac204fc194856104220fa40e7806301ea00241d2801102222b3c0a28eb9008e12bc2dc84cd08b6063a09fc13f074a37140888ebb008e285c12d413f80c603d410c800880e7025c039856104220f840e7823b006a04fc4b581490222122402381451ebd05260a28e0a80e7158410881cf013e08fc70685b900e60db40a3c2370d26088a088c1cf047e090c2b082110fde109c0b183b7056e080420940978ac208441f081cf0476010c25d8d81065235fc3e88212805f01bc04b802f0221050e031902a805f01bc0a1856104220f840e7823b00c600bc1d280f511c636f45c3814b1b8900be2b0821107c2073c11d802f0601050e03785610286051c1948148829716442b085fb052e1bac50c8ad504fa09fc21d84390b4e16ac353888a82930e940178f1e828f0e947904143808610b41718efc827f00bc77d4097812e04462b0806315da10c205ac5610221025e0e78561042204fc2c68097008e02d41d2853102863c8475a8f1d0652109c1348f1e8287018c21480b58ac240f42c8839c812f073c11d856104220f8425d86ff091210542fc87210e8e1b8c04b80b50166050c1d281790f9a10ec13f81471e360ca478c8055021641920a3c48b213205843998228828709bc81e413f9b36158410883e1039e08ec0a185910bf60a5c3758ad504fa09fc2d385ab0d4e16c42d7868d0d1e04fa0a1c5611af23654298832900aa36440858d92827f35ec5bb89d5143104de2c88d9a8223073c0e3821081e704dc82640a189922a5437c814a80df01bc80380a100de100205cce6f00b239aa050c06f200e01bc05040a580c6403a050ce730012158410881cf014a028405c860106ee0042050ca43039e08fc2b080a104210296031900f000a1584052813f11c62b040a1856104220f940e78613028d02962b08211039e06140798a4302920292079c55515a102960528ff9202a128c7a540a58c26073c56780f31e9e3d1469e80a51ea103ce2b0821107c2073c11f82430476044402380f302a612ec244825b032a37f20a9c5611ace35cc44281950bf503ce6fd84bb1ae101be00280f302a601ac0ab806f09862d5c29d83d310f20f5403a8175086e05ac3d58165065505ae3ba8387204105963d582810b2e3aba0abc1532042016482241498ac21e141bb814882a7018c00388731d0201ac2b0911900c6001c43980d10ac2042420f83911df103ce00280f30ac208440e7813f11c6054c2e1862722060e6c32f8aeb05e21a0c3384153839e090c309869d0293073c11f82430ac208443c2816b0cbe058c1b882f10cdd051e313839b0cbe1f5c0d741438172158410880630f0a05ac1ec86410cbe0b041b885ea8283010c4e5413f839e08fc12181850c262b3c0048561002204462ec879f02c504260238f5a81e702bc8108f030cae4112053c0470d1102862dc807307b2197c050409d8b9a232a036c06d097a00fa036c149007f15dc04e900f013a005c122806d0e620884053822705ca03cc01f823103c604240f9905a82130914098852d03a6152c110822712620ab40a3811103ae0b6c0ef82d707aa068c2f6872111721dcc0c3902a814f09140368009013a005c1108b0f11d2286c053834b201e091411082270e620b940f9905b048a074c2a58221044e1cc417a880d12620a841f3813f0cc612dc182814704f2075c14e8a3f0f51027604e8109101a016481d4109813a0164810805100da1cc417a8245161e0a84079803f021207f40a9410988ca01641228221044e05040848d7a82830164819409d901a0274827824500da0884587800911d2029c1f383e114360d2c0e9854b044e1cc417a82e5101a24c41508051027e198c83385991b3207f40a081d7053a40640f987ed1e390276122806d04422c3c00488e9014e0f9c1508a1b06961cc417a81d30a96089c0a18157027e3ebc825809d03fa075c1668164813b01b4255873105ca0a841e182cd08aa02740db8afd0b262a220b2c29d0faa401a0abc24500da0884587800911d2029c1f38a1b06961cc417a81d30a96203449882a1027e)) (q (ReplayFast.packedGroup 6 0x1143364027804e088206bc23b06d50326112822f05e6058a063c0630191031618180d6816b14d41f940b380c621ca056c0630639029e246801080db01b4008409d80c603d201fc03f002102662e5812e812f034c12f409589ca0f7a049c5470315006631a8018804319743c989fc803f2794127401d88b60a7424586d5082a1b8c056801d0716008400f81c5020a0f1c049401d853a010c24586d5015a12ec04a81c502d21eec00e40898a4e0f7a026c0451c8d012e3d1804301d500663ba8781098d0046008801900a100b6142846880330064739801900961e8c016855f0df638e2016c01100320134025802d0112156c3d183430bf61eac14088c905f9022601587a306861bec3a48e2b1c7e38f418382eb09ce176c03ac0d309560002026c04b00323a1c04b8e308097004400c802d1d02027c2ad86071d3500b600c8e73005a00641fa8e92805b00647404023808e010c6e640198032008c0088389030212f47a6834920350066011801100320e240c0802d0096011c02180f31ba5012e2fc841b12260a0429e84331e2900b608482151ded008e011900f0046004400c802d00863fec02c88e31bf100b62fc87930eea201c7fd8aad0d82244c03a402380320044026802300962bb41a1825b008600b414487e91b76026470c402d8a523bca011c0230086012c00981c307c60274053855b05921b1414e802d0476022431f82970dd615f406e90b115aa09f413f82e50d4e16ac111832d044e068c12b81f08113164471484d92079012e044804a814f008c021809d1c461364819409d822e029c139907f0139029e08b8591013a1e0429489dd014e022479040a7809641c204ec8411c0e0b44471404d8022013404e80471ed5027604e839104b62bb482a8b1320b502762fc89132055013602680238bf2201c20d82810722008c03acf1d1e3e1f4478a404d808e031a011c41b0bf20a044898ef680330064739804d014e01d40538019002202cc1f180b11ade0e242fd90f3121e0e5404e8ff708ca156c0118ffe8167049c053c019009a00440258189201e0f8c6b780b1014e0e242fd834321e61c8c04e8287141e077c597875e8163164480d40a7a0322abc3bb909901f102262df81248033006471c8019016a00440268111003204942df80b48033044400c804d00eb17041a740378086046a00cc1290031008e317854f0b7a0e54465845b074e05bc30b826a80330444008802304b600dc03a80890fa217ec045902f20620f8c00c40898bf643cc36c808b011240a203ac0750fa217ec30580b101163bea03ac5cb0bf6182c87986d90162022c0449037120a042a01bc5cb00ea36341f18d77006e031400cc019006901d603a87d10bf6182c0588d3480eb182c69482891a5d008e008811100462bb409b87d10b2241cc81e871309520eb44c140238022013408880750b9604dc1f1859120d2010c0f683b10246232c11387770efa1d7c11186d521621db485282bd05ca008401187dd0ae615d4584818d0166124c13f86a704561cec886910f222a0a9c314407580ea1f4457685f9100e1644839407588360a0405385f90b96201c03a80f700aa042c2c8906c80eb01d42c88d9480eb17e41f1859100e902260f683b10042022446541298222049e2df8011009a04960c2844f0cf1048e2cc880503da0ec404487b081ef138c83f84e90f7a1c8407b4111809a00440c48110822b0eb452f8b9307c20f544664111822a0444091853113ba2bb41a14123822240f404b8ef6822b04440088123022a40e432b8f1c824736246be86571a65045681681eb20c50446026804b82462a541ee82bf0992176417b804b0d0e036a07ccffb043e405a026c04d1e9a03e40268e7281f3004402680471ade01f47fd40f7958a0ec40f68a5b076215d4083812481e3176c2da40b58f46182a03cc0431ba501d648986bd1b010136026801100ea01e475a80471a2216440f78e3080f309bc0264075812e0136008804d00ea38fc69b8ebb091e1e041f1890f1df901d6026801100ea3a8c14080471a920f8c7b0865701160eb436984451ede1c847be87dd08663dca03ac9ab002101360268e39009a004403c80b505020e24749854b00ea02ba074ce4b008a36a205ace93013f171c26b80ae80f30134727804d002201e42af8657013e25aa03cc41f00f20a0402680110cae3a0c2df8b132232135c074896f013f02c474240798502110c4b580678de62afc093404d809a019c026801109a21e0403c809e814f34b405a8f0a813f12f469683e3121e3bca03cc0f7002101d6261853b000e0f4c43c83f100ea148c28881750ce603e417283df02ba027a026c0110386029c0268eb50cae25ac058873e809b3ad403c82e50446089c32b896b0fda02c414e804d00d6440c7af40799d6a0a0413b874121620a0403c81a703be089c21581d903b62aec3bc40a7808e13443c080a70abe156c07880f789da25aa053c0f705ca13b43a3872109a21e04023841f0f9a0a0c05382ad05720acc1118225047e058c1908f1d0b7e1d8a07bc4ed0e8e13443c0804704ee2c243b48281053a029c2af855b01e312a478c8d35016b0f8c35e40a7809a01ac29f911909523c8a026c1dd09e2073408a852509361e9a008c00500220134803406f957e2ab2026c06f0022013471980971d1d01ce2558834809b) (q (ReplayFast.packedGroup 6 0x3a84447804b14410086142844301763a047ad80430042231a016c4431bf2381c6d680590d8200b432e8a211ba60284025407180e60a140378443009e01c404c897701760b4204cc099050a110c05d80a50d8228840f085f90086012c7278ea10c122b42052d0331d0208e46bd409981de266c81d85f1206501c604c897700d601c204cc04f00de01cc14280990886388c7038dad067e3432038c04f00de01c4039409988861b2c077899b0956382c18d8e0480e701bc0278df900e601367fd8e730086013203fc22104460cec124825d10cd01ce4cd8ffa80e30a14221807315a2388c2f88e2680df013c03180710aa2403c02e806f028602b403f8aed111e0284092905c80ff17ec00d8e9280e3013c03180a5050a01bc0a18445015a25dc0388aed014202ec7b54071868e41541da8d8680df018c70d404f80e2013c82684431c2601bc803828501b2037a037d007050a110c81090510b2204d403785fa809f01c40648551009e405c386807f111e41ba03fc071009e389480b807f01ae11040bc8a210c6a2c5203fc0710192013c2a880f50ade405c386903900b211040bc8a210892254402583ad12ee02dc6ce404f80e203242a8844301b601fc142870d0176013c04c888f1eed02661428f771eb6038c04c80aa809f01c406d807f01b2013a05bc2c70aae15444bb817b0c1a2c0425380a90416161a027c285088602dc360814f0dea112402780e4816f110c09180c50c9e103c279407f81b601c4064855100fe04bc44780b7008a1aa40268ffe816f3d1405b8f50825f110c7fd80b1144101fe221811701b202c451085fb035227ec00d84ab1cd601fc1e840db80e2110c06485511bf20a1438680db025e223c0a3412f9ba603ac43880e31c19036e06c80eb02aa04ba064c0c9209a0324038906512a640e206bd041002a3d7206ac44311a21fcc1f089031ad9032603884430192035414280d701b6037e8108f6502f21bd456640db80e2035c06c9051204216440aa814081b30bdc15f84c90d6e0dc4132824701b5035e06a828500e2110c06480bb01ae3d6c3f98f7081af110c14280bb05a2028406b903320d2164406f40d788860a1405d82d101421fcc062812302f625dc05180d71af50316221828501763a0402180c481ab01c47fd90070fe6404a064ce2500e2381c70987f31c45019e221806680e703ac001834305fe1d243c78e290bba09da038c07301b2416c23b855101ea025c712856f00e2405c0648045052241ba064cb1501963dea038c55101aa13141ab807110f225dc58780c90416161c2c4863b0781054e8239057205a054c6c4407180e200aa0a9c08b066d0366039905b023e40e4826906520e216441444071898a2e4c0388a5e817b37cc6ff81eb1a0d01ce03980d9017a4114222855102a6223c80782851c36417439e82910de61dcc4d74153a01e2bb407140bd88ee025c05e9007209e414415485910c9d02f623b8097088a054c14280e302ae02ec05e815f102d02f62228285017602f41ea8b93028e1e0c72740bd850a11141c380bd026a010c7514157812e03aa0a9c097088a02c40a94155801a231a0a9c1930bf60f545c9815281b301cc06c902a824b03a414840ed95da032a06cc477012e3fec06c903b0e7a04f400d8f5b02be3a0206cc0d90e4a382a04bc4770b8e130c29d887906e2025426d817480e701cc82a80972096070c04f844520260a1471180bb1ee206845c983d5070e1dd409a81e120d9025e82581c3013e404c14281230c9e0bfc065829d0de2025c81b407381da04940399044824b40ac076c0ed088a055480382850c96049408fc5c70986047a092c445209e06847b28a130249055622283ab0da60f8452f83cf07a61ce425983df02ae1afc206840b01c6165457b40ed81da408208fc53b10f20dc404a81750eb619a430784da81db3fec0e1809f050a381c09182ff04e617ec06590a520f204f400d827713c205541728977044a08ec34f815f1a7d027e261853b10f2025404f4073888a21441d580ed0eea1dc43b986d30dea1d243c784f9201e0a1432581350c561e7449380e504ee01cc2ea811f054a124c18782ed08ce1e443ab4157888a0f7c35f840b130e37e40a88f4c80c3011418c8060813f171c261809f02ea0dc4334860f0ac5055672381a11d0900861428020818b112427a81910d5a1f6c19380c4829f0a1402c8445070e2ec43ba84ab0dea1d240a740c5818a175a0a9cdf9029704f47a640e3850a037e222863f0c9e10bc1a380df0dde0eac0aa80e28293056c07241479c4e02ec7bb414584ba09220a0c63f0bf6426455f8aad028102ae0a280ab1619051675d8d2103d63aba00ec01d0331050609f8f051e0234ac1da8462827f17ec144808b1a5d04ce2208486825f381c06f8d0c824b18fc37790bd1c2502ee09284a080e711142eb4069841a02ec034402189ea0b94003848b0dde00842218072808307a402041278956049a094c7750701049e2fc8775075a05c41a68380824b1bc485e407b86ca0c4c03d41238b2240f2067c35f02c605fc05140a986be0322051c0a9019e028a064c0c90441046e21b833482230d0c46d8338821712ac012410982b235aa026c5f90d82405a011c023009a369a050c2f7014103e639a83ca81ef39147a588591a7903d6117820710cd03a60a080e881bb) (ReplayFast.packedGroup 6 0x154c1f586cb0ef600c41ea82c110360e7c39686630446089c0308f5a804f006403f804e803b018c514805d0ef60e8c16083df0a6a024a00cc07b002b006400a80210aa6036402690211c26411422087871ec9006600a80d9009e006400e8027007a1c3402c84411eee01144bb86ad024e366201ec027003a005406c80210aa60134027905d0e123daa013c01d002a00842a9804d00e6013a00ec019002a03640108553009a2f0c00e802708821e1c4a98f70804f00847b590550756014c0438d8700623a4a00ec015178600640108553009a386c4a98e228033005406c80210aa6013402780190be61c3439e80970079006681d801501b200842a9804d009e2f0c8158e07206632846528f5b008a0544250813d08921bc4382879d129a0a74152829f08b6118422e8019003a099474084ab010e094435687f9075e079c21e82e70c31007622d8027000e040c07f8169020a04b420c80e0803316fc14786330c36441c3308370802b007404a8019002a013c03a873d1c261ac47b240759ece0b141078e14803b013c010801d012a01d404cc73d157e1dcc0658aad15d901d600c8015209d00761ab85ba80330054027801900ea025400e80990e1a1cf43588f6a8133013c82e8f7706d241ca00ec075009e007438680ec803b025403a80190042005482e907300b211042c889770512366483383ad00ce256c75080430039025e09e8f56812b013c00a807f8246032c81d406782f62c04051814d015208740334075803200842a9804f002a17042dd835700fe01d4154873d03c2111c35887e5012a3de203ac0210b760d5c7bb807520e501fe01085bb06ae170400c8553009e005403f82a90e7a0784223813d0fca3d8404ac68b0bfe436c31181b504b101fe01085bb06ae3d7c821807585d601d43fc4019809e005400c80739c361c34713406f8bf6032c3b98abf155a387a01ece030e1a382a00cc04f002a03ac00c81ef019601bc6874019804216ec1ab8e0d1b9a382c17581e1100201d44f84015802a006481090450afe414200cc01500e6068400c9051071e3d9200cd021002b01cc01087d1009e006403f8015012a00f482a8f7106d241a204ac265095641541338e9a80ff006400a83ab051225445764015803201cc01087d1009e40ac81e80151eb60b4401e89770149006603980210fa2013c0d080191ee201fc8344019834201cc01085bd009e02540698977003235140f58f78812b068481e8f5b00ff1284175870502162dfa039c0210fa203ac0398e111c0217ec3b98abf155a383c037875102363422039c02101d61f44039807f1c0a15ec70c407f81d601fc1ea83cf07c2025a039c021012a00843e883d5079e0f8471480991c0a07ac039409981d6025e2c08e06812b03ac3e88e2300ff1514703407380de342a027c02100e6018c04a804f0ab21c0422680b100fe025c04c409f847a010c22084bb06e61ab204bc0970bf502667358d67047a12ec1f0821080ff37c42bd8df4809f01cc03f809500c637e47fd80ad12ee008404b872b0bf602c480985bf0cf203dc02284a10c6a013c2718b2b0eea1b5c5568108812f1dcc55f801b155a39ba04ac06307d6403c4688ffa80ff00842a985bd07ae01ca03dc737004101ce01080730fa201ec04b900700fe099425590191ce61c4c807407f804201ec0188073012e16fc3e8867900fe3fdc6f88fff1e8a201c022865c80f7401c01080730fa201ec7fd807f12ee0164807407fa03235bc07d900e80f7008403d807f027a02c42fd407f8b760d5c7a6407b9be201bc05e4073a00e00842a98073009a404c7fd83ab12a2403a018c553006101ce803901301620a247fd40719e9201647a2403d8b7a00f41108223048e09041778163051e18cc883824d06e100f62de8553046600f4054406f801a436a033c553051e082c0dd404f9cde39c41cb8d1680630034018403d851e18cc12c4027804e08bc3ef81bc806308140168027804e08cc07c4027804e0702016c209149900860e1802d0042003c11a83bd0a6e08842a38030804300b40318021009e36fc78e85691dee1b0428f83eb007a38e2027c02d00c60084786402d870600840168f02809b14ec26185c716ae21e41b88671012a05d4334860f0a1900b60108f1d004200b4026800d1dee0164004404d8042013421f851f07c2240c698404d80423bda016c021009a0034016404d80423ba4027804d0042070c04f8f0c809f008477b8d3103d63c82026cbc3012e3c447798d2d01161cf2016c9d7001100860e18021001e08d41de85370442151c01680319452092454681b8805b00841de806b11c6013401083bd046a209c2a8800f038600c4016804f209a40e42b485e11b2d013e0108235077a209c0e1800f0aa200c4016804d044208ec0a9404d80420ef40358235044208ec41382e50aa2003c02488e3009a110c027828504ee044427a8afd0b061d1c32686f300ce0522027d00701aa3fea026c021046a0ef441381c3001e1544110806b11c600c4016823b0ad240ac82a837d1b0d00c61b1825300f500b603584fb015e1d3a010c04f03860084016855100ba1c0403f82271c4a3a7c6cb823d0062017a016c021009e018c82d856920ca389481c805902f2266c4bb86db1d3e05646cb4021809e01c42a8805d00de110c016804d00421b040f085f90086)))) (q (q (ReplayFast.packedGroup 6 0x3b4a010c0151fbe1d5400a854714520082046d023203e3bc480e808d2049041e3e88fee820b2f1c2c340ff808e00c207cc0f51fdd03de7f7843f0181002e0058694811b002c04640f58016072a079c00b096903c6005813e81db002c51040cb8016032a075c00b03dd0396005833481c7002c0cb40e18016044a06fc00b08f50376005843481b7002c1a340d78016182a06ac00b08f1033600585808193002c32d40c5801621d2060c00b032502f600586428177002c33d40b78016167a059c00b0351000e00580028163002c32440af80160bfa055c00b052d02a600585a0814f002c2d240a5801615f2051c00b018102860058532813f002c1fc409b801616d204cc00b06c1025e0058342808b01140184095812a28cc5188567143d025604a8b290ad62be204ac56d1689024601380511f09023e21f846310262052040c00b04e50086010803080fb002c31f407b801617ea03bc00b042d01be0058698802325dc00840698016143a025c00b051100e600580dc806f002c74180391d1a018c74a85fb0ee62afc01b40399d06012c74a80690072399c00585fb0db2002c03b85fb21e601ba03bc01103f20a1a037c0591a3e0eb41c9845b09a900e60058015007101a60058ea500963a5474185070a3901861118889062206ea025c0d31d06012c4bb800b03de347a025c00b007300140788e74806f2ab471d40318016096a016c33b0289004e1de806c801700dc005806d00e607dc00986b705ee132415f8a95050e0202009c031001601b401b807303ee0d6c03f802d002600e415682870f6e076c0eb82650a8e12fc25b87fb009614d4026c3df0099012e240810310d6001c31681be807300c4005806d006e01cc1b18353005a004c0078235104e21fc06680768063002c036803700e607dc043400b8062002c7ef40318062002c76c4031807200dc0058030807300dc0058059088205e401380050eaa02846f686351e7d00de091804b00162c9401b8817005a01f401c808e8097002c592806d0162048c03080390096003c0598a1280c300dc40b802d022a2bb41d685df0882285a01bc02d006e01b4091806100fa011c02287a301d624c41de406180c22bb40318a1280c300dc03680b1005a048c02c8a49142e03ac220804502f201f424787a3007315dc5094037964a002e0168037112e00e40308063002a002c5094061802a002c576802d006e225c55f877302462ab450b4039802a002c0458122806f005424e402d805a00dc03683bd035a00e2016c02d006f00dc048402d805a00fc01c800d83f206b4149800d037e029c1678053848a075a016c037005a0254592803903f206b427f800d052644bc053873108560be201bc01500a6001401b8061008e00b4576830d142e25ac058406180d200b43d1403780d200b43d1859100f600dc01680f301d500de04a805300d216440168063022e01b40028317044e01bc069804700c213bc1ea828107a2402c2558047049e054401b87050f8902560368091805a2c92029c59100d2014c016802b1ef1014e0488069005a012c03d805311c502460348090806f0f240e48036812300b40918f79011f00ac57686bb142d01ee0168d9a80a700b4029805915d901a60168591203600e42c8806900f6001403780d10502238c0bd8b01109e0b9413b87412162069c113822106be043430a829d088d01ee036802d00f501a62c8806d005a01a403dc0271f1d01a62c8802d203600e4016806911c6014c02c80f315d901a60168591000a03ac7bc80450e860e44148906900d241c2037c02d142d014e0168122807304dc016c05300da014c039836300fe023c03d8d87001a01bc0d6802d05f615dc01c408f80a601cc0d881ad0eaa35ea03dc05300e607dc03d8087848a092a03dc05300de35ec02c80a100a601cc03781f71a3a34c46a2844102f20ab426887b71b0501ce1a9807280a701d40298d6300f601fe1c1811e80f73fa47ef805912ed01d600a800a80e70d9c178842480df06b414983bd014d00e604781f9001a0a5405382d9059e2cd45ae8039077e026c24b810080d31f4483940538016013e0138004809b0f4404883ce805f01140174027804e06740368fd4808339a40218dee807b01741f5877b0d96206c2558b4f073d009e0ce806d004e16d41408ed8804f06740368fd5033a01b40138b25006312f47f44027833a01b47ef819d00da195c76c40218042390c0218dc8804301140d2401d925a29f200cc005002b00841bd8031002a006401087371e3e0aa46df81991c720a4400e8139008a3ad200cc015004e006401080311b7e3c0c78f870d1e1a16ec1ab8eb50d621cf2018c0151dd1009e00c80150042009c0348f031e2a0eac01e803101b238e40438eb4807b285c1444027802a00842f980190b961f447818d311e2a0eb40f482fd0e561ef434f819b0aea166c083878d121d006677b801580320054031804f0042009c04e8977007a01342df844d0cf2014c39e82910d6235140208f7080a73ddc82e8d9905c2419a026c03d002a013c013809d12ee00640318021003a0264750905d013e366201ec015009e009c04e89770032018c010803d089a388c7138e1b1a1a0aa4099403d809e00540318019004e03ac03740278032005402780211c0e009c2df8679007a008c148903a807b16fc33c844d00c6) (ReplayFast.packedGroup 6 0xe00180090016018c0078090805f057c015400f801e000c004800b00f6018c7f28d6301163f7a003c007005d00c6003814c8003001c000402d800e0952014c0070241008600381b2802f001c08c4013800e0eca008c0071601003e0038976801b001c081400b80063fa4004c00b00da0d4c2b7800900c200f400b4009801e002c0098009001a00440158e8b00f6393c07e8dac801b01b4041802b008d002682a806d06a615bc007800b00260034010801700123a4c6c3805b20890026003806d03ee00240e98949048a1cc409881d70a9606d435b82e504b20a741e18455014a0cbc04a402180da011c7498011800e01b41a9803a801f01b40318577005a011c749400b801e01b2001c00b082e00fc001800f8a8e00840078016800700cc20b803f0026003400180170131000e20b803f0066000c0188029002607dc0438010806300a4001880d1d0100a620b803f0026000c0198083008e099400b84ab03ee0a1c0148030807b07dc2ad81048053010c70087131c1500461328e850956038c73d4003882e00fc01480170c7a001c0148417007e004c01980d9007a099425c804d0a6a11442558011002e07dc14382ad141e076c049807b0ee62afc55680030e32239c0758d32807b105c01f8029002e07dc122873103ae0b9414e807b014a0192014c007082e00fc1a98029007700244a48245035608cc215876703ad00a60148225082e00fc0108013008e00cc03f826500e612dc33386630956013429a80bb08a2200c74f4029800e105c01f802100260034019807f04ca12dc29f84bf0ff6013429a80288067105c01f85610aee00cc08b80471d0201ec1ff8e38805b00b400b40338aee105c01f802d002e011c727402d8ac2003e1b182ad03e9002e7ea802d0016013c0ce800f1fc900b6027819d07aa0f3c1f0800f1fbe00b47f680cd1fc900b60278551077a0f547ef819d001e0f4425583cf07c23f9486c802d1cca00ec0198d051bde0eb43e8893b1fdd00ce0218797020e3fc2005cfdf007600cc016800a8077001c4bb804e80673994019803b009603dc3e88deb1ac2010c09d403b809e0ef41bd855100423fbc0a7843f1dae03946924033809e00cc1de837b0aa200847f7814f01e100ce0518041033e3592016c007009e15441de89771fbe00b43e8806700660f5401d803d021e34ec07d8ea8807b36d407d8d0480773d046f78d651dba18d41d68441025100ce1e783d107c212ac86c8f411bde3b7431a83a8805b3fbc07a8fde804f001c471401f80da0e12007c0071fbe003c0028977149201dc01e400f800a003c11a8227000e25dc7328d63003e010c02f85f907aa1e4c1e882611db1007e0448db4801f00140078221044600b41728e6501f2154c00f81bb088209ec3028fd4803f154c0dd8ed11b6a09ec00f400f800a003c110822306f614dc0168a990491008e01a886f09cd005e34d82ef06cd002e0258fec800f008c00a800b01a2034c0038f491d62035c79740078046005400580d3000e28244f489ef04ea0a040479030800f002c4eb80ad0046005400580d3000e005c8018f95007201ec03e8081016e2714858857920f202e44ba8d6b05fa403405f83a702da00ec1c6836f01ce0fb41ba4017815a008c00a800b01a6035c00b40238016008c0698fe8801701640688f5b00b2002c0138ffb0066005400280d7016e38c2019c0d300ea005400280d107d628a436583a300ba03bc06388a1073e2024284862507720d54061803302020a7403c8ae5013e20bc81a8ef907ee40fa01bc3eb00aa1b2a013c02300b23f7a005c00b004e1d74028800b006e008c03583bd008a37b2005c75d002a0144005805901ae3bda005c2750eba00dc02c90011dc212bc059800b1ffa3fe43e880a31ffd00de3ae8037002a0014051803701a2014c0bb89e30136002c14187990fa23ada029c05901ae27ea01bc8230047008c06880d3006e01c40298ff71fea01ec2bb811d0171014e01180d3006e01640569002806f014c02c80d300ae00dc0758d86806f034c01b803e80af014c02c80d3013a4112029c02301a600fc068804700a615dc740405380d6004c069803f01a2011c01b800700ae39ec04c880d126a0232011c38901a600fc01b800700ae03440358047002602640fb8935055a014c0114099807e0d4c039807f048a2c3c067403780d600dc006408f81320c1a01bc1f916d500660058018804700dc018807b004603a43b9808e81131104076407986220d02030c353004207ec2b780610ab607ec2c38825178e0d9a023c021077a00c4023807880ff09940be8055879e202426f8088804301ac010893100aa2924011803080b70f8c0624055804206b4498855100d6152402a807f00b63a6c06e80ff1a8501fe010805500c624c47b280ff1d15015603f805500fe03d44e6407f804224c42a9807f1d3e02a47ba9017091e295478e40a98aa6416a03fc1ad0aa603d46c383b50ad2036a010c02100fe00547f2407f819202a403f80150aa60eac03d883b0da10326054807f002a154c7f7855101ea3f9a054c0150aa23fb4010807f002a3f9402dc06b0a920eac03d80df21e6016c368407f802a3cf42a98fef019201fc7f18fd305d602a476940c98aa2008400a8fd900f643cc7ee80c91656154c7f7806b1fb625dc6af83b111960f841e984ab13fa)) (q (ReplayFast.packedGroup 5 0x297c5c984c506ae0f841f383d5000201f404080972162426483f907915660e5446586a108b60e9c2f18017086e108c24f83df070e0a34024802c8013000c00a8051000e01f405780d721322cac8078aad1ff5001e007800b0012000c00a8005001a001c77387d11dc2218c037400780060034007800b001200540028275016202bc03d80690e06429459580131e3634bc0138dbd000e006c7598e3701de004478040138fa2004c0508ef8802702bc59590a500fa42c4001806900f609d400a80f300de026c7928d33004e0074003801b1d6e3a7c02e82cd00231bb420780bc801b003c0058003002a0014014800304ea02c403e80af01021c0c85890a5165641e43508011004a003469a8eb91dda009c0038dc2801b0044001808120fe02bc3f08b2b0162431c006855900ba08441f08023006a12bc11e8e2a801b0034257880f0c3a27c2008c003010241e405787e101622b5404b801300223bbc3868b410031004e03d8003002a34d40138dc3003638f402e801f1e0e116c3764011800600440f08d268023000c0088013055238bc11e84ad006a1a4477140138962432c32984831c650046013817b002200c417284e70956004c1e8402980060054002827500123c6c78c8ee7015e020415490a520f22c24865865305d638dc22d801f1d65003675c8eaf08ca12c41ca829d07c20f4c45088090a120032012c00304ea3aec0018275010241e403e90b10d4234dc0138dc5016e00e400cce3f00ba3c22007c00b0012000c00a80051e16003c3e88003002a3b9442d809a801f002c0018015000a000c7888ee5055209d4789801501aa07fc3298d2d1c6a116c0138dbb003e1c24758400b800600540028275001600640078eee80330064012800b1dd61f44776400f8032002c00780011dd5003e0078417001212ac0148003002a001400c800904ea00ca014c00300f60bf405590c7004614541f0838b079e194c22f83d505461e94060400f9dc2002e00c800b0012000c0078ef51df200043e884c51df63ab43848028801f000c00a800504ea002400c800f1e363c943e880cb1e4d003e0018015000a09d40048019006601ec17e800f004b000c00a800504ea002400c8033001634bc013802f1b7a00e4759400f80060054002827500120064019803b001e17143e880250aae12ac23e80e103423ada007c003002a001413a8009003200cc005800f1a6a009c01c8dc280770e9c0409079015e1f840558ad50d160aa41a286530b5a0e2c053403380c63c047848f0500021f4425584c502563c1a00cc003002a001403e90b101e63ba2007c02f1d71002e0018015000a01a400140098032) (q (ReplayFast.packedGroup 2 0x1ec031900f155a39ac00d80208017001c001801501ae0012004c0010006001c00a8005000601d4004806307d61dec36580d700fa020485890790d4235bc0138037016a0212004c0d7200d00060008003002a0144003807d010201ec06b90b120f21a840a58df9004e35ba000c003002a0144004802b09f6) (ReplayFast.packedGroup 1 0x2c0008009000a000c0578b2b00fa42647368007016e3d1c7fa802b155a400a002c00b0012001c0018015000a01f4858808120f21a840578b2b2132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34911 : (runProg 6 (evenMask 217) (s34911,get4 s34911 0) p34911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h54 h55 h57 h67 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s34911 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3872,(R (R Z7696 u89 89) u98 98),(R u1 Z13 1)⟩,⟨Z1024,Z5336,Z1024,Z1024⟩,⟨(R u48 Z2050 48),(R Z6210 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6992 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z299,Z4509,Z299,Z299⟩,⟨Z1315,Z5581,Z1315,Z1315⟩,⟨Z2236,(R Z6508 u89 89),Z2236,Z2236⟩,⟨Z3190,(R (R (R Z7132 u54 54) u98 98) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4924,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1522 32),Z5783,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),Z6713,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3441,(R Z7259 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u75 Z768 75),Z5146,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1734 u2 2),Z6024,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2673,(R Z6847 u98 98),Z2673,Z2673⟩,⟨Z3651,(R Z7490 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3989,(R (R (R Z7736 u54 54) u98 98) u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5376,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6308 u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3051,Z7021,Z3051,Z3051⟩⟩,⟨⟨Z346,Z4757,Z346,Z346⟩,⟨Z1364,Z5661,Z1364,Z1364⟩,⟨(R u112 Z2281 112),(R (R (R Z6549 u54 54) u98 98) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7165 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z627,Z5001,Z627,Z627⟩,⟨(R u96 Z1560 96),Z5833,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),(R Z6749 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,(R (R (R Z7286 u54 54) u74 74) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z905 u50 50),Z5191,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6076,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u55 Z2803 55),Z6887,(R u55 Z2803 55),(R u55 Z2803 55)⟩,⟨Z3758,(R Z7525 u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4137,(R Z7767 u98 98),(R Z192 u67 67)⟩,⟨(R u85 Z1177 85),Z5414,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2145,(R Z6362 u98 98),Z2145,Z2145⟩,⟨Z3103,Z7068,Z3103,Z3103⟩⟩,⟨⟨Z382,Z4828,Z382,Z382⟩,⟨(R u32 Z1419 32),Z5706,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u101 Z2336 101),(R (R Z6584 u54 54) u118 118),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3325,(R (R Z7205 u74 74) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z660,Z5063,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5864,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2500 49),Z6784,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3553,Z7421,Z3553,Z3553⟩⟩,⟨⟨(R Z934 u81 81),Z5240,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1866 u98 98),Z6118,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2927 113),(R Z6914 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3820,(R (R Z7552 u54 54) u118 118),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4291,Z7830,(R Z272 u2 2)⟩,⟨(R u96 Z1236 96),Z5526,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2200,(R Z6410 u98 98),Z2200,Z2200⟩,⟨Z3134,Z7093,Z3134,Z3134⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4888,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5746,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2377 112),Z6664,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R Z719 u74 74),Z5104,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1647 96),Z5974,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R Z7452 u98 98),Z3615,Z3615⟩⟩,⟨⟨Z991,Z5286,Z991,Z991⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨Z2989,(R (R Z6954 u54 54) u118 118),Z2989,Z2989⟩,⟨Z3855,(R Z7594 u98 98),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3877,(R Z7702 u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1029,Z5345,Z1029,Z1029⟩,⟨(R u112 Z2065 112),(R (R (R Z6215 u54 54) u74 74) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,(R Z6998 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z304,Z4589,Z304,Z304⟩,⟨Z1328,Z5610,Z1328,Z1328⟩,⟨(R u48 Z2249 48),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,Z7139,Z3211,Z3211⟩⟩,⟨⟨(R Z590 u11 11),Z4932,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1532 32),Z5788,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2431 112),Z6722,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,(R Z7264 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5152,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R Z6034 u74 74),Z1765,Z1765⟩,⟨Z2677,Z6866,Z2677,Z2677⟩,⟨Z3697,Z7495,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z180,Z4009,(R Z7748 u98 98),Z180⟩,⟨(R (R Z1117 u21 21) u54 54),Z5393,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z2122,Z6322,Z2122,Z2122⟩,⟨Z3075,(R (R Z7030 u54 54) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4767,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1375,Z5679,Z1375,Z1375⟩,⟨Z2292,(R Z6557 u98 98),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7189 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z638,Z5013,Z638,Z638⟩,⟨(R u32 Z1574 32),Z5847,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2475 112),(R (R Z6754 u74 74) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3503,Z7398,Z3503,Z3503⟩⟩,⟨⟨Z920,Z5198,Z920,Z920⟩,⟨Z1819,(R (R Z6082 u54 54) u118 118),Z1819,Z1819⟩,⟨(R u55 (R Z2812 u51 51) 55),Z6894,(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩,⟨Z3763,(R Z7530 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z247,Z4173,Z7781,Z247⟩,⟨(R Z1199 u119 119),Z5453,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2162,(R (R Z6381 u54 54) u118 118),Z2162,Z2162⟩,⟨Z3108,Z7073,Z3108,Z3108⟩⟩,⟨⟨Z400,Z4854,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5714,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2341 101),Z6598,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3331,(R (R (R Z7210 u54 54) u74 74) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z668 u69 69),Z5069,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),Z5869,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2508 113),Z6792,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3561,(R Z7437 u89 89),Z3561,Z3561⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5258,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1870 u98 98),(R Z6130 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2942 u89 89),Z6933,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3824,(R (R Z7559 u54 54) u118 118),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z287,Z4353,(R (R Z7836 u54 54) u118 118),Z287⟩,⟨(R u96 Z1244 96),Z5541,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2217,Z6424,Z2217,Z2217⟩,⟨(R Z3152 u117 117),Z7105,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u75 Z541 75),Z4903,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1478,Z5752,Z1478,Z1478⟩,⟨(R u112 Z2387 112),(R (R Z6678 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z724,Z5120,Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z5990 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2646,(R Z6830 u89 89),Z2646,Z2646⟩,⟨Z3619,Z7460,Z3619,Z3619⟩⟩,⟨⟨Z999,Z5293,Z999,Z999⟩,⟨(R u101 Z2014 101),(R Z6182 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2994,(R Z6961 u98 98),Z2994,Z2994⟩,⟨Z3859,(R (R Z7613 u54 54) u118 118),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3881,(R Z7715 u89 89),(R (R Z87 u74 74) u98 98)⟩,⟨Z1036,Z5362,Z1036,Z1036⟩,⟨(R u112 Z2073 112),(R Z6224 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3043,Z7003,Z3043,Z3043⟩⟩,⟨⟨Z320,Z4729,Z320,Z320⟩,⟨(R (R Z1354 u74 74) u89 89),Z5634,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6532 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u55 Z3228 55),Z7152,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u75 Z601 75),Z4942,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1546 96),Z5814,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),(R Z6731 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3456,(R Z7276 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5174,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6050,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6871,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3704,(R (R Z7512 u89 89) u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z184,Z4025,(R Z7753 u98 98),Z184⟩,⟨(R u85 Z1124 85),Z5399,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2133 u97 97),(R (R Z6332 u54 54) u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3081,(R (R Z7043 u74 74) u98 98),Z3081,Z3081⟩⟩,⟨⟨Z357,Z4777,Z357,Z357⟩,⟨(R u75 Z1396 75),Z5690,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2319 u37 37),(R Z6564 u98 98),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3317,(R Z7195 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z643 u9 9),Z5028,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5852,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3509,Z7405,Z3509,Z3509⟩⟩,⟨⟨Z924,Z5217,Z924,Z924⟩,⟨Z1828,Z6096,Z1828,Z1828⟩,⟨(R u55 Z2847 55),Z6899,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3769,Z7536,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z257,Z4211,(R (R Z7790 u54 54) u118 118),Z257⟩,⟨(R u32 Z1215 32),Z5503,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6392,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3115,Z7079,Z3115,Z3115⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4863,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1444 96),Z5733,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),(R (R Z6636 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R (R Z7216 u74 74) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z676,Z5075,Z676,Z676⟩,⟨(R u32 Z1628 32),(R Z5887 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2552 113),Z6799,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,(R Z7442 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z969,Z5263,Z969,Z969⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6142,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2962,Z6939,Z2962,Z2962⟩,⟨Z3829,Z7566,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z291,Z4397,(R (R Z7847 u54 54) u118 118),Z291⟩,⟨Z1255,Z5560,Z1255,Z1255⟩,⟨(R u75 Z2224 75),Z6440,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3156 u117 117),(R Z7122 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u75 Z548 75),Z4911,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u85 Z1501 85),Z5766,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2401,(R (R Z6685 u54 54) u118 118),Z2401,Z2401⟩,⟨Z3417,(R (R Z7248 u74 74) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R Z745 u11 11),Z5131,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1655 96),Z6002,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6836 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3637,(R (R Z7474 u54 54) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z1014,Z5305,Z1014,Z1014⟩,⟨(R Z2028 u119 119),(R (R Z6193 u74 74) u98 98),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2998,(R (R Z6982 u89 89) u98 98),Z2998,Z2998⟩,⟨Z3863,(R (R Z7625 u54 54) u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3977,(R (R (R Z7725 u54 54) u89 89) u118 118),Z160⟩,⟨Z1040,Z5369,Z1040,Z1040⟩,⟨Z2084,Z6294,Z2084,Z2084⟩,⟨Z3047,Z7016,Z3047,Z3047⟩⟩,⟨⟨(R Z326 u3 3),Z4741,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5641,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6542 u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3260,Z7157,Z3260,Z3260⟩⟩,⟨⟨Z620,Z4972,Z620,Z620⟩,⟨(R u96 Z1556 96),Z5825,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),Z6739,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R Z7281 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5184,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1797,(R Z6062 u98 98),Z1797,Z1797⟩,⟨(R u55 Z2796 55),(R (R Z6876 u54 54) u118 118),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3716,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4059,(R (R (R Z7760 u54 54) u98 98) u118 118),(R Z188 u67 67)⟩,⟨(R Z1147 u118 118),Z5405,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2138,Z6348,Z2138,Z2138⟩,⟨Z3094,(R (R (R Z7048 u54 54) u74 74) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z377,Z4792,Z377,Z377⟩,⟨(R u75 Z1406 75),Z5701,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u101 Z2330 101),Z6580,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3321,(R Z7200 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z650,Z5058,Z650,Z650⟩,⟨(R u96 Z1599 96),Z5859,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2483 112),Z6779,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3528,Z7410,Z3528,Z3528⟩⟩,⟨⟨(R Z930 u81 81),Z5230,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1853,(R Z6102 u74 74),Z1853,Z1853⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6907 u74 74) u98 98),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3793,(R (R Z7547 u54 54) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z267,Z4235,Z7821,Z267⟩,⟨(R u32 Z1221 32),Z5511,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6405 u89 89),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3125,Z7088,Z3125,Z3125⟩⟩,⟨⟨Z472,Z4875,Z472,Z472⟩,⟨(R u96 Z1451 96),Z5742,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2363 48),Z6648,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3357,(R (R (R Z7222 u54 54) u74 74) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z693,Z5083,Z693,Z693⟩,⟨(R u96 Z1643 96),Z5958,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2604 113),Z6804,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3595,(R Z7447 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5267,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z6152 u54 54) u118 118),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2978,(R Z6949 u98 98),Z2978,Z2978⟩,⟨Z3848,(R Z7588 u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4413,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5565,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2229,(R (R Z6496 u89 89) u98 98),Z2229,Z2229⟩,⟨(R Z3180 u54 54),(R Z7127 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u75 Z557 75),Z4917,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1515 u89 89),Z5771,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2406 48),Z6704,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R (R Z7254 u74 74) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R Z749 u11 11),Z5141,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6010 u54 54) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,(R Z6842 u98 98),Z2668,Z2668⟩,⟨Z3644,(R (R Z7482 u54 54) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z1018,Z5330,Z1018,Z1018⟩,⟨(R u48 Z2044 48),(R Z6200 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R (R (R Z6987 u54 54) u89 89) u118 118),Z3009,Z3009⟩,⟨Z3868,(R (R Z7691 u89 89) u98 98),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R Z7698 u89 89),(R u1 Z14 1)⟩,⟨Z1025,Z5337,Z1025,Z1025⟩,⟨(R u112 Z2058 112),(R Z6212 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6994 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z300,Z4511,Z300,Z300⟩,⟨Z1316,Z5584,Z1316,Z1316⟩,⟨Z2242,(R Z6510 u89 89),Z2242,Z2242⟩,⟨Z3191,(R Z7134 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4926,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1523 32),Z5784,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),Z6717,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3445,(R (R (R Z7260 u54 54) u74 74) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z774,Z5147,Z774,Z774⟩,⟨(R (R Z1735 u2 2) u50 50),Z6026,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2674,(R (R Z6851 u54 54) u118 118),Z2674,Z2674⟩,⟨Z3672,(R Z7491 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3993,(R Z7738 u98 98),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5381,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2110,(R Z6310 u98 98),Z2110,Z2110⟩,⟨Z3052,(R (R Z7022 u54 54) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4758,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1369,Z5668,Z1369,Z1369⟩,⟨(R u112 Z2285 112),(R (R (R Z6550 u54 54) u98 98) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7166 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z628,Z5002,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5835,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2472 112),(R Z6750 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,(R Z7290 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5192,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6078,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u55 Z2807 55),Z6888,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3759,(R (R (R Z7526 u54 54) u98 98) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4141,(R Z7768 u98 98),(R u1 Z195 1)⟩,⟨(R u85 Z1185 85),Z5416,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2146,Z6366,Z2146,Z2146⟩,⟨Z3104,Z7069,Z3104,Z3104⟩⟩,⟨⟨Z385,Z4831,Z385,Z385⟩,⟨(R u32 Z1420 32),Z5707,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2338 101),Z6590,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3326,(R Z7206 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z663,Z5066,Z663,Z663⟩,⟨(R u96 Z1604 96),Z5865,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2501 49),Z6787,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3555,Z7422,Z3555,Z3555⟩⟩,⟨⟨Z936,Z5242,Z936,Z936⟩,⟨(R Z1867 u98 98),Z6120,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2930 113),(R Z6915 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3821,Z7555,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z284,Z4297,Z7831,Z284⟩,⟨(R u96 Z1238 96),Z5529,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2201,Z6414,Z2201,Z2201⟩,⟨Z3141,Z7094,Z3141,Z3141⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4900,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1463,Z5747,Z1463,Z1463⟩,⟨(R u112 Z2378 112),Z6668,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,(R (R Z7239 u74 74) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z720 u74 74),Z5105,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),Z5978,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2626 u119 119),(R (R Z6813 u54 54) u118 118),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3616,Z7455,Z3616,Z3616⟩⟩,⟨⟨Z992,Z5288,Z992,Z992⟩,⟨(R u55 Z1996 55),(R Z6174 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2990,Z6957,Z2990,Z2990⟩,⟨Z3856,(R Z7596 u98 98),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3878,(R Z7704 u89 89),(R u65 Z62 65)⟩,⟨Z1030,Z5353,Z1030,Z1030⟩,⟨(R u112 Z2067 112),(R (R (R Z6216 u54 54) u74 74) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3037,(R Z6999 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z308,Z4705,Z308,Z308⟩,⟨Z1329,Z5618,Z1329,Z1329⟩,⟨(R u48 Z2254 48),(R Z6524 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u55 Z3222 55),(R (R Z7140 u54 54) u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z591,Z4934,Z591,Z591⟩,⟨(R u32 Z1533 32),Z5801,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2432 112),Z6725,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,(R Z7272 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5156,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6042,Z1770,Z1770⟩,⟨Z2678,Z6867,Z2678,Z2678⟩,⟨Z3699,(R (R Z7496 u54 54) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z181,Z4011,(R (R (R Z7749 u54 54) u98 98) u118 118),Z181⟩,⟨(R (R Z1119 u21 21) u54 54),Z5394,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2128,Z6324,Z2128,Z2128⟩,⟨Z3077,(R Z7038 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z353,Z4773,Z353,Z353⟩,⟨(R Z1385 u11 11),Z5681,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2295,(R Z6558 u98 98),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7191 u74 74) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z639 u9 9),Z5014,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1575 32),Z5848,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),(R Z6755 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,(R Z7400 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z921,Z5201,Z921,Z921⟩,⟨Z1821,(R (R Z6084 u54 54) u118 118),Z1821,Z1821⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6895,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,⟨Z3764,Z7532,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z249,Z4181,(R (R Z7782 u54 54) u118 118),Z249⟩,⟨(R u32 Z1209 32),Z5459,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2165,(R (R Z6382 u54 54) u118 118),Z2165,Z2165⟩,⟨Z3109,Z7075,Z3109,Z3109⟩⟩,⟨⟨Z403,Z4858,Z403,Z403⟩,⟨(R u32 Z1431 32),Z5726,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨Z3333,(R Z7212 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z669 u69 69),Z5070,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1608 96),Z5870,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2512 113),Z6793,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,(R Z7438 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5259,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u101 Z1899 101),(R Z6132 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2946,(R Z6935 u89 89),Z2946,Z2946⟩,⟨Z3825,(R (R Z7560 u54 54) u118 118),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z288,Z4369,Z7840,Z288⟩,⟨(R u96 Z1245 96),Z5543,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2218,Z6428,Z2218,Z2218⟩,⟨(R Z3153 u117 117),(R (R Z7118 u89 89) u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u75 Z542 75),Z4904,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1485,Z5760,Z1485,Z1485⟩,⟨(R u112 Z2388 112),(R (R Z6680 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R (R Z7245 u74 74) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z738,Z5122,Z738,Z738⟩,⟨(R u96 Z1652 96),(R Z5992 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2647,(R Z6832 u89 89),Z2647,Z2647⟩,⟨Z3620,(R (R Z7469 u54 54) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z1001,Z5298,Z1001,Z1001⟩,⟨(R u101 Z2016 101),(R Z6184 u74 74),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2995,Z6965,Z2995,Z2995⟩,⟨Z3860,Z7615,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3885,(R (R (R Z7718 u54 54) u89 89) u118 118),Z141⟩,⟨Z1037,Z5363,Z1037,Z1037⟩,⟨(R u112 Z2074 112),(R Z6226 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,(R (R Z7004 u54 54) u118 118),Z3044,Z3044⟩⟩,⟨⟨(R Z321 u3 3),Z4733,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1355 u89 89),Z5635,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2261 48),(R Z6534 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R (R Z7153 u54 54) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z611,Z4945,Z611,Z611⟩,⟨(R u96 Z1547 96),Z5815,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2436 112),Z6733,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,(R Z7277 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5177,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6052,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u55 Z2789 55),Z6872,(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3706,(R Z7513 u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z185,Z4033,(R (R (R Z7754 u54 54) u98 98) u118 118),Z185⟩,⟨(R u85 Z1126 85),Z5400,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2134 u97 97),Z6338,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3082,(R Z7044 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z359,Z4778,Z359,Z359⟩,⟨(R u75 Z1403 75),Z5692,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u101 Z2326 101),Z6574,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3318,(R Z7196 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R Z644 u9 9),Z5041,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5855,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2480 112),(R Z6761 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R (R Z7406 u54 54) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z925,Z5225,Z925,Z925⟩,⟨Z1833,Z6098,Z1833,Z1833⟩,⟨(R Z2866 u54 54),(R Z6902 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3771,Z7537,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z261,Z4213,Z7796,Z261⟩,⟨(R u32 Z1216 32),Z5505,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2185 u74 74),Z6396,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3119,Z7082,Z3119,Z3119⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4865,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1445 96),Z5737,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2360 48),Z6641,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R (R Z7217 u74 74) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z677,Z5077,Z677,Z677⟩,⟨(R u32 Z1629 32),(R (R Z5934 u54 54) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3579,(R Z7443 u89 89),Z3579,Z3579⟩⟩,⟨⟨Z971,Z5264,Z971,Z971⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6144,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2965,(R (R Z6941 u54 54) u118 118),Z2965,Z2965⟩,⟨Z3830,(R (R Z7578 u89 89) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z292,Z4401,(R (R Z7848 u54 54) u118 118),Z292⟩,⟨(R Z1275 u9 9),Z5562,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u75 Z2225 75),Z6444,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3157 u117 117),(R (R (R Z7123 u54 54) u89 89) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u75 Z550 75),Z4913,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u85 Z1506 85),Z5767,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2402 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,(R (R Z7250 u74 74) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R Z746 u11 11),Z5132,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1656 96),Z6006,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6837 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3639,Z7478,Z3639,Z3639⟩⟩,⟨⟨Z1015,Z5306,Z1015,Z1015⟩,⟨(R u48 Z2038 48),(R (R Z6194 u74 74) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R Z6983 u89 89),Z2999,Z2999⟩,⟨Z3864,(R (R Z7626 u54 54) u118 118),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3981,(R (R (R Z7726 u54 54) u89 89) u118 118),Z161⟩,⟨Z1041,Z5370,Z1041,Z1041⟩,⟨(R Z2105 u9 9),Z6298,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3048,(R (R Z7017 u54 54) u118 118),Z3048,Z3048⟩⟩,⟨⟨Z334,Z4746,Z334,Z334⟩,⟨(R Z1359 u74 74),Z5649,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2275 112),(R Z6544 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3261 u119 119),(R (R Z7158 u54 54) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z621,Z4981,Z621,Z621⟩,⟨(R u96 Z1557 96),Z5826,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),Z6742,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R Z7282 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5185,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,(R Z6064 u98 98),Z1799,Z1799⟩,⟨(R u55 Z2797 55),(R (R Z6877 u54 54) u118 118),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3719,(R Z7521 u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4083,(R (R (R Z7761 u54 54) u98 98) u118 118),(R Z189 u67 67)⟩,⟨Z1148,Z5407,Z1148,Z1148⟩,⟨Z2141,Z6350,Z2141,Z2141⟩,⟨Z3098,(R Z7050 u74 74),Z3098,Z3098⟩⟩,⟨⟨Z378,Z4812,Z378,Z378⟩,⟨(R Z1408 u89 89),Z5702,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u101 Z2332 101),(R (R Z6581 u54 54) u118 118),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3322,(R Z7201 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z651,Z5060,Z651,Z651⟩,⟨(R u96 Z1600 96),Z5860,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2484 112),Z6780,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3530,(R Z7412 u89 89),Z3530,Z3530⟩⟩,⟨⟨(R Z931 u81 81),Z5231,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1854,(R Z6104 u74 74),Z1854,Z1854⟩,⟨(R Z2892 u118 118),(R Z6910 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3794,Z7549,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4237,(R (R Z7824 u54 54) u118 118),(R Z268 u2 2)⟩,⟨(R u96 Z1229 96),Z5513,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,(R Z6406 u89 89),Z2189,Z2189⟩,⟨(R Z3126 u57 57),Z7089,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z475,Z4877,Z475,Z475⟩,⟨(R u96 Z1452 96),Z5743,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),Z6650,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3359,(R Z7224 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z695,Z5087,Z695,Z695⟩,⟨(R u96 Z1644 96),(R Z5962 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2605 113),Z6805,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3596,(R (R (R Z7448 u54 54) u98 98) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5269,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u101 Z1954 101),Z6158,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2984,Z6950,Z2984,Z2984⟩,⟨Z3849,(R Z7590 u98 98),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4417,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z5573,Z1307,Z1307⟩,⟨(R u75 Z2230 75),(R Z6498 u89 89),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3181,(R Z7128 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4920,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨Z1519,Z5775,Z1519,Z1519⟩,⟨(R u48 Z2407 48),Z6708,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R (R Z7255 u74 74) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u75 Z761 75),Z5143,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6012 u54 54) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2670,(R (R (R Z6843 u54 54) u98 98) u118 118),Z2670,Z2670⟩,⟨Z3645,Z7486,Z3645,Z3645⟩⟩,⟨⟨Z1019,Z5332,Z1019,Z1019⟩,⟨(R u48 Z2045 48),(R Z6205 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R Z6989 u89 89),Z3018,Z3018⟩,⟨Z3869,(R (R (R (R Z7692 u54 54) u89 89) u98 98) u118 118),Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3874,(R Z7699 u89 89),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1027,Z5339,Z1027,Z1027⟩,⟨(R u112 Z2061 112),(R (R (R Z6213 u54 54) u74 74) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,(R Z6995 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z302,Z4573,Z302,Z302⟩,⟨Z1317,Z5585,Z1317,Z1317⟩,⟨(R u48 Z2247 48),(R Z6512 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3208 u118 118),(R Z7135 u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z565,Z4927,Z565,Z565⟩,⟨(R u32 Z1530 32),Z5785,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2429 112),Z6718,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3446,(R Z7262 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z777,Z5148,Z777,Z777⟩,⟨(R (R Z1736 u2 2) u50 50),Z6030,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2675,Z6863,Z2675,Z2675⟩,⟨Z3675,Z7492,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z178,Z3997,(R Z7739 u98 98),Z178⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5389,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2112,Z6314,Z2112,Z2112⟩,⟨Z3054,(R (R Z7028 u54 54) u118 118),Z3054,Z3054⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4761,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1371,Z5669,Z1371,Z1371⟩,⟨(R u112 Z2286 112),(R (R (R Z6551 u54 54) u98 98) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7170,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z632,Z5007,Z632,Z632⟩,⟨Z1572,Z5836,Z1572,Z1572⟩,⟨(R u112 Z2473 112),(R Z6751 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,(R Z7291 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5194,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6080,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z6890 u89 89),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,⟨Z3760,(R Z7528 u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4149,(R (R Z7777 u54 54) u118 118),(R u1 Z199 1)⟩,⟨(R u85 Z1186 85),Z5417,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2156,Z6368,Z2156,Z2156⟩,⟨Z3105,(R Z7071 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z391,Z4839,Z391,Z391⟩,⟨(R u32 Z1425 32),Z5712,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2339 101),Z6592,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3327,(R Z7208 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R Z665 u69 69),Z5067,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1605 96),Z5866,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6788 u54 54) u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3559,(R (R Z7434 u89 89) u98 98),Z3559,Z3559⟩⟩,⟨⟨Z941,Z5247,Z941,Z941⟩,⟨(R Z1868 u98 98),(R Z6126 u89 89),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2933 113),(R Z6916 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3822,Z7556,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z285,Z4299,(R (R Z7834 u54 54) u118 118),Z285⟩,⟨(R u96 Z1241 96),Z5537,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,Z6416,Z2203,Z2203⟩,⟨Z3147,(R (R Z7102 u54 54) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4901,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z5749,Z1466,Z1466⟩,⟨(R u112 Z2385 112),Z6672,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R (R Z7241 u74 74) u89 89),Z3388,Z3388⟩⟩,⟨⟨Z721,Z5108,Z721,Z721⟩,⟨(R u96 Z1649 96),(R Z5986 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2628,Z6816,Z2628,Z2628⟩,⟨Z3617,(R (R Z7456 u54 54) u118 118),Z3617,Z3617⟩⟩,⟨⟨Z993,Z5289,Z993,Z993⟩,⟨(R u101 Z2004 101),(R Z6178 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2991,Z6958,Z2991,Z2991⟩,⟨Z3857,(R (R Z7600 u54 54) u118 118),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3879,(R Z7712 u89 89),(R u65 Z64 65)⟩,⟨Z1031,Z5359,Z1031,Z1031⟩,⟨(R u112 Z2070 112),(R Z6221 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3041,(R Z7000 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z309,Z4709,Z309,Z309⟩,⟨Z1333,Z5624,Z1333,Z1333⟩,⟨(R u48 Z2255 48),(R Z6528 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u55 Z3225 55),Z7142,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u75 Z599 75),Z4935,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1534 32),Z5811,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2433 112),(R (R Z6726 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3454,(R (R (R Z7273 u54 54) u74 74) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5164,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1786 u51 51),Z6046,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨Z2679,Z6868,Z2679,Z2679⟩,⟨Z3701,Z7499,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z182,Z4017,(R Z7751 u98 98),Z182⟩,⟨(R Z1121 u54 54),Z5395,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2130 u97 97),Z6328,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3078,(R Z7039 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z354,Z4774,Z354,Z354⟩,⟨(R u75 Z1394 75),Z5684,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2308,(R Z6560 u98 98),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7192 u74 74) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z640 u9 9),Z5016,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1576 32),Z5849,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2477 112),(R Z6757 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3506,(R Z7401 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z922,Z5203,Z922,Z922⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨Z2840,(R (R Z6896 u54 54) u118 118),Z2840,Z2840⟩,⟨Z3765,Z7533,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z251,Z4191,(R (R Z7788 u54 54) u118 118),Z251⟩,⟨(R u32 Z1210 32),Z5480,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2168,(R (R Z6384 u54 54) u118 118),Z2168,Z2168⟩,⟨Z3113,Z7076,Z3113,Z3113⟩⟩,⟨⟨Z404,Z4859,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5727,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),Z6632,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R Z7213 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z670 u69 69),Z5071,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1624,Z5871,Z1624,Z1624⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6795 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3566,(R (R (R Z7439 u54 54) u89 89) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5261,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6134,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2958,(R Z6936 u98 98),Z2958,Z2958⟩,⟨Z3827,Z7564,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z289,Z4373,Z7842,Z289⟩,⟨(R u96 Z1247 96),Z5547,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2219 75),(R (R Z6430 u54 54) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3154,(R Z7119 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R u75 Z544 75),Z4905,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1490 u21 21),Z5764,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2389 112),(R (R Z6682 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R (R Z7246 u74 74) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z739,Z5126,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5994,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2648,(R Z6833 u89 89),Z2648,Z2648⟩,⟨Z3632,Z7472,Z3632,Z3632⟩⟩,⟨⟨Z1005,Z5303,Z1005,Z1005⟩,⟨(R u101 Z2018 101),(R (R Z6190 u74 74) u89 89),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2996,(R (R Z6966 u54 54) u118 118),Z2996,Z2996⟩,⟨Z3861,(R (R Z7618 u54 54) u118 118),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3886,(R Z7720 u89 89),Z158⟩,⟨Z1038,Z5365,Z1038,Z1038⟩,⟨(R u112 Z2076 112),(R Z6228 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3045,Z7007,Z3045,Z3045⟩⟩,⟨⟨(R Z322 u3 3),Z4734,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5636,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6536 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,Z7155,Z3249,Z3249⟩⟩,⟨⟨(R Z617 u74 74),Z4956,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5816,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2437 112),Z6734,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3462,(R (R (R Z7278 u54 54) u74 74) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5180,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6058 u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u55 Z2790 55),Z6873,(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3708,(R Z7515 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z186,Z4037,(R Z7756 u98 98),Z186⟩,⟨(R u85 Z1127 85),Z5402,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2135 u97 97),Z6344,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3086,(R Z7046 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z360,Z4779,Z360,Z360⟩,⟨Z1404,Z5694,Z1404,Z1404⟩,⟨Z2327,Z6576,Z2327,Z2327⟩,⟨Z3319,(R (R (R Z7197 u54 54) u74 74) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z647,Z5053,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5856,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2481 112),(R Z6762 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,Z7408,Z3512,Z3512⟩⟩,⟨⟨Z926,Z5227,Z926,Z926⟩,⟨Z1834,Z6100,Z1834,Z1834⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6904 u74 74),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3773,Z7538,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z262,Z4221,(R (R Z7818 u54 54) u118 118),Z262⟩,⟨(R u32 Z1218 32),Z5506,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6398,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3120,(R Z7084 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z450 65),Z4866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1446 96),Z5738,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2361 48),Z6642,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,(R Z7220 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z678,Z5078,Z678,Z678⟩,⟨(R u32 Z1632 32),Z5954,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z6801 u54 54) u118 118),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3589,(R Z7444 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z980,Z5265,Z980,Z980⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R (R Z2970 u50 50) u57 57),Z6946,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3842,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z293,Z4405,Z293,Z293⟩,⟨(R (R Z1278 u9 9) u57 57),Z5563,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2226,Z6448,Z2226,Z2226⟩,⟨Z3158,(R Z7125 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u75 Z551 75),Z4915,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u85 Z1507 85),Z5768,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2404 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3420,(R (R Z7251 u74 74) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z747 u11 11),Z5134,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1657 96),Z6008,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6838 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3641,(R (R Z7480 u54 54) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z1016,Z5309,Z1016,Z1016⟩,⟨(R u48 Z2039 48),(R (R Z6196 u74 74) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z6985 u89 89),Z3005,Z3005⟩,⟨Z3866,(R (R Z7688 u89 89) u98 98),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3985,(R Z7734 u98 98),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z5374,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6300,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3049,Z7019,Z3049,Z3049⟩⟩,⟨⟨Z335,Z4749,Z335,Z335⟩,⟨Z1360,Z5652,Z1360,Z1360⟩,⟨(R u112 Z2279 112),(R Z6546 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3262 u119 119),Z7161,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z622,Z4984,Z622,Z622⟩,⟨(R u96 Z1558 96),Z5827,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2466 48),(R (R Z6743 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3489,(R (R (R Z7284 u54 54) u74 74) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨Z1808,Z6066,Z1808,Z1808⟩,⟨(R u55 Z2801 55),Z6881,(R u55 Z2801 55),(R u55 Z2801 55)⟩,⟨Z3741,(R Z7522 u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4127,(R (R (R Z7762 u54 54) u98 98) u118 118),(R Z190 u67 67)⟩,⟨(R u55 Z1167 55),Z5412,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2143,(R Z6358 u89 89),Z2143,Z2143⟩,⟨Z3100,(R Z7051 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z379,Z4819,Z379,Z379⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨Z2333,(R (R Z6582 u54 54) u118 118),Z2333,Z2333⟩,⟨Z3323,(R Z7202 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z654,Z5061,Z654,Z654⟩,⟨(R u96 Z1601 96),Z5861,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2485 112),(R Z6782 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3531,(R Z7413 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R Z932 u81 81),Z5236,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1864,Z6110,Z1864,Z1864⟩,⟨(R u113 Z2921 113),(R Z6911 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3799,Z7550,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4283,(R (R Z7825 u54 54) u118 118),(R Z269 u2 2)⟩,⟨(R u96 Z1232 96),Z5514,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2191,(R Z6407 u89 89),Z2191,Z2191⟩,⟨(R Z3130 u57 57),(R (R Z7090 u54 54) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z478,Z4880,Z478,Z478⟩,⟨(R u96 Z1456 96),Z5744,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2375 112),Z6652,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,(R Z7225 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z697,Z5097,Z697,Z697⟩,⟨(R u96 Z1645 96),(R Z5964 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2615 113),(R Z6807 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,(R Z7450 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5272,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u101 Z1959 101),Z6160,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2985,Z6952,Z2985,Z2985⟩,⟨Z3852,(R Z7591 u98 98),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4431,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1309,Z5574,Z1309,Z1309⟩,⟨(R u75 Z2231 75),(R Z6500 u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3182 u54 54),(R Z7130 u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4921,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1520 32),Z5776,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2408 48),Z6710,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R (R Z7256 u74 74) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u75 Z762 75),Z5144,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6018,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2671,(R Z6845 u98 98),Z2671,Z2671⟩,⟨Z3647,Z7487,Z3647,Z3647⟩⟩,⟨⟨Z1021,Z5333,Z1021,Z1021⟩,⟨(R u48 Z2047 48),(R Z6206 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6990 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3870,(R (R Z7694 u89 89) u98 98),Z3870,Z3870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R (R (R Z7700 u54 54) u89 89) u118 118),(R u65 Z21 65)⟩,⟨Z1028,Z5342,Z1028,Z1028⟩,⟨(R u112 Z2064 112),(R (R (R Z6214 u54 54) u74 74) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,(R (R (R Z6996 u54 54) u98 98) u118 118),Z3032,Z3032⟩⟩,⟨⟨Z303,Z4577,Z303,Z303⟩,⟨Z1327,Z5603,Z1327,Z1327⟩,⟨(R u48 Z2248 48),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3210 u118 118),(R Z7136 u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z588 u11 11),Z4928,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1531 32),Z5787,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),(R Z6720 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3447,(R Z7263 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5150,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6033 u74 74),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2676,(R (R Z6864 u54 54) u118 118),Z2676,Z2676⟩,⟨Z3679,Z7494,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z179,Z4001,(R Z7740 u98 98),Z179⟩,⟨Z1095,Z5391,Z1095,Z1095⟩,⟨Z2121,Z6316,Z2121,Z2121⟩,⟨Z3055,(R (R Z7029 u54 54) u118 118),Z3055,Z3055⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4763,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1373,Z5671,Z1373,Z1373⟩,⟨(R u112 Z2287 112),(R (R (R Z6552 u54 54) u98 98) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7188 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z634,Z5012,Z634,Z634⟩,⟨(R u32 Z1573 32),Z5837,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2474 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,(R Z7292 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5197,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1818,(R (R Z6081 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z6891 u98 98),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,⟨Z3762,(R Z7529 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4169,Z7779,(R u1 Z205 1)⟩,⟨(R u85 Z1188 85),Z5436,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2159,Z6374,Z2159,Z2159⟩,⟨Z3107,(R Z7072 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z392,Z4848,Z392,Z392⟩,⟨(R u32 Z1426 32),Z5713,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2340,Z6596,Z2340,Z2340⟩,⟨Z3328,(R Z7209 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z666 u69 69),Z5068,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1606 96),Z5868,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2506 113),Z6790,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3560,(R Z7435 u89 89),Z3560,Z3560⟩⟩,⟨⟨(R Z958 u51 51),Z5253,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1869,(R Z6128 u89 89),Z1869,Z1869⟩,⟨(R u113 Z2936 113),Z6932,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3823,(R (R Z7558 u54 54) u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z286,Z4337,(R (R Z7835 u54 54) u118 118),Z286⟩,⟨(R u96 Z1242 96),Z5540,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2212 u11 11),Z6422,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3150,Z7104,Z3150,Z3150⟩⟩,⟨⟨(R u75 Z539 75),Z4902,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1472,Z5751,Z1472,Z1472⟩,⟨(R u112 Z2386 112),(R (R Z6677 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R (R Z7242 u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z723 u74 74),Z5117,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),(R Z5988 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2645,(R (R Z6829 u89 89) u98 98),Z2645,Z2645⟩,⟨Z3618,Z7459,Z3618,Z3618⟩⟩,⟨⟨Z996,Z5291,Z996,Z996⟩,⟨(R u101 Z2007 101),(R Z6180 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2993,(R Z6960 u89 89),Z2993,Z2993⟩,⟨Z3858,Z7612,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3880,(R (R (R Z7713 u54 54) u89 89) u118 118),(R u65 Z67 65)⟩,⟨Z1035,Z5360,Z1035,Z1035⟩,⟨(R u112 Z2071 112),(R Z6222 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3042,Z7002,Z3042,Z3042⟩⟩,⟨⟨Z310,Z4717,Z310,Z310⟩,⟨Z1348,Z5625,Z1348,Z1348⟩,⟨(R u48 Z2259 48),(R Z6530 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u55 Z3226 55),Z7144,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u75 Z600 75),Z4939,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1535 32),Z5813,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),Z6729,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,(R Z7275 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5173,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1787 u3 3),Z6048,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2680,(R (R Z6869 u54 54) u118 118),Z2680,Z2680⟩,⟨Z3703,Z7500,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z183,Z4021,(R Z7752 u98 98),Z183⟩,⟨(R u85 Z1122 85),Z5396,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2131 u97 97),(R (R Z6330 u54 54) u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3080,(R (R Z7042 u74 74) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z356,Z4775,Z356,Z356⟩,⟨Z1395,Z5686,Z1395,Z1395⟩,⟨Z2314,(R Z6562 u98 98),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7193 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z641 u9 9),Z5020,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1577 32),Z5851,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R Z6758 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3508,Z7404,Z3508,Z3508⟩⟩,⟨⟨Z923,Z5211,Z923,Z923⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨(R u55 Z2846 55),Z6898,(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3767,(R (R Z7534 u54 54) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z256,Z4197,(R (R Z7789 u54 54) u118 118),Z256⟩,⟨(R u32 Z1212 32),Z5493,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2183 u98 98),Z6390,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3114,(R (R Z7077 u54 54) u118 118),Z3114,Z3114⟩⟩,⟨⟨Z405,Z4861,Z405,Z405⟩,⟨(R u96 Z1440 96),Z5729,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),(R (R Z6634 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,(R Z7214 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨(R u32 Z1627 32),Z5872,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2550 113),(R Z6796 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3569,(R Z7441 u89 89),Z3569,Z3569⟩⟩,⟨⟨Z967,Z5262,Z967,Z967⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6136,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2959,Z6937,Z2959,Z2959⟩,⟨Z3828,Z7565,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z290,Z4389,(R (R Z7846 u54 54) u118 118),Z290⟩,⟨Z1250,Z5548,Z1250,Z1250⟩,⟨Z2223,(R (R Z6432 u54 54) u118 118),Z2223,Z2223⟩,⟨(R Z3155 u117 117),(R Z7121 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 Z545 75),Z4910,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u85 Z1500 85),Z5765,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2390 112),(R (R Z6684 u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R (R Z7247 u74 74) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z740,Z5127,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5996,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6834 u54 54) u89 89) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3633,Z7473,Z3633,Z3633⟩⟩,⟨⟨Z1008,Z5304,Z1008,Z1008⟩,⟨Z2021,(R (R Z6192 u74 74) u89 89),Z2021,Z2021⟩,⟨Z2997,Z6969,Z2997,Z2997⟩,⟨Z3862,(R (R Z7624 u54 54) u118 118),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3973,(R (R (R Z7724 u54 54) u89 89) u118 118),Z159⟩,⟨Z1039,Z5368,Z1039,Z1039⟩,⟨Z2083,(R Z6230 u74 74),Z2083,Z2083⟩,⟨Z3046,Z7008,Z3046,Z3046⟩⟩,⟨⟨(R Z323 u3 3),Z4740,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5637,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6541 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,Z7156,Z3250,Z3250⟩⟩,⟨⟨Z618,Z4969,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5824,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2456 48),(R Z6737 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3463,(R Z7280 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5183,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1796,(R Z6060 u89 89),Z1796,Z1796⟩,⟨(R u55 Z2795 55),(R (R Z6875 u54 54) u118 118),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3715,(R Z7516 u89 89),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z187,Z4041,(R Z7757 u98 98),Z187⟩,⟨(R u85 Z1129 85),Z5404,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2136,Z6346,Z2136,Z2136⟩,⟨Z3092,(R Z7047 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z365,Z4785,Z365,Z365⟩,⟨(R u75 Z1405 75),Z5700,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u101 Z2329 101),Z6578,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3320,(R Z7199 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z648,Z5056,Z648,Z648⟩,⟨(R u32 Z1582 32),Z5857,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R Z6763 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3527,Z7409,Z3527,Z3527⟩⟩,⟨⟨Z927,Z5228,Z927,Z927⟩,⟨Z1852,(R Z6101 u74 74),Z1852,Z1852⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6906 u74 74) u89 89),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3774,Z7546,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z263,Z4229,Z7820,Z263⟩,⟨(R u32 Z1219 32),Z5508,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6400,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3121,(R Z7085 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z471,Z4867,Z471,Z471⟩,⟨(R u96 Z1450 96),Z5741,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),Z6644,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7221 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z679,Z5081,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5956,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2603 113),Z6803,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3593,(R Z7446 u98 98),Z3593,Z3593⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5266,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1945 u37 37) u54 54),(R (R Z6150 u54 54) u118 118),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6948 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3847,(R Z7587 u89 89),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4409,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5564,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u75 Z2228 75),(R (R Z6494 u89 89) u98 98),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3179 u54 54),(R Z7126 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u75 Z554 75),Z4916,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u85 Z1512 85),Z5770,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2405 48),Z6702,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R (R (R (R Z7252 u54 54) u74 74) u98 98) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z748,Z5137,Z748,Z748⟩,⟨(R u96 Z1658 96),(R (R Z6009 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2660,(R Z6841 u98 98),Z2660,Z2660⟩,⟨Z3642,(R (R Z7481 u54 54) u118 118),Z3642,Z3642⟩⟩,⟨⟨Z1017,Z5311,Z1017,Z1017⟩,⟨(R u48 Z2041 48),(R Z6198 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R Z6986 u89 89),Z3006,Z3006⟩,⟨Z3867,(R (R Z7690 u89 89) u98 98),Z3867,Z3867⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3987,(R Z7735 u98 98),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5375,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6306 u89 89),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3050,Z7020,Z3050,Z3050⟩⟩,⟨⟨Z336,Z4751,Z336,Z336⟩,⟨Z1362,Z5658,Z1362,Z1362⟩,⟨(R u112 Z2280 112),(R Z6548 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R (R Z7164 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z626,Z4992,Z626,Z626⟩,⟨(R u96 Z1559 96),Z5832,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2467 48),Z6745,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3493,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z894,Z5189,Z894,Z894⟩,⟨(R (R Z1813 u67 67) u97 97),Z6074,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u55 Z2802 55),(R Z6884 u74 74),(R u55 Z2802 55),(R u55 Z2802 55)⟩,⟨Z3756,(R Z7524 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4129,(R Z7766 u98 98),(R Z191 u67 67)⟩,⟨(R u85 Z1175 85),Z5413,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2144,(R Z6360 u89 89),Z2144,Z2144⟩,⟨Z3101,(R Z7052 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z380,Z4822,Z380,Z380⟩,⟨(R u32 Z1414 32),Z5705,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2335 101),(R (R Z6583 u54 54) u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3324,(R (R Z7204 u74 74) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z656,Z5062,Z656,Z656⟩,⟨(R u96 Z1602 96),Z5862,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2487 112),(R Z6783 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3534,(R (R Z7418 u54 54) u118 118),Z3534,Z3534⟩⟩,⟨⟨(R Z933 u81 81),Z5237,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1865 u98 98),Z6114,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2924 113),(R (R (R Z6912 u54 54) u74 74) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3800,Z7551,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4287,(R (R Z7826 u54 54) u118 118),(R Z270 u2 2)⟩,⟨(R u96 Z1235 96),Z5524,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2192,(R Z6408 u89 89),Z2192,Z2192⟩,⟨(R Z3131 u57 57),Z7092,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4882,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5745,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2376 112),(R (R Z6656 u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R Z7226 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z718 u74 74),Z5101,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1646 96),Z5970,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2616 113),(R Z6808 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,(R Z7451 u98 98),Z3614,Z3614⟩⟩,⟨⟨Z989,Z5284,Z989,Z989⟩,⟨(R (R Z1976 u98 98) u118 118),Z6164,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2988,Z6953,Z2988,Z2988⟩,⟨Z3854,(R (R (R Z7592 u54 54) u98 98) u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4457,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1312,Z5576,Z1312,Z1312⟩,⟨(R u75 Z2235 75),(R Z6506 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3184 u54 54),(R Z7131 u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4922,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1521 32),Z5778,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2409 48),Z6712,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,(R Z7258 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u75 Z767 75),Z5145,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1723,Z6020,Z1723,Z1723⟩,⟨Z2672,(R Z6846 u98 98),Z2672,Z2672⟩,⟨Z3649,Z7488,Z3649,Z3649⟩⟩,⟨⟨Z1023,Z5334,Z1023,Z1023⟩,⟨(R u48 Z2048 48),(R Z6208 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6991 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3871,(R (R Z7695 u89 89) u98 98),Z3871,Z3871⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34911 ok34911)
