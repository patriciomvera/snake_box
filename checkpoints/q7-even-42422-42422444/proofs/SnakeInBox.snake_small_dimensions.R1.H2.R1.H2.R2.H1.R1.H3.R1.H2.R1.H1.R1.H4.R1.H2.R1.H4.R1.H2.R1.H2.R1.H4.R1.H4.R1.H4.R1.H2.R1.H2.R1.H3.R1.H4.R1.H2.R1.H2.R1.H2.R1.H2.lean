import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s23651 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043618171436002656284) (lf 1138821) (lf 1138821)) (node (lf 104465417232550) (lf 1157515274522755098) (lf 104465417232550) (lf 104465417232550)) (node (lf 9003002018649834406084) (lf 9076680879959936892964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827243696219)) (node (node (lf 7527046286980775231620) (lf 9150503887250951602216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622825) (lf 1157560357721391178) (lf 16711622825) (lf 16711622825)) (lf 6241869853) (lf 3244303)) (node (node (lf 1253401) (lf 8043618185729653817398) (lf 1253401) (lf 1253401)) (node (lf 1459212463857270853) (lf 7748272099076415275020) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16443547845) (lf 3244363)) (node (node (lf 1315079681447624741) (lf 9372081032898448162936) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13758980237) (lf 9076545759876487626766) (lf 13758980237) (lf 13758980237)) (lf 8255365235) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 8043555122140730982430) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686289) (lf 1107974029354909722) (lf 11879686289) (lf 11879686289)) (node (lf 5973401625) (lf 8560172046994641551398) (lf 5973401625) (lf 5973401625)) (lf 2072701)) (node (node (lf 113810124955787) (lf 8855220876281263800364) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094074925) (lf 5682227753418909384712) (lf 4094074925) (lf 4094074925)) (lf 6376087639) (lf 3490077)) (node (node (lf 87421711769739) (lf 8043708259921224646714) (lf 87421711769739) (lf 87421711769739)) (node (lf 126458200178888) (lf 9002749775282748817420) (lf 126458200178888) (lf 126458200178888)) (lf 1621357445551554600) (lf 3490145)) (node (node (lf 100617059377319) (lf 1157532865501102088) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966972559) (lf 9224480000436622770190) (lf 14966972559) (lf 14966972559)) (lf 139104933028021) (lf 7379472327789397770256))) (node (node (node (lf 10403029131) (lf 9371873817837565493278) (lf 10403029131) (lf 10403029131)) (node (lf 1548469) (lf 1157559255659610148) (lf 1548469) (lf 1548469)) (node (lf 1794139) (lf 9224471006431507546150) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894)) (node (node (lf 97316511015053) (lf 9297996778346138517550) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228309039) (lf 6051225685288554807304) (lf 4228309039) (lf 4228309039)) (lf 778333) (lf 3326247)) (node (node (lf 51129237069837) (lf 8855392028460266979400) (lf 51129237069837) (lf 51129237069837)) (node (lf 15638077641) (lf 8560235083095773691916) (lf 15638077641) (lf 15638077641)) (lf 16175161517) (lf 3342703)) (node (node (lf 128104447402121) (lf 738678858970333196) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432081) (lf 7453367395972985421850) (lf 14027432081) (lf 14027432081)) (lf 13798705064518622036022) (lf 9371864802941729341456))) (node (node (node (lf 112709673787531) (lf 7895990182247599030312) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577388711) (lf 1157560355305472038) (lf 16577388711) (lf 16577388711)) (node (lf 138003676356819) (lf 8560235117180634153034) (lf 138003676356819) (lf 138003676356819)) (lf 3219847)) (node (node (lf 14295670941) (lf 9371900848231422787630) (lf 14295670941) (lf 14295670941)) (node (lf 1564857) (lf 9224119709167897591816) (lf 1564857) (lf 1564857)) (lf 1777825) (lf 3408193)) (node (node (lf 122606218076303) (lf 9372062995410194464846) (lf 122606218076303) (lf 122606218076303)) (node (lf 120410416439435) (lf 9002704740385986658318) (lf 120410416439435) (lf 120410416439435)) (lf 8523751471) (lf 3449251)) (node (node (lf 4094009381) (lf 738678859104550926) (lf 4094009381) (lf 4094009381)) (node (lf 64327403610195) (lf 9076843004048964386842) (lf 64327403610195) (lf 64327403610195)) (lf 66528440295513) (lf 6862900449926877265948)))) (node (node (node (node (lf 11074084997) (lf 9371864809538799108124) (lf 11074084997) (lf 11074084997)) (node (lf 104465350049934) (lf 1157532866709061658) (lf 104465350049934) (lf 104465350049934)) (node (lf 135804250415315) (lf 9076707901557701165092) (lf 135804250415315) (lf 135804250415315)) (lf 13946306041455445950522)) (node (node (lf 43432789811215) (lf 8855392010868080934952) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341787) (lf 1157560358258262098) (lf 4228341787) (lf 4228341787)) (lf 8389369933) (lf 3490065)) (node (node (lf 1253513) (lf 9371864823832450269238) (lf 1253513) (lf 1253513)) (node (lf 117111747322053) (lf 6125012663782550487052) (lf 117111747322053) (lf 117111747322053)) (lf 1908967) (lf 3162451)) (node (node (lf 99517413531813) (lf 141302814277665) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738501) (lf 8560199055398266290190) (lf 14832738501) (lf 14832738501)) (lf 66528306159701) (lf 5829873768000938803216))) (node (node (node (lf 110510650499205) (lf 9371729702649489375262) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550856885) (lf 1157562553523453978) (lf 12550856885) (lf 12550856885)) (node (lf 8120901705) (lf 7748542329347709157414) (lf 8120901705) (lf 8120901705)) (lf 14020102025499227422780)) (node (node (lf 927837190414786698) (lf 8855364991469339918380) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107741) (lf 7748263089678137262088) (lf 8389107741) (lf 8389107741)) (lf 6375989279) (lf 3490079)) (node (node (lf 120407060603019) (lf 8855419042361449857082) (lf 120407060603019) (lf 120407060603019)) (node (lf 15436792014) (lf 7748380185467472363532) (lf 15436792014) (lf 15436792014)) (lf 136905372803273) (lf 3195235)) (node (node (lf 126456052383911) (lf 1157540562082611208) (lf 126456052383911) (lf 126456052383911)) (node (lf 5436448841) (lf 7748371185964799000602) (lf 5436448841) (lf 5436448841)) (lf 1135043461982748852) (lf 7379481334988652527632))) (node (node (node (lf 13624369291) (lf 9150566932148176764958) (lf 13624369291) (lf 13624369291)) (node (lf 2007221) (lf 882796797234806822) (lf 2007221) (lf 2007221)) (node (lf 52232909840411) (lf 9076707919149887209540) (lf 52232909840411) (lf 52232909840411)) (lf 1153061709118423230)) (node (node (lf 7674638256168252850316) (lf 9150485876150976970798) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325103) (lf 7748326140072920563720) (lf 12819325103) (lf 12819325103)) (lf 729169) (lf 3195179)) (node (node (lf 10478164998020239958028) (lf 9372081006510169096264) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15638012041) (lf 9003056020057410568204) (lf 15638012041) (lf 15638012041)) (lf 16174915757) (lf 3482023)) (node (node (lf 6789194545579406164104) (lf 882782501436162060) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728595) (lf 9076680874462378754074) (lf 1728595) (lf 1728595)) (lf 136905775308983) (lf 9372080975723843518480))) (node (node (node (lf 86321394720901) (lf 9297942731852075089960) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825655833) (lf 1157536168062566468) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855819) (lf 9003056054142271029322) (lf 138003407855819) (lf 138003407855819)) (lf 3350935)) (node (node (lf 116560313417880) (lf 8855419035764380090414) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548465) (lf 8560199052099731406856) (lf 1548465) (lf 1548465)) (lf 2900082) (lf 3522881)) (node (node (lf 1318945) (lf 9372081013107238862932) (lf 1318945) (lf 1318945)) (node (lf 1053962173263995018) (lf 7231862345302922264590) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 201218144714798) (lf 3195259)) (node (node (lf 12684992653) (lf 882794047180668942) (lf 12684992653) (lf 12684992653)) (node (lf 12544308438262711230546) (lf 9224480007033692536858) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955258445950812216) (lf 6346436651858344083484)))) (node (node (node (node (lf 13221601413) (lf 9371927859933582409756) (lf 13221601413) (lf 13221601413)) (node (lf 3288702993) (lf 945844442769276954) (lf 3288702993) (lf 3288702993)) (node (lf 14967038163) (lf 9076743930354720194596) (lf 14967038163) (lf 14967038163)) (lf 140204578791611)) (node (node (lf 1216014783430656015) (lf 9150666016837537234984) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685107355) (lf 1108013062487457896) (lf 12685107355) (lf 12685107355)) (lf 14832853197) (lf 3408153)) (node (node (lf 32437673631771) (lf 9298140897932261146678) (lf 32437673631771) (lf 32437673631771)) (node (lf 1026937276964864197) (lf 8559982881516640485388) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1892519) (lf 3293523)) (node (node (lf 1026919682362613892) (lf 1157502079175065608) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695823) (lf 9002956941965119864846) (lf 1695823) (lf 1695823)) (lf 68727597867061) (lf 6346391609265000529936))) (node (node (node (lf 110512261177481) (lf 9371783745845017919518) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 909817295487451172) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 9224281855247157641254) (lf 14564384969) (lf 14564384969)) (lf 16980549853)) (node (node (lf 9346855575561) (lf 7822230230848925761582) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 5682236760618164142088) (lf 16980091067) (lf 16980091067)) (lf 17114587355) (lf 3260709)) (node (node (lf 120409073901723) (lf 9298239979323086733370) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259970569) (lf 9224119711366920847372) (lf 57729259970569) (lf 57729259970569)) (lf 9150666052579048063176) (lf 3342691)) (node (node (lf 57727112241189) (lf 1107974028146950152) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416017) (lf 9224110711864247484442) (lf 5436416017) (lf 5436416017)) (lf 2023543) (lf 9371765723749927010320))) (node (node (node (lf 42333143965709) (lf 9372080983420424912926) (lf 42333143965709) (lf 42333143965709)) (node (lf 1396149973103861798) (lf 945847186716147745) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 67626072694811) (lf 9076743947946906239044) (lf 67626072694811) (lf 67626072694811)) (lf 1056893)) (node (node (lf 18388500506) (lf 8043708253324154880046) (lf 18388500506) (lf 18388500506)) (node (lf 12819292319) (lf 9224065665972369047560) (lf 12819292319) (lf 12819292319)) (lf 1827033) (lf 3391797)) (node (node (lf 121506572230797) (lf 9372026965513663807564) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 9224470992137856385036) (lf 1663051) (lf 1663051)) (lf 16980222125) (lf 3309941)) (node (node (lf 8560118009301034123400) (lf 1157540562351046668) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7718264915) (lf 9002920919765170602010) (lf 7718264915) (lf 7718264915)) (lf 1144050661371723958) (lf 9371765728147973521432))) (node (node (node (lf 112710479126669) (lf 9150404808059149271080) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825541145) (lf 1157560357318737988) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675210) (lf 9003056058540317540434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 14429708441) (lf 9298239972726016966702) (lf 14429708441) (lf 14429708441)) (node (lf 1515681) (lf 9076743914961557405704) (lf 1515681) (lf 1515681)) (lf 15705358564) (lf 3227973)) (node (node (lf 270353) (lf 9298239996915272777818) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 9002749776382260445198) (lf 42336231399437) (lf 42336231399437)) (lf 7584161841) (lf 3375485)) (node (node (lf 3288719399) (lf 945844441963970574) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 8560036937906308562980) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812229816) (lf 6420241642551826022428)))) (node (node (node (node (lf 1122313) (lf 8043537107742221467678) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 1157552657918656538) (lf 11879702701) (lf 11879702701)) (node (lf 16577650899) (lf 9224471005331995918372) (lf 16577650899) (lf 16577650899)) (lf 1144052860663316666)) (node (node (lf 113809185431691) (lf 9372062974519473537064) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845856923) (lf 1157562559563251828) (lf 16845856923) (lf 16845856923)) (lf 16980353237) (lf 3375389)) (node (node (lf 3959676955) (lf 9372062982216054931510) (lf 3959676955) (lf 3959676955)) (node (lf 14430101705) (lf 6125057699778824273932) (lf 14430101705) (lf 14430101705)) (lf 62129453998121) (lf 3318163)) (node (node (lf 1324087980348211239) (lf 738678858701897736) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448523) (lf 9076842997451894620174) (lf 14027448523) (lf 14027448523)) (lf 13724936103172250681396) (lf 8043492064049366286352))) (node (node (node (lf 900812294115631236) (lf 8043699237328807100446) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11363716799950966136868) (lf 945846090358997028) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885013) (lf 9224317884044176670758) (lf 16711885013) (lf 16711885013)) (lf 8523833463)) (node (node (lf 44531361898505) (lf 9371765740242601426990) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091053) (lf 7453124191697502322696) (lf 16980091053) (lf 16980091053)) (lf 14967038111) (lf 3211559)) (node (node (lf 981886983952629915) (lf 9372080998813587701818) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14027399365) (lf 9002893890470824935436) (lf 14027399365) (lf 14027399365)) (lf 9150666052578913616040) (lf 3342697)) (node (node (lf 89464347826477860678565896) (lf 725157614727577612) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16174948559) (lf 8560036932408750424090) (lf 16174948559) (lf 16174948559)) (lf 66528440148023) (lf 7527172381168909221904))) (node (node (node (lf 1207006484530069517) (lf 9150359772062875484200) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16577405111) (lf 1044926383820439590) (lf 16577405111) (lf 16577405111)) (node (lf 121510733439131) (lf 9224416979728653418564) (lf 121510733439131) (lf 121510733439131)) (lf 2105597)) (node (node (lf 14295441541) (lf 9371873826633658515502) (lf 14295441541) (lf 14295441541)) (node (lf 516153) (lf 7748371176069194350600) (lf 516153) (lf 516153)) (lf 1810641) (lf 3424567)) (node (node (lf 10551960982613844549658) (lf 9371927887421373104206) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 181425459019851) (lf 7231817309306648477710) (lf 181425459019851) (lf 181425459019851)) (lf 1135039063197843628) (lf 3277175)) (node (node (lf 19998818348) (lf 1157560353560641548) (lf 19998818348) (lf 19998818348)) (node (lf 14363033811) (lf 9002956948562189631514) (lf 14363033811) (lf 14363033811)) (lf 2039929) (lf 9371927857734559154200))) (node (node (node (lf 6346382602072256233604) (lf 9371783751342576058408) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639145) (lf 1044946175029739594) (lf 12416639145) (lf 12416639145)) (node (lf 9224362949183415074970) (lf 9224480049914646020200) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178765)) (node (node (lf 14362591384) (lf 9371765743541136310324) (lf 14362591384) (lf 14362591384)) (node (lf 2105505) (lf 5682236762817187397644) (lf 2105505) (lf 2105505)) (lf 15638241445) (lf 3424585)) (node (node (lf 1319057) (lf 9372081016405773746266) (lf 1319057) (lf 1319057)) (node (lf 14027432139) (lf 7453232281387094294542) (lf 14027432139) (lf 14027432139)) (lf 1153054011328954544) (lf 3473789)) (node (node (lf 516143) (lf 1107974028549603342) (lf 516143) (lf 516143)) (node (lf 16443416787) (lf 7453367401470543560740) (lf 16443416787) (lf 16443416787)) (lf 69827377979483) (lf 7600842270470639566876))))) (node (node (node (node (node (lf 1130628) (lf 9371783744745506291740) (lf 1130628) (lf 1130628)) (node (lf 96768768655502) (lf 747686059164614682) (lf 96768768655502) (lf 96768768655502)) (node (lf 1761367) (lf 7748542328248197529636) (lf 1761367) (lf 1761367)) (lf 69827243696187)) (node (node (lf 7527046286980976582788) (lf 9371864816135868874792) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622809) (lf 1157562556744679498) (lf 16711622809) (lf 16711622809)) (lf 6241820749) (lf 3293455)) (node (node (lf 1261056277933719577) (lf 8855337975369133785142) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 178125984563269) (lf 8559928838321111941132) (lf 178125984563269) (lf 178125984563269)) (lf 16443547813) (lf 3293515)) (node (node (lf 160531650773029) (lf 88520082333708) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027432133) (lf 9224119712466432475150) (lf 14027432133) (lf 14027432133)) (lf 7986896979) (lf 3539327))) (node (node (node (lf 1188989886728896521) (lf 7379481342685233922078) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686381) (lf 1107970179386490906) (lf 16174686381) (lf 16174686381)) (node (lf 5973385289) (lf 9002893904764476096550) (lf 5973385289) (lf 5973385289)) (lf 68727732084829)) (node (node (lf 113811198697611) (lf 9371729710346070769708) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094074909) (lf 6124949611188743929864) (lf 4094074909) (lf 4094074909)) (lf 6376087583) (lf 3359007)) (node (node (lf 102815008792731) (lf 8855364999165921312826) (lf 102815008792731) (lf 102815008792731)) (node (lf 14362984648) (lf 9076536751577721241612) (lf 14362984648) (lf 14362984648)) (lf 1621361843598065704) (lf 3514795)) (node (node (lf 127005338443943) (lf 909815644542287880) (lf 127005338443943) (lf 127005338443943)) (node (lf 999913480378728590) (lf 6125057707475405668378) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905641074869) (lf 7527046280379342618640))) (node (node (node (lf 13624254603) (lf 8043735266125826129950) (lf 13624254603) (lf 13624254603)) (node (lf 16443220149) (lf 1157560355171254308) (lf 16443220149) (lf 16443220149)) (node (lf 52232909905995) (lf 9224480013630762303526) (lf 52232909905995) (lf 52232909905995)) (lf 1153061709118619870)) (node (node (lf 97316511015049) (lf 9371783754641110941742) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228309023) (lf 6125012661583527231496) (lf 4228309023) (lf 4228309023)) (lf 778329) (lf 3424553)) (node (node (lf 10478020867438799962124) (lf 9298239987019668127816) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14027399305) (lf 9002956940865608237068) (lf 14027399305) (lf 14027399305)) (lf 15772262573) (lf 3408241)) (node (node (lf 128104447385737) (lf 1157515273583230988) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948553) (lf 7748515301152875118618) (lf 16174948553) (lf 16174948553)) (lf 13798732086116386258998) (lf 9298140877041540218896))) (node (node (node (lf 95118293049483) (lf 8043564134837543878696) (lf 95118293049483) (lf 95118293049483)) (node (lf 2023607) (lf 1125991177113255974) (lf 2023607) (lf 2023607)) (node (lf 122610245066907) (lf 9002956974950468698186) (lf 122610245066907) (lf 122610245066907)) (lf 3252619)) (node (node (lf 14295670917) (lf 8855401021365870575662) (lf 14295670917) (lf 14295670917)) (node (lf 1564849) (lf 7748515291257270468616) (lf 1564849) (lf 1564849)) (lf 2105553) (lf 3440961)) (node (node (lf 12819095695) (lf 9372081009808703979598) (lf 12819095695) (lf 12819095695)) (node (lf 1053962173398221003) (lf 9076491716680959082510) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7583948847) (lf 3473785)) (node (node (lf 3020201997) (lf 1157515273717448718) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045651) (lf 9224416956638909235226) (lf 64327672045651) (lf 64327672045651)) (lf 66528440295481) (lf 7600770212876601507868)))) (node (node (node (node (lf 13221568645) (lf 8855419025868775440412) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 909815645750247450) (lf 3288719405) (lf 3288719405)) (node (lf 14564384979) (lf 9224281854147646013476) (lf 14564384979) (lf 14564384979)) (lf 13946297033705831219258)) (node (node (lf 43433863553039) (lf 9150539916047970631720) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254906427) (lf 1157562557281550418) (lf 8254906427) (lf 8254906427)) (lf 6241755165) (lf 3358995)) (node (node (lf 14563877001) (lf 9371873831031705026614) (lf 14563877001) (lf 14563877001)) (node (lf 112713432342661) (lf 7231817308207136849932) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 3195219)) (node (node (lf 95119098552453) (lf 141303619682337) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758931085) (lf 9076707889463073259534) (lf 13758931085) (lf 13758931085)) (lf 66528306159669) (lf 6420169578360718196752))) (node (node (node (lf 110511187370117) (lf 8043591150937750011934) (lf 110511187370117) (lf 110511187370117)) (node (lf 1491124) (lf 747687708901818404) (lf 1491124) (lf 1491124)) (node (lf 5973286937) (lf 8560199068592405823526) (lf 5973286937) (lf 5973286937)) (lf 14020102025498824769596)) (node (node (lf 927837191354318991) (lf 9371873825534146887724) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107381) (lf 8559919828922833928200) (lf 12685107381) (lf 12685107381)) (lf 8523603999) (lf 3178789)) (node (node (lf 120409073885339) (lf 9150566947541339553850) (lf 120409073885339) (lf 120409073885339)) (node (lf 1646665) (lf 8560036924712169029644) (lf 1646665) (lf 1646665)) (lf 136905372803241) (lf 3228003)) (node (node (lf 126456052433063) (lf 1157552656710696968) (lf 126456052433063) (lf 126456052433063)) (node (lf 7583965261) (lf 8560027925209495666714) (lf 7583965261) (lf 7583965261)) (lf 1135043461982617780) (lf 7527055287578597376016))) (node (node (node (lf 909811796654784651) (lf 9298140884738121613342) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16443154597) (lf 1157532867514368038) (lf 16443154597) (lf 16443154597)) (node (lf 67626341195803) (lf 9224281871739832057924) (lf 67626341195803) (lf 67626341195803)) (lf 1153061708849987774)) (node (node (lf 7674638256168252850312) (lf 9371846805035894243374) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325087) (lf 8559982879317617229832) (lf 12819325087) (lf 12819325087)) (lf 663585) (lf 3244331)) (node (node (lf 10537361549) (lf 9371873843126332932172) (lf 10537361549) (lf 10537361549)) (node (lf 128107132035269) (lf 9076842996352382992396) (lf 128107132035269) (lf 128107132035269)) (lf 16980418765) (lf 3506545)) (node (node (lf 8560118009301034123428) (lf 1157532865769537548) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167571) (lf 9224254827052323602458) (lf 5839167571) (lf 5839167571)) (lf 140204310323383) (lf 8043483061248158040088))) (node (node (node (lf 95117487743109) (lf 9371729708147047514152) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639543) (lf 1157540566109143108) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 9076843030437243453514) (lf 120410684874907) (lf 120410684874907)) (lf 3416479)) (node (node (lf 116560313385092) (lf 9298140893534214635566) (lf 116560313385092) (lf 116560313385092)) (node (lf 1548449) (lf 9002920909869565952008) (lf 1548449) (lf 1548449)) (lf 1892581) (lf 3547567)) (node (node (lf 270367) (lf 9150666042126304673878) (lf 270367) (lf 270367)) (node (lf 1053962173398212746) (lf 7453223274187839537166) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 201219084238894) (lf 3219847)) (node (node (lf 846773498580074636) (lf 1157532865903755278) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530437) (lf 7231871364596804927524) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955257345633878072) (lf 6420223628153316507676)))) (node (node (node (node (lf 1351813) (lf 9372026939125384740892) (lf 1351813) (lf 1351813)) (node (lf 3288670225) (lf 945840592800858138) (lf 3288670225) (lf 3288670225)) (node (lf 14967038163) (lf 9224317882944665042980) (lf 14967038163) (lf 14967038163)) (lf 140204578660539)) (node (node (lf 1216014783430770703) (lf 9298239969427482083368) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16845873339) (lf 1157560359734657128) (lf 16845873339) (lf 16845873339)) (lf 16980353243) (lf 3424537)) (node (node (lf 50029859676187) (lf 9371927874227233570870) (lf 50029859676187) (lf 50029859676187)) (node (lf 1026932878649892996) (lf 9002704739286475030540) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1908841) (lf 3391829)) (node (node (lf 1026919682631049348) (lf 725157614459142152) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6375989323) (lf 9076743918260092289038) (lf 6375989323) (lf 6375989323)) (lf 66528305913909) (lf 6420178585559972954128))) (node (node (node (lf 110512261243017) (lf 7600959365160463040542) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864357) (lf 1157536165915082788) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711885015) (lf 8560235097389424853030) (lf 16711885015) (lf 16711885015)) (lf 16980549821)) (node (node (lf 26939175854093) (lf 9371756733043346669614) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058221) (lf 6051171642093026263048) (lf 12685058221) (lf 12685058221)) (lf 14967070879) (lf 3309861)) (node (node (lf 120409073868939) (lf 9372026955618059157562) (lf 120409073868939) (lf 120409073868939)) (node (lf 57729796874249) (lf 7453367388276404027404) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052579048063144) (lf 3178857)) (node (node (lf 57727112241161) (lf 1157560353292206088) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 7231871359099246788634) (lf 7583965201) (lf 7583965201)) (lf 66528440377431) (lf 8043618164838932889616))) (node (node (node (lf 42334217707533) (lf 6420241649148895789096) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437512784544570728486) (lf 945847192018108454) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 67626072629275) (lf 9224317900536851087428) (lf 67626072629275) (lf 67626072629275)) (lf 1056889)) (node (node (lf 10537345157) (lf 8855364992568851546158) (lf 10537345157) (lf 10537345157)) (node (lf 17114325175) (lf 6125057697579801018376) (lf 17114325175) (lf 17114325175)) (lf 1827025) (lf 3424565)) (node (node (lf 12684861581) (lf 9372062994310682837068) (lf 12684861581) (lf 12684861581)) (node (lf 50033081294923) (lf 9224479999337111142412) (lf 50033081294923) (lf 50033081294923)) (lf 1135039063198040268) (lf 3342709)) (node (node (lf 8560118009301034107016) (lf 1157552656979132428) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12470512453668972429395) (lf 9076707896060143026202) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1144050661371592886) (lf 8043618169236979400728))) (node (node (node (lf 112711552868493) (lf 9371765736944066543656) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639529) (lf 1157562556342026308) (lf 8120639529) (lf 8120639529)) (node (lf 8191345281055680184474) (lf 9076843034835289964626) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3547567)) (node (node (lf 14429905049) (lf 9298276001523035996206) (lf 14429905049) (lf 14429905049)) (node (lf 2105529) (lf 9224317867551502254088) (lf 2105529) (lf 2105529)) (lf 1908965) (lf 3260741)) (node (node (lf 1319071) (lf 9372026973210245202010) (lf 1319071) (lf 1319071)) (node (lf 12249052440094493458444) (lf 9076536752677232869390) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13577380161131920359472) (lf 3391869)) (node (node (lf 4228243495) (lf 1157540562485264398) (lf 4228243495) (lf 4228243495)) (node (lf 134705007206611) (lf 9002758795676143108132) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302006923448) (lf 7379472334386467536924)))) (node (node (node (node (lf 22541666230281) (lf 6420241643651337650206) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 1098966830100152346) (lf 11879702697) (lf 11879702697)) (node (lf 1827031) (lf 9224480012531250675748) (lf 1827031) (lf 1827031)) (lf 9372081034554964132026)) (node (node (lf 113810124972175) (lf 9372080988917983051816) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261210) (lf 1126035157578367094) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832803997) (lf 3391773)) (node (node (lf 6107160603) (lf 9372080996614564446262) (lf 6107160603) (lf 6107160603)) (node (lf 15503843529) (lf 7231862344203410636812) (lf 15503843529) (lf 15503843529)) (lf 66527500509225) (lf 3375457)) (node (node (lf 161631296618535) (lf 747686057956655112) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027448463) (lf 9224416950041839468558) (lf 14027448463) (lf 14027448463)) (lf 13724918087124272185396) (lf 6346436645261274316816))) (node (node (node (lf 900812294652502148) (lf 9371864810638310735902) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416622757) (lf 1157540563961659428) (lf 12416622757) (lf 12416622757)) (node (lf 14564368537) (lf 9003056034351061729318) (lf 14564368537) (lf 14564368537)) (lf 8523833439)) (node (node (lf 82209907429036952849072140) (lf 7600896323561772761134) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091037) (lf 7748272096877392019464) (lf 16980091037) (lf 16980091037)) (lf 17114587343) (lf 3227943)) (node (node (lf 981886983818403978) (lf 9371864833728054919240) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14564270277) (lf 9076680866765797359628) (lf 14564270277) (lf 14564270277)) (lf 2056427) (lf 3211631)) (node (node (lf 92919941079177) (lf 1157503178955145228) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448465) (lf 9002758790178584969242) (lf 14027448465) (lf 14027448465)) (lf 69826975031351) (lf 7600959357463881646096))) (node (node (node (lf 1207006484530167821) (lf 6715398561528040243240) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639143) (lf 1157552658723962918) (lf 12416639143) (lf 12416639143)) (node (lf 138003542139083) (lf 9076897070334237114436) (lf 138003542139083) (lf 138003542139083)) (lf 2105593)) (node (node (lf 14295670937) (lf 8855392014166615818286) (lf 14295670937) (lf 14295670937)) (node (lf 516145) (lf 7231871349203642138632) (lf 516145) (lf 516145)) (lf 2105565) (lf 3506491)) (node (node (lf 86441664369572614550798350) (lf 9150666037728258162766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 120410416455883) (lf 7453178238191565750286) (lf 120410416455883) (lf 120410416455883)) (lf 1135035764260307116) (lf 3309943)) (node (node (lf 19998916652) (lf 1157562552583929868) (lf 19998916652) (lf 19998916652)) (node (lf 14631469267) (lf 9076743924857162055706) (lf 14631469267) (lf 14631469267)) (lf 66528440393833) (lf 9372026936926361485336))) (node (node (node (lf 7526974222789667537028) (lf 7600959370658021179432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622839) (lf 1157552661139882058) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 9224480056511715786868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293453)) (node (node (lf 117659959279768) (lf 9371864822732938641460) (lf 117659959279768) (lf 117659959279768)) (node (lf 9445588753034933305504) (lf 6124958620587021942796) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2007269) (lf 3457353)) (node (node (lf 1351717) (lf 9298276037806919712880) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 7748380186566983991310) (lf 121509793849541) (lf 121509793849541)) (lf 7986913395) (lf 3506557)) (node (node (lf 385039) (lf 1157560353694859278) (lf 385039) (lf 385039)) (node (lf 14564368581) (lf 7748515306650433257508) (lf 14564368581) (lf 14564368581)) (lf 69827377979451) (lf 8855220867485170778140))))) (node (node (node (node (node (lf 9463472261) (lf 7527172387765978988572) (lf 9463472261) (lf 9463472261)) (node (lf 104465417232526) (lf 1157516374034399258) (lf 104465417232526) (lf 104465417232526)) (node (lf 1540282755513507922) (lf 8560199067492894195748) (lf 1540282755513507922) (lf 1540282755513507922)) (lf 69827243499579)) (node (node (lf 1171471) (lf 8855364989270316662824) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1157552661676752978) (lf 1531963) (lf 1531963)) (lf 8389369941) (lf 3440913)) (node (node (lf 10330573028833030774792) (lf 9150485880549023481910) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178126521434181) (lf 9224011624975863758860) (lf 178126521434181) (lf 178126521434181)) (lf 15369543845) (lf 3342667)) (node (node (lf 160532187643941) (lf 141296773898254) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912724033677) (lf 7748515294555805351950) (lf 114912724033677) (lf 114912724033677)) (lf 8255332435) (lf 6346364587667236257808))) (node (node (node (lf 1188989886728962057) (lf 7600842271570151194654) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879653521) (lf 1157560354500165658) (lf 11879653521) (lf 11879653521)) (node (lf 8120901717) (lf 9076680881059448520742) (lf 8120901717) (lf 8120901717)) (lf 68727732084797)) (node (node (lf 783713206245908618) (lf 9371765739143089799212) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 7231754255613330292744) (lf 8389107765) (lf 8389107765)) (lf 8523604055) (lf 3408159)) (node (node (lf 120407194837147) (lf 9298086856935755857978) (lf 120407194837147) (lf 120407194837147)) (node (lf 15436726472) (lf 7231871351402665394188) (lf 15436726472) (lf 15436726472)) (lf 128108608430249) (lf 3539297)) (node (node (lf 100067236446375) (lf 1157536164036034568) (lf 100067236446375) (lf 100067236446375)) (node (lf 7583965263) (lf 7231862351899992031258) (lf 7583965263) (lf 7583965263)) (lf 139104664330421) (lf 7600833256674315042832))) (node (node (node (lf 10403045515) (lf 8043744273325080887326) (lf 10403045515) (lf 10403045515)) (node (lf 1482917) (lf 1125990077601628196) (lf 1482917) (lf 1482917)) (node (lf 67626341195859) (lf 8560199085085080240196) (lf 67626341195859) (lf 67626341195859)) (lf 1153061709118619838)) (node (node (lf 97316510998665) (lf 7600959373956556062766) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341855) (lf 7231817306008113594376) (lf 8523341855) (lf 8523341855)) (lf 761945) (lf 3457321)) (node (node (lf 10478164998020239958042) (lf 9372026963314640552008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15638143177) (lf 9076743917160580661260) (lf 15638143177) (lf 15638143177)) (lf 16980517069) (lf 3441009)) (node (node (lf 128104984289417) (lf 747686058225090572) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027399313) (lf 8560172040397571784730) (lf 14027399313) (lf 14027399313)) (lf 140204444672215) (lf 9371927853336512643088))) (node (node (node (lf 112710479093899) (lf 8855220874082240544808) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577388711) (lf 1157562554328760358) (lf 16577388711) (lf 16577388711)) (node (lf 138003676356811) (lf 9076743951245441122378) (lf 138003676356811) (lf 138003676356811)) (lf 3285391)) (node (node (lf 98966516727940) (lf 9150548926545760272430) (lf 98966516727940) (lf 98966516727940)) (node (lf 1564833) (lf 8560172030501967134728) (lf 1564833) (lf 1564833)) (lf 1712289) (lf 3473729)) (node (node (lf 14966579343) (lf 9150666041026793046100) (lf 14966579343) (lf 14966579343)) (node (lf 981897982156300426) (lf 9224065669270903930894) (lf 981897982156300426) (lf 981897982156300426)) (lf 8523472943) (lf 3506553)) (node (node (lf 11879686285) (lf 747686058359308302) (lf 11879686285) (lf 11879686285)) (node (lf 64327135158341) (lf 9076897047244492931098) (lf 64327135158341) (lf 64327135158341)) (lf 66528306077785) (lf 8043492070646436053020)))) (node (node (node (node (lf 1155205) (lf 9150566931048665137180) (lf 1155205) (lf 1155205)) (node (lf 3288719377) (lf 1157536165243994138) (lf 3288719377) (lf 3288719377)) (node (lf 16577667287) (lf 8560235096289913225252) (lf 16577667287) (lf 16577667287)) (lf 13946306040905085960250)) (node (node (lf 43433863667727) (lf 9150566937645734903848) (lf 43433863667727) (lf 43433863667727)) (node (lf 8254873627) (lf 1099005863232700520) (lf 8254873627) (lf 8254873627)) (lf 8389369885) (lf 3391763)) (node (node (lf 1269787) (lf 9371900852629469298742) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 7453178237092054122508) (lf 117111478853765) (lf 117111478853765)) (lf 2023655) (lf 3227987)) (node (node (lf 125906229502117) (lf 141303753916449) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832738445) (lf 9224281842053018107918) (lf 14832738445) (lf 14832738445)) (lf 64329148440629) (lf 7379400270195359711248))) (node (node (node (lf 110512261111941) (lf 8043600158137004769310) (lf 110512261111941) (lf 110512261111941)) (node (lf 1523892) (lf 882795697723179044) (lf 1523892) (lf 1523892)) (node (lf 8120901657) (lf 9002920926362240368678) (lf 8120901657) (lf 8120901657)) (lf 16980599029)) (node (node (lf 927837191354310794) (lf 9372026947921477763116) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107373) (lf 9002641686692668473352) (lf 12685107373) (lf 12685107373)) (lf 14967070935) (lf 3195173)) (node (node (lf 102815008776331) (lf 9298140900131284402234) (lf 102815008776331) (lf 102815008776331)) (node (lf 57729796874309) (lf 9002758782482003574796) (lf 57729796874309) (lf 57729796874309)) (lf 132506789159081) (lf 3260771)) (node (node (lf 1384489) (lf 1098966828892192776) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 9002749782979330211866) (lf 5436448785) (lf 5436448785)) (lf 1117027413064843444) (lf 8855220860888101011472))) (node (node (node (lf 1155085) (lf 9371927861033094037534) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 909818394999078950) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 8560235113882099269700) (lf 67626072694859) (lf 67626072694859)) (lf 2105473)) (node (node (lf 7674638256168252833928) (lf 9371864819434403758126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325179) (lf 9002704737087451774984) (lf 17114325179) (lf 17114325179)) (lf 106390194915959185433296928) (lf 3309867)) (node (node (lf 12684861595) (lf 9371900864724097204300) (lf 12684861595) (lf 12684861595)) (node (lf 128106595131529) (lf 9224416948942327840780) (lf 128106595131529) (lf 128106595131529)) (lf 16980418733) (lf 3178869)) (node (node (lf 8560081976655523119240) (lf 1157536164304470028) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6107603027) (lf 7748542322750639390746) (lf 6107603027) (lf 6107603027)) (lf 140204310192311) (lf 8043492068447412797464))) (node (node (node (lf 112709673787525) (lf 7379517376979811090472) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825639449) (lf 1157552660737228868) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855771) (lf 9224416983027188301898) (lf 138003407855771) (lf 138003407855771)) (lf 3449251)) (node (node (lf 116560313417860) (lf 9371927869829187059758) (lf 116560313417860) (lf 116560313417860)) (node (lf 2105533) (lf 9076707886164538376200) (lf 2105533) (lf 2105533)) (lf 1925349) (lf 3178821)) (node (node (lf 270365) (lf 9372026971011221946454) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 7748371179367729233934) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 3244411)) (node (node (lf 1433647) (lf 909815644944941070) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 7453232293481722200100) (lf 134704738771155) (lf 134704738771155)) (lf 136905775554793) (lf 8043537106642709839900)))) (node (node (node (node (lf 1613957) (lf 9372080982320913285148) (lf 1613957) (lf 1613957)) (node (lf 7583703081) (lf 1157540563290570778) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 9003056033251550101540) (lf 16577650899) (lf 16577650899)) (lf 1144052860663447770)) (node (node (lf 87420906365067) (lf 9372026945722454507560) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819325083) (lf 1157562558757945448) (lf 12819325083) (lf 12819325083)) (lf 14832853149) (lf 3473689)) (node (node (lf 6107144219) (lf 9150666024534118629430) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276696404100) (lf 9076491715581447454732) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 66528037642313) (lf 3473749)) (node (node (lf 1368103) (lf 1157503178686709768) (lf 1368103) (lf 1368103)) (node (lf 5302214671) (lf 9224317870850037137422) (lf 5302214671) (lf 5302214671)) (lf 68727329169461) (lf 7379409277394614468624))) (node (node (node (lf 756688309946753156) (lf 8043681222930297585694) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 64325524299813) (lf 945846087204503585) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564384921) (lf 9002956955159259398182) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345000124)) (node (node (lf 44531361898509) (lf 7896026214343152943150) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091061) (lf 6124958618387998687240) (lf 16980091061) (lf 16980091061)) (lf 14967038159) (lf 3326245)) (node (node (lf 837756402579759242) (lf 9298276008120105762874) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12101532535098593321028) (lf 7748515293456293724172) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 8855486620552901755048) (lf 3211625)) (node (node (lf 57727112224777) (lf 1125988426656464904) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448525) (lf 7453232287984164061210) (lf 14027448525) (lf 14027448525)) (lf 69827109511255) (lf 9297996761853464100880))) (node (node (node (lf 42334217805837) (lf 7527046293573482151976) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396180759832100919) (lf 945847189870624806) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 121510733439179) (lf 9003056050843736145988) (lf 121510733439179) (lf 121510733439179)) (lf 1056881)) (node (node (lf 12147990681) (lf 9150512897748741242926) (lf 12147990681) (lf 12147990681)) (node (lf 17114325151) (lf 7231862342004387381256) (lf 17114325151) (lf 17114325151)) (lf 2105567) (lf 3506485)) (node (node (lf 8117414157133615939724) (lf 9372081008709192351820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 181424653697099) (lf 6051225688587089690638) (lf 181424653697099) (lf 181424653697099)) (lf 1135039063198040236) (lf 3211639)) (node (node (lf 163831125229612) (lf 1157559254048997388) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410953392339) (lf 9224281848650087874586) (lf 120410953392339) (lf 120410953392339)) (lf 1117028512710705334) (lf 9371864807339775852568))) (node (node (node (lf 112711552835717) (lf 8043618178033072422952) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639513) (lf 945866983227408458) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 9224416987425234813010) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449)) (node (node (lf 14429905055) (lf 9372062977818008420398) (lf 14429905055) (lf 14429905055)) (node (lf 1450145) (lf 9003056017858387312648) (lf 1450145) (lf 1450145)) (lf 16443580645) (lf 3293509)) (node (node (lf 1319069) (lf 9298276025712291807322) (lf 1319069) (lf 1319069)) (node (lf 12249052440094493409292) (lf 9224110705267177717774) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16175145169) (lf 3416479)) (node (node (lf 3154436111) (lf 1157552657113350158) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319301) (lf 9076545771971115532324) (lf 134704470319301) (lf 134704470319301)) (lf 9445854496202495295672) (lf 7527046286976412385308)))) (node (node (node (node (lf 40133852274697) (lf 6862963501421172195358) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 1157559254988521498) (lf 11879702673) (lf 11879702673)) (node (lf 2023639) (lf 7453367402570055188518) (lf 2023639) (lf 2023639)) (lf 1135045110511911098)) (node (node (lf 113811198713999) (lf 7527055302971760164908) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 1157562559697469558) (lf 4094124077) (lf 4094124077)) (lf 14832738461) (lf 3440925)) (node (node (lf 50031738740763) (lf 8043699252721969889338) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503909065) (lf 7748371178268217606156) (lf 15503909065) (lf 15503909065)) (lf 1621361844068098120) (lf 3408225)) (node (node (lf 161631833489447) (lf 1157516372826439688) (lf 161631833489447) (lf 161631833489447)) (node (lf 14966972619) (lf 9076897040647423164430) (lf 14966972619) (lf 14966972619)) (lf 13724936101522781667380) (lf 6420223621556246741008))) (node (node (node (lf 900812294652559497) (lf 8043708244528061857822) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1515701) (lf 1044925284308811812) (lf 1515701) (lf 1515701)) (node (lf 16711885001) (lf 9224416963235979001894) (lf 16711885001) (lf 16711885001)) (lf 8523833407)) (node (node (lf 82209907429036952849072136) (lf 8043618181331607306286) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341815) (lf 9076437670186895654920) (lf 4228341815) (lf 4228341815)) (lf 14966972575) (lf 3260711)) (node (node (lf 981886983952621706) (lf 8855365006862502707272) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15638012101) (lf 9224254819355742208012) (lf 15638012101) (lf 15638012101)) (lf 1925323) (lf 3244399)) (node (node (lf 128104447402149) (lf 725164211797442572) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432137) (lf 9076545766473557393434) (lf 14027432137) (lf 14027432137)) (lf 13798732086666477846614) (lf 8043681215233716191248))) (node (node (node (lf 86321394720907) (lf 7379481348182792060968) (lf 86321394720907) (lf 86321394720907)) (node (lf 1564855) (lf 1157559255793827878) (lf 1564855) (lf 1564855)) (node (lf 121510733373595) (lf 9224471022924181962820) (lf 121510733373595) (lf 121510733373595)) (lf 2105585)) (node (node (lf 12147990661) (lf 9150539919346505515054) (lf 12147990661) (lf 12147990661)) (node (lf 466993) (lf 7453232278088559411208) (lf 466993) (lf 466993)) (lf 1810593) (lf 3350935)) (node (node (lf 10551960982613844549646) (lf 9298239990318203011150) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 113813212455051) (lf 7748326143371455447054) (lf 113813212455051) (lf 113813212455051)) (lf 1135039062795190444) (lf 3408249)) (node (node (lf 19998916654) (lf 725164211931660302) (lf 19998916654) (lf 19998916654)) (node (lf 14631485651) (lf 9224317877447106904090) (lf 14631485651) (lf 14631485651)) (lf 66528440393817) (lf 9372080980121890029592))) (node (node (node (lf 7527046280383705464964) (lf 9150485872852442087464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416622761) (lf 1157559258209747018) (lf 12416622761) (lf 12416622761)) (lf 1810525) (lf 3326221)) (node (node (lf 14362787992) (lf 9372026952319524274228) (lf 14362787992) (lf 14362787992)) (node (lf 1613893) (lf 7231763265011608305676) (lf 1613893) (lf 1613893)) (lf 1876165) (lf 3162443)) (node (node (lf 29140078370853) (lf 9372063014101892137072) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980293) (lf 8560036925811680657422) (lf 13758980293) (lf 13758980293)) (lf 8255348851) (lf 3539325)) (node (node (lf 3154436111) (lf 1157562552718147598) (lf 3154436111) (lf 3154436111)) (node (lf 14832804037) (lf 8560172045895129923620) (lf 14832804037) (lf 14832804037)) (lf 68727732068411) (lf 9371729701549977747484))))) (node (node (node (node (node (lf 1122437) (lf 8043699236229295472668) (lf 1122437) (lf 1122437)) (node (lf 855780697969049742) (lf 882794047985975322) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384979) (lf 9002920925262728740900) (lf 14564384979) (lf 14564384979)) (lf 67627683373115)) (node (node (lf 25840603766799) (lf 9150512894450206359592) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254890043) (lf 1157559258746617938) (lf 8254890043) (lf 8254890043)) (lf 6241820701) (lf 3457297)) (node (node (lf 10330573028833030774792) (lf 9371846809433940754486) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178126521466949) (lf 6051225687487578062860) (lf 178126521466949) (lf 178126521466949)) (lf 16577798375) (lf 3457357)) (node (node (lf 160532187676709) (lf 88521021857818) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432077) (lf 7748542316153569624078) (lf 14027432077) (lf 14027432077)) (lf 2007157) (lf 6420151563962208682000))) (node (node (node (lf 84122371432581) (lf 8855220868584682405918) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686377) (lf 1125988427864424474) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 9224254833649393369126) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672658288700)) (node (node (lf 927828394321764490) (lf 7527172396562072010796) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094009373) (lf 7453115184498247565320) (lf 4094009373) (lf 4094009373)) (lf 6376054815) (lf 3440927)) (node (node (lf 102814874558603) (lf 9371873833230728282170) (lf 102814874558603) (lf 102814874558603)) (node (lf 15436792008) (lf 7453232280287582666764) (lf 15436792008) (lf 15436792008)) (lf 136904835899593) (lf 3162467)) (node (node (lf 126455515512999) (lf 945844441561317384) (lf 126455515512999) (lf 126455515512999)) (node (lf 5436465169) (lf 7453223280784909303834) (lf 5436465169) (lf 5436465169)) (lf 1135043461982748884) (lf 6862972500923845558288))) (node (node (node (lf 13624270987) (lf 8855419026968287068190) (lf 13624270987) (lf 13624270987)) (node (lf 16443154597) (lf 1157562554194542628) (lf 16443154597) (lf 16443154597)) (node (lf 67626341195851) (lf 9002920942854914785348) (lf 67626341195851) (lf 67626341195851)) (lf 9445881521099733975230)) (node (node (lf 7674566190327676371080) (lf 8855337970971087274030) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325111) (lf 7453178234893030866952) (lf 12819325111) (lf 12819325111)) (lf 761937) (lf 3162411)) (node (node (lf 85837127663781805736280076) (lf 9372062992111659581512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14564270217) (lf 9224317869750525509644) (lf 14564270217) (lf 14564270217)) (lf 16980517037) (lf 3457393)) (node (node (lf 128105521160329) (lf 882782497342234636) (lf 128105521160329) (lf 128105521160329)) (node (lf 16174948497) (lf 9002893898167406329882) (lf 16174948497) (lf 16174948497)) (lf 140204444672183) (lf 9372026932528314974224))) (node (node (node (lf 112711552835723) (lf 9150368779262130241576) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825655849) (lf 909834887673495620) (lf 3825655849) (lf 3825655849)) (node (lf 138003676356763) (lf 9224317903835385970762) (lf 138003676356763) (lf 138003676356763)) (lf 3318163)) (node (node (lf 116558702772356) (lf 9371909855430677545006) (lf 116558702772356) (lf 116558702772356)) (node (lf 2105535) (lf 9224254817156718952456) (lf 2105535) (lf 2105535)) (lf 9445732885817342951584) (lf 3506497)) (node (node (lf 8191210140627843104910) (lf 9372026969911710318676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1053955576194228362) (lf 6125057700878335901710) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 201219084517422) (lf 3187075)) (node (node (lf 11611185293) (lf 1157516373229092878) (lf 11611185293) (lf 11611185293)) (node (lf 12544200349672429731908) (lf 9224470999834437779482) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 66528306077753) (lf 9371657643955939688476)))) (node (node (node (node (lf 11074117765) (lf 9298140883638609985564) (lf 11074117765) (lf 11074117765)) (node (lf 3288703017) (lf 945840589646340122) (lf 3288703017) (lf 3288703017)) (node (lf 1777879) (lf 9002956954059747770404) (lf 1777879) (lf 1777879)) (lf 139105067032763)) (node (node (lf 1215997190170869775) (lf 9298140890235679752232) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11585104751533025091610) (lf 1157559260223012968) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14832853205) (lf 3375385)) (node (node (lf 2080612379) (lf 9371909859828724056118) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 7748326142271943819276) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 3277139)) (node (node (lf 1026915284316102788) (lf 630578723279699976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8117504253868195217548) (lf 8560235084195285319694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867093) (lf 7600761199080276983824))) (node (node (node (lf 110511187435657) (lf 8043618172535514284062) (lf 110511187435657) (lf 110511187435657)) (node (lf 1523894) (lf 1157532867380150308) (lf 1523894) (lf 1523894)) (node (lf 14564384981) (lf 9076707902657212792870) (lf 14564384981) (lf 14564384981)) (lf 16980599005)) (node (node (lf 1187857) (lf 9372080991117006307372) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 9076428662987640897544) (lf 12685107357) (lf 12685107357)) (lf 14967070927) (lf 3227941)) (node (node (lf 120407194820747) (lf 9371927876426256826426) (lf 120407194820747) (lf 120407194820747)) (node (lf 57730333745221) (lf 9076545758776975998988) (lf 57730333745221) (lf 57730333745221)) (lf 136904835670185) (lf 3309923)) (node (node (lf 22542605918217) (lf 1157559253780561928) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 9076536759274302636058) (lf 7583965257) (lf 7583965257)) (lf 1135041811574325428) (lf 9371729694952907980816))) (node (node (node (lf 24740957921293) (lf 9372026940224896368670) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 1157536166049300518) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033349713947) (lf 9002956971651933814852) (lf 50033349713947) (lf 50033349713947)) (lf 1056895)) (node (node (lf 679963) (lf 7822347324439237607470) (lf 679963) (lf 679963)) (node (lf 12819292335) (lf 9076491713382424199176) (lf 12819292335) (lf 12819292335)) (lf 1827037) (lf 3326251)) (node (node (lf 14832345243) (lf 9371927886321861476428) (lf 14832345243) (lf 14832345243)) (node (lf 8560262142083443753096) (lf 9076897039547911536652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15369609389) (lf 3277173)) (node (node (lf 8560118005452542083208) (lf 945844441829752844) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7718215763) (lf 8560199061995336056858) (lf 7718215763) (lf 7718215763)) (lf 1144050661371723990) (lf 9371729699350954491928))) (node (node (node (lf 95118293082253) (lf 8855256902879259574312) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639541) (lf 1157559257807093828) (lf 8120639541) (lf 8120639541)) (node (lf 138003407790235) (lf 9224480033421971603530) (lf 138003407790235) (lf 138003407790235)) (lf 3482023)) (node (node (lf 12282224793) (lf 9150666020136072118318) (lf 12282224793) (lf 12282224793)) (node (lf 1515697) (lf 8560235080896750436360) (lf 1515697) (lf 1515697)) (lf 1925351) (lf 3195205)) (node (node (lf 270361) (lf 9372081014206750490710) (lf 270361) (lf 270361)) (node (lf 44535388921925) (lf 8560027918612425900046) (lf 44535388921925) (lf 44535388921925)) (lf 7584161873) (lf 3342715)) (node (node (lf 401455) (lf 1157536164438687758) (lf 401455) (lf 401455)) (node (lf 14564368595) (lf 7748380198661611896868) (lf 14564368595) (lf 14564368595)) (lf 9445854497302812360920) (lf 9150341751067296202780)))) (node (node (node (node (lf 13221798021) (lf 6346436652957855711262) (lf 13221798021) (lf 13221798021)) (node (lf 7583703057) (lf 1044923634571608090) (lf 7583703057) (lf 7583703057)) (node (lf 1761491) (lf 9076897052742051069988) (lf 1761491) (lf 1761491)) (lf 1144052860663447738)) (node (node (lf 96216999387275) (lf 9298275998224501112872) (lf 96216999387275) (lf 96216999387275)) (node (lf 16845889723) (lf 1157560360539963508) (lf 16845889723) (lf 16845889723)) (lf 14832804045) (lf 3490073)) (node (node (lf 50031738724379) (lf 9372026953419035902006) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839556) (lf 9224065668171392303116) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 66528037642281) (lf 3359063)) (node (node (lf 30239724216359) (lf 725164211529007112) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989263) (lf 9003056021156922195982) (lf 6375989263) (lf 6375989263)) (lf 13724936103172250681428) (lf 7526983229984559317008))) (node (node (node (lf 900803498022609028) (lf 7600977379558972555294) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1387172460931514421) (lf 945846092506480676) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14564368585) (lf 9076743931454231822374) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 26939175854089) (lf 9150404811357684154414) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992669) (lf 7231763262812585050120) (lf 12684992669) (lf 12684992669)) (lf 17114587351) (lf 3162407)) (node (node (lf 981871590655615114) (lf 9372062984415078187066) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12101532535098593320968) (lf 8560172032700990390284) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 9150634525732254580904) (lf 3309929)) (node (node (lf 89464347826477860678582280) (lf 1157562552315494408) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448521) (lf 7748380193164053757978) (lf 14027448521) (lf 14027448521)) (lf 69827109511223) (lf 9371783738148436525072))) (node (node (node (lf 1206988891270283277) (lf 8043555127638289121320) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1515703) (lf 1157540564095877158) (lf 1515703) (lf 1515703)) (node (lf 138003542139091) (lf 9076843027138708570180) (lf 138003542139091) (lf 138003542139091)) (lf 2105599)) (node (node (lf 14295474329) (lf 9298086850338686091310) (lf 14295474329) (lf 14295474329)) (node (lf 516157) (lf 7453223270889304653832) (lf 516157) (lf 516157)) (lf 1826977) (lf 3359031)) (node (node (lf 34636696870927) (lf 9298140911126400680014) (lf 34636696870927) (lf 34636696870927)) (node (lf 181425459003467) (lf 6125012664882062114830) (lf 181425459003467) (lf 181425459003467)) (lf 1080992568731861164) (lf 3252619)) (node (node (lf 163831125229612) (lf 1107974028415385612) (lf 163831125229612) (lf 163831125229612)) (node (lf 119861130461395) (lf 8560235090792355086362) (lf 119861130461395) (lf 119861130461395)) (lf 1144050110474928310) (lf 9298140881439586730008))) (node (node (node (lf 112711552966797) (lf 9297996775047603634216) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 1157540566511796298) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 9224471042715391262824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217)) (node (node (lf 12215107736) (lf 9372080992216517935150) (lf 12215107736) (lf 12215107736)) (node (lf 2105521) (lf 9224470989938833129480) (lf 2105521) (lf 2105521)) (lf 15638241477) (lf 3342661)) (node (node (lf 1319065) (lf 9372063002007264231514) (lf 1319065) (lf 1319065)) (node (lf 114912724082885) (lf 7231871352502177021966) (lf 114912724082885) (lf 114912724082885)) (lf 16174948529) (lf 3441021)) (node (node (lf 385063) (lf 1157559254183215118) (lf 385063) (lf 385063)) (node (lf 14295916741) (lf 9224119724561060380708) (lf 14295916741) (lf 14295916741)) (lf 2056315) (lf 7527055294175667142684)))) (node (node (node (node (lf 40134926016521) (lf 7527046288075924013086) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686313) (lf 1107970178647597082) (lf 11879686313) (lf 11879686313)) (node (lf 8120901719) (lf 7748515307749944885286) (lf 8120901719) (lf 8120901719)) (lf 1144052309766652090)) (node (node (lf 96217938911371) (lf 7600842279266732589100) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094124061) (lf 5239505895649074839560) (lf 4094124061) (lf 4094124061)) (lf 16980353181) (lf 3473693)) (node (node (lf 6107389979) (lf 9371864826031473524794) (lf 6107389979) (lf 6107389979)) (node (lf 15503909071) (lf 8560027917512914272268) (lf 15503909071) (lf 15503909071)) (lf 1621361844068098088) (lf 3440993)) (node (node (lf 161631833538599) (lf 882794046778015752) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893197967) (lf 9224470993237368012814) (lf 13893197967) (lf 13893197967)) (lf 139104933028053) (lf 6420241635954756255760))) (node (node (node (lf 9597722763) (lf 8855364983772758523934) (lf 9597722763) (lf 9597722763)) (node (lf 16443187381) (lf 1157552658589745188) (lf 16443187381) (lf 16443187381)) (node (lf 16711884953) (lf 9076897053841562697766) (lf 16711884953) (lf 16711884953)) (lf 8523800671)) (node (node (lf 79724190736521) (lf 8855274920576303972398) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341791) (lf 9224011622776840503304) (lf 4228341791) (lf 4228341791)) (lf 17114587295) (lf 3309863)) (node (node (lf 1286173) (lf 9150512912042392404040) (lf 1286173) (lf 1286173)) (node (lf 13490495625) (lf 8560199054298754662412) (lf 13490495625) (lf 13490495625)) (lf 16846250187) (lf 3285391)) (node (node (lf 128105521160359) (lf 1157509776025010188) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948557) (lf 9224119719063502241818) (lf 16174948557) (lf 16174948557)) (lf 13798732086666477846582) (lf 7600977371862391160848))) (node (node (node (lf 95117487743115) (lf 7600842277067709333544) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499303) (lf 1107976778603741222) (lf 1499303) (lf 1499303)) (node (lf 122610245066955) (lf 9224480030123436720196) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 14295474309) (lf 9298113871936450363438) (lf 14295474309) (lf 14295474309)) (node (lf 96718788214909369626001440) (lf 7748380183268449107976) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105561) (lf 3375425)) (node (node (lf 10671579279) (lf 9372026966613175435342) (lf 10671579279) (lf 10671579279)) (node (lf 120410282221707) (lf 8559982882616152113166) (lf 120410282221707) (lf 120410282221707)) (lf 8523751503) (lf 3424633)) (node (node (lf 1417261) (lf 1157509776159227918) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 9003056027753991962650) (lf 1744981) (lf 1744981)) (lf 66528440393785) (lf 6346391615862070296604))) (node (node (node (lf 7527046286980976582794) (lf 9371846801737359360040) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622837) (lf 1107996569813041226) (lf 16711622837) (lf 16711622837)) (lf 8389369947) (lf 3211535)) (node (node (lf 14362787998) (lf 9372080995515052818484) (lf 14362787998) (lf 14362787998)) (node (lf 46734412161093) (lf 7453124193896525578252) (lf 46734412161093) (lf 46734412161093)) (lf 1876133) (lf 3195211)) (node (node (lf 1315079681447624741) (lf 9372081028500401651824) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14832738507) (lf 9002758783581515202574) (lf 14832738507) (lf 14832738507)) (lf 7852679251) (lf 3359103)) (node (node (lf 855780697969049742) (lf 738678859909857306) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416773) (lf 9002893903664964468772) (lf 16443416773) (lf 16443416773)) (lf 68727731871803) (lf 9371765730346996776988))))))
set_option maxRecDepth 524288 in
private def p23651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c52e866d0e8a15cc0f88201117100b6244802d0a4a13c2016c6570912197432c85551a5e242c32d891912362a3c2c8802d11f134be27885251211242e32b865d122e196c48c8515120e145c43985130912138c26f82f705e60b9c115802d09d613f427f834f03960064018803303561ec43e88171042e0ecc13a842d020e1a4c3368685017a0214102402d8cba196417b82f30aaa154c0c481d3005a000c0338d229213196c32c82f705e613c42d485110312072a452c53d09de13b432e865b0cb2138c2998531031234bc2ae448989da195c32d89190cb2246c32688a502f6004c48588f903261644152826f0a8608e448486d3091219b43bb862a92170914452c90b0a7a13b432e865b0cb2138c26d82f705da07ac2ae838f114a0ffc2d348a59aae2292485c53d001a32844854d59822e17fc5144d578a7613b432b865b1232196448d84e305f20bdc17982ed05ce163c2c8890d11f2036c07080e3045e1f443ff829b02de09d4216848d055204340a2869b0cd61a4408380191a86354406681d30f62006c4394d55869e074c483802110e5354e54b8a6f1532160418186ed89d21bb43b387269aa3195c32d89190cb2246c32e84e309b60bdc17681eb0aaa1574277853d0a620e3c18485a7121a163c4524d4f8cba196427184db09fe005c2aa855d0a7a0e3a485c6570cba245c27184d505ee0b9c10283a31172158c48548a593aa195c17b82ed148207ac0f188a49a9b0a641174d4b8a06333a6a4c0450279351e13185d09a8b0a6409a4d438082000a6a0c4e309be0044002834e8ccf196432b86670c2934fe20b83289a7b01140014d3b8cae12ec2734129892a04a40aa4d39859604b40b34d37890212846954d35843e06240e44d2b9a560522699c2e709aa059a093c127000534c627c8190906712bc69688329a5f0c2424b838e9a5b123c248831699131b8416f48c589d232240ec4833876e0cec27348239066022c0448822906720cc04388c48e4b06240e946738ce61c92695c4cd0d361dd438e407782ea127403b81548e271dd438947218ce21c84266477f8f021dfa694cc13089e302a693c53b0ab514be29785f49a4b14ec2ab49c3843e0acc0c489c19386270417d4d23843e0acc0c481ea948b291452382fa9a43052411c869d0ec21b4a68fc4f309e1347612280e4998f0d5466381da997f32fc35c4ce989d233a40cd4d1b8552346a340c0930d761d5c3404d1b8ca2123416f81490dc234663ba869a9a2f0b7c3a387490dc934563ab876c9a27331c1ab4c9b8afa13a2331c663193534460f681dc9a1f07d40ee4d0d993e2872685c245032134260cd8d07830a341666d86b699c300fc67046698cd21b3a681c6cf0606340633486f699ff0d6466381dc99fb19a4360467f8ed619fa67dc41701fd245632e865b0a32146c48a4ccd8016000a65fc76b0e15329e66684e894031d5c38041d78cb2195c29d86150a76196432b8667194e075c30b49bf8cd21ad20ebc19505ce0bdc100828505e6075c63e81dd0d8e1b2c32f86630d561cac27484fb09fe13cc5438a3b150a072c0d881850b1622420ebc28509b6135423984fb09fe13cc0eb80cf1401075e0fb865d0cb2075c0ef81e30ab20e0406789be83af075c36386cb0cbe198c355872b09d215fc65f8182994f329c67bc53b09e1329e333853b0cb2195c2758617050a33dc63f86cb0cc61cac6538cfb150d339e32e865919cd33ee274857b0a1a2a2267bc53b0cb2195c30b84eb0cb6329467b4cf999b61b1a67bccf50afe033c50e4cf5850a3232679c0e300051c4638c871099e313a4396870f8e7e1c3a677c1df19db07dc0ec4ceb89d233a635c876b0e51339e1be855299cb06c40c24ce383fa067a333c53b0cb2195c23486670c2d3386008800299bf004c0764cdd87ea169a66dc7670d5519e63b38678998333041ab4cd9990e1c0266bc65b0cb20fe42d34cd5817e00fc0544cd183b632f60ef85548ccf32f4275865d0cb2154c2aa828519a2198c357872b0ccd330e28b8a7a8ccf11041b68c7f0d9a199c381835703be13ac32d86590a1a2a042848c9f14fa16a466782311466330c0c04cd38b7623d2668c6cb18fd333e32d8659048e16a2666c72f199733141ac4cc98e56327a65ec285197a13c2663c6cd198b1c643814cc3946606c453d4cc18e0613a4333872e995707dc6558c7e997b065417382f70402196c32b84fb09fa13fc2798cbd0ba209340fb8c84997b32f463f86cb0cc61cac65f8c9f148606c45494cbf948206c45474cbd997e29c465e8a6e997f0bcc17b81950396224432e8659197e2a5c54981f718fe219443486c70a2a163c32f86ed060932fe448865703ee31fc43586c90b6e198435c8198997b15ec64648918cba196c32b8899112215844334cbb995a08ba65cc357060e32de37e8cb58ece1bb2659c65b0cae10542e74cb1849a08ba657c4e309aa105c1ec832901fa03fc1d180a101b2000a656c24d033d32ae36486610d72066a654c65d0cae23a4476855f06b1329e32d8659194b09242d44ca3800a328601f8002993f15ec2744c9d9906077264dc6cb03b532662748c8903b9325e3ab86ca992b15ec649c66319231cac2744c8f882e0f72646cc7f191713a4644c6cb190f1d5c3954c8598fe067c641c6c919031dac35c4c7f83ee077263ec1f714ad) (ReplayFast.packedGroup 6 0x145c29d88a513122a543128779003206e4361866d0dc61d1416f857303f20e941d988cd12961f0404e82048ef3017c2ae865d0cb215640c68553114a196c32b895312a20624441851709c60be417b80cd13561f0400d80db0fa91da62ae805f0cb219742ac86570cb6254c4a887690312063444185530a2e13bc2998a8e8abb017c2ae86590cba195c32d895312aa138c17c82f711f601bc2c889d50ed213fc2a981910a7614f454c87b10ef206ec06689af0f8202c469e89f68ef3195c17b82e7040229740fb88cc8ed3196432e875f8ed215623a3c30302af07c40c1406f8cb6196427d85a880bf196432e805f0cae254427184d505ee0b9c03784fb0aa614f46518205074623342b1894a80df013432c865d0ab2017c00c874700de157432b865b12a625544a882f9151e262c28a85171276220c018803300061f043ea8041007e018c10b82751a6628744fb88091a36055c41d47478cb6195c4a9865912aa16442c788fb129a038406d88090faa05b424682a9029210b413a81070cc31a6c3ba869080bf196c32b89530cb22554330859100be23ea330c6590cba15640f3865b0cae254c4a882f705e601bc0e988830a2e2a3c27d85530a7614f42d48a950cc201043d8406f8cb219742ac804d0cae254432684e309aa0bdc173851309e6154c29d853d0e8e202403787c102e2085c1d985730e9619c434480bb010a08141d188cd0116252a3a3c6570cb2255432684db09aa0bb4173816d091a0aa4315877b0ce21a840a3810d053611dc48f8117129d198632c865d0ab2196c32b895312aa25443268273042a145c3af806f1012123415486610c5613243bc85730cde1d1a3afc65b0cae254c32e89510a2e0854139855d0c9a1f0403d83b30ae61d14336875f0bd61094070894c80bf196432e8559009a157432b865b12a625542c7894d01c2036c40487d502da12341548149085a09d434d866b0d22041c3e8888300361f0402f80028fa3195c32c89550cb6254c2c7894d05e619742ac81e701c22024154848d0c9a05b402681490d4219c43bd86290aba0bdc0e984f30aa614f46a187b18bee195c32c895509b6135417682e7053611dc48f85ff129d157632c865d0ab200343d845598aba13b42ac47b180261da617b82ed03d51d960f385548ec70bdc17987438396074435ac009000519962808489802a0c5a242c00d0005035e0248002805b195c32d89190cb2246c32682ed05ce242c01684eb09e613ec2e8898915262a3c2ef858f0b22177448688f901c2036c3ff822f0fa2123415480d7020e1a44335869b0ee60514314810d0bee0a6a06bc6570cb2246c32d8919005a13cc48584fb151e163c486859111f213f426f80db0fa213fc27182f705e600646aa402d9216122432b865b1232197448b86591236193426f84db0aaa154c0168485098a13242128429085a243448387d1061210042c380d70ffe0aa43158773021219ac33287430f62085c2b94485805a197432c84890aa6195c32d89191236193426f84db09aa12142c3858f0b22243447c840101b603841be87d10ffe05bc24682a90d6a19ac34d8773028a18a40868473122611442298a768d6b195c32d891904ea05bc3488102890b242c32b865b1232197448b86591236193427182f905ee12143ff816d091a0aa4330862b05ba09cc13a87730ef621cc3e8866b0ce21d0c350857302920ebc1d9804d120e1ec401980cc890b197432c84890aa6155448586570cb6246448b864d0d6a17ac3ae875f0eca19ac33686710ee61d1434b84850fa205bc08380190cca1ec435ec217076615ca242c6590cae246c32680d701aa243447c8485054b0a9431546b584ea09bc3e880d511f11986154848d0bd618ac3ae84cb8eea1dca180cc8b03b500b632b865b123200b443982730792197432c84890aa61554485891b0c9a198448683010d6a1af42f5859111f2132c3b186650f62006c06d87d08ccb138c17c82f70cc91d8e32e865b13561bd628485328997195c32e8917042a196c48c82731216193400c81b90d861b14336866f0e8a1a542b984cb075e0ecc08389070f6200bc3e846bd8cae196c48c8489083e10a44878907063a13c235ac6570cba245c10a865b123209cc32c84890aa61554485864d09c60be417b875f0ec619b433787450d8a15cc0dc83b300321ec4332c073019919862c78425090a17ac1f487130eb90c06016865d0cb212242a9836d0aaa077c48586570cb6246448d890d06020fe41fb8a8f14da164429cc661060d0c0632b890d0cb624641b6865912361974299850b0a0e14e41958309060208c42c885a914ba199c6a943018602292c66b866714de29cc64d87270cbe1aac0c343018602198637b89bf030d00b666b802c8a4b34140ce41f18d66060638c86f4805b195c32d8919005a241c214865d035a1964244855306da15540ef890b123607c447c818909e208bc14285250b1e24341fb80db01c21f443ff8661147e29b40c086b51a020c1a330c6590cae246c154848d0cb6246413a816f091219742aa818905e6142c69a8019020e1a44335869b029201346a84525951e142c2838a5d152e199c54c819d0b021ae435e86610cca1da43ac860d0b86110420183dc83e3195c32d8919120e10a432e8917075e1964485891b0c9a0bdc173859104de2a3c2f585310a16)) (q (ReplayFast.packedGroup 6 0x129e08e8a28824b196432b81248897196432b84db09aa11dc29d8616884b145c13983b19a2e15ca187c33f00710b76059865b0cae24dc28b887885b7045c088884c84d7195c13587fc85b3299450282c3851a076a135c6590cae23dc4768d59118504a608b8a2881a70cfc01b40b3919a0bb433084db05f2195c32e80b31026034c00382c302aa19644bf8003024e04a449989730bfe2a64092c53b0c35034e161866101a604944ea40d381a6198432b865d0166204c32c865b04d60b642d583ff129a000a16cc6570cba02cc40980e1101109ae32d865901ba037c2d5412581a6195c32e84e305ee0be433080cd0f8e0b0c26d82ed0166204c0aa89af016227dc022826b002a0e3c29e839f06d60494053426b8cae197417c866109b60bb405988131a7a0552069c6570cba138c17b82f90cc203343e382c309b60bb4059881302aa23344d789d5016227dc1358045112a006c3ed80d300050b0e32b865d0166204c32c897f0cb625f42c78591149509ae32b865d09c60bdc17c8661019a1f1c05c82ed09b602cc40988cd02aa19644bf865b12fa348c47e8591135e275405889f7008a000c00981ea81c707ac2aa40b98cba19642ac40b38cae197433082f705da02e405981eb115902ce32c86570cba25fc246816d016619ac34d864d0cb625f43b982a511fa0aa431588730b1e259c07182c30cc2138c17c82f703be013c3e380c9000609ac187894c858702e432c865d0cc21d7a137c505062909ae32c86570cba25fc154848d0c9a136c26a82ed05ce011402385550c5214ec23b829b19b102e60bd80b30cd61b4432c86570cba25fc154865b12fa02e412288fc8473011c00140b98b2209bc11c40b78552123405ac16d029102ce32b865d02da196c4be869101661f6c2168275020502ce33086570cba138c17c82f701661f1c08480cc8167195c32d865d12fa0b0c4b6841f0e3a1a9432c897f091a05b4330864d01660b64135802d01de042442784a7099a057405c80b5132102ce3ae86570cba02cc47e865b12fa0b0c4b6841f016e1b8432c897f055205b432682df12a617a42dc802d01de213c15f8229126502de32e865705ba084c1088895115a195c32d865d12fa19344a98109016e17aa161c6570cba02cc47e875d0dc219644bf82a902da198432d897d0c9a138c17c82f701e203cc427802d04d60b0c16f89530212036c06689670f8e109410982110bd6225445680b78a261c92059c6e10d4a1a4432c86570cba25fc154816d0cc2196c4be864d09c60be417b826f0ce21f6c1d884c3083e25b407880f3109e00b416182df02ba021406487c7016e197432b82db01660574078884e816f195c32e865b12fa0ec42148945083e25b426186910ce21f6c13786e10d4a19644bf82a902da198432680f101e6213c01682c305be057410980b7112a00cc4c843b18cae196c32e897d04de19644bf85910c9a1d742f586910ce21f6c38e87690a26195c32d865d12fa09bc32c897f0b2208c4154848d02da04fc330864d09c6136c26a82f905ee0bcc08480cd0f8e014402f894f128a1ec41d881d3099a05ec0098cdf000608e44a686d307ee19b434e8777028a189c086844b1a01253e27184df069e005418480ec8ed3144c32b865b0cba25f4137865912fe1644154848d0cc20bdc1798769021205ec4c881d3036a2252338c26f02da10b408146618cb2195c32e897f0cb625f402686710fb605bc21682750cc200344a780029a5f28642ed8a249a43196c32b8d1b8a1e2462362c6950e921b12487c16f121d337632d865919b91986409848d10e6198408148a585f200fc4524d018bee11d44b94cd9926617fc4b94cd789ee14c2525c96701c223f24c5c4fb19ad257e27c85308ce30134006865d0cae19644bf864d0006253c409816d091a0aa443986a10ce21dec31589538cb2195c32e897f0cb625f42c7859112ce036c47e49518f021b5a4a7c6590cba01940318558929b197432b84e309b60be417b82ed071e0d7c023804906ba25cc06481551a66257c3e38813109e022408989de92971c8c34b493b83ee296a48fc1f71495246613285d090e70aa40a442a58b220a92404c65b0cb213ec2d347b18cba195c3d8851510e51ec632e865710122512392c2f705e61c9238dc5170f611aae266815b0d461c6a337c66f0d0d1a8e3c086a28cbf1aac32f87278e4e13a248bc4fd0911244e20b83d8921f041c3308148921b1dac3aa490785f206ac07b809f120d242e17c832901f20284483c1211a65017627182f905ee0c9401b805d0132032247dc65b0cae351a47cc25f04552336124806e9173196c32b850d0ba122960208d329107042407e487f8086000a439c51b112920ee28181909013145c43f47ff8cb2195c32d89810cba25fc27184df069e252428a801d13551f5632d86590cae26042dc896e8ccb0ffc33245b38b6613a23e8c34d062507c60f881848f8306bc52d47b1803626aa3bcc00500051da60b68d208e8b10b4083424b8a06092c00981928abb138c17c82f7006203320c6c4f90cba196c28581bd0a65062630b8a94813b13a466c835480bf197432c82f705da156402f809d1a9607aa04ec05f0cb219742ac82f705da1da40f586570cb6254c32c89550b1e25342ae805f0cba15644a8864d05ee0b9c0bd8189031a220c2a98273042a) (q (ReplayFast.packedGroup 6 0x25e44aa835f071d048e32e865909c6136c17b82ed009204060f5838f0ab103be038802f0cb2195c17c84d505ee0bb417381671a86000c4dd8121102a07ac37040718cb2195c32d82f909c6135417b82e7020201c41a480cb0f92048c097816701e203bc48d85d30faa26cc058869113b104be017810100e20d2417982f7025e06e60e4814389e60b6a097c6590cae214408084e305ee0be4038834901961f2404489630632097c07f4123805e0bcc17b810100e20d2432b86590fba138c17c80cb0f920cf409781b90036226c0e481950162196c4c0842d04ea05c426a82e704be040c48d80f70d1e1a4c0b387810ec2043436b869d04a20b5c15e81431272048c40a412f8cb2195c32d89810fba10b413a810100e20d2427182f705f2032c3e481710a12135417383c9082e34fc081896f01f21a3c0b387810e2e1014250897908d60e8a083c00d01d501c632c86570cb6260405980710a2e226c01782f705e6072c28882e704be08140d54071820200bc32c865705ee0bcc51f80710fba04244d581d3020e1f0444d40718cb2195c32d8981085a01c2083c02f119a2a3c32c86570cb6260417b82f30a22348412f8a93035217740e986d100e304bc00c8071020d04be01786590cae196c4c080b305f2138c17b82f30196074c37a41078cb2195c32d898104ea2624059864d1356041c3ed86970e461d2c2b941018cb2195c32d8981016625241d785150852040419b86fb0e921a5402e8989025e1f7413a8106825f195c32c80b30cb626044a485150202017408489aa80bb196c32e85090a6213dc19388cd09be136c20b81b90802001c08480e700ba000a080c6590cae2524017865b0cba0be427182f705e6006406587c9003e226c0e98509007313cc298402f8cb2195c32d898101660be427184db09aa0bdc009802f01961f2401c800302022524263851513ea02c44e9826f1a86010c3698a84820306f40808039119a196432b865b1302197419582650a1213e419e8533035a04bc4fb89eb004a19dc36e86f7060a164c12288fe825f197413284f90cb61424299833d025e0cac0de81010cb2195c00980030072138c17b82f9005e032c3e4817b05ce02c420f88a510a207fc04388f6883f06b446686590cae196c4c082f305ce272c4ea80250cee1b7437b8303060a0db42c980b9138623fa132c12f037a196432b8013000600e427182f705f200bc06587c90cb6260405984df05e60d3c0e88505113606440c7851701b627d418b80b100ce274a097c1bd0cb2195c0098003007202cc27182f705f200bc06587c9076605c4466865b1302193426f84d505ce06341a786c5063225bc20f826502ce048409680ef025e205449c85d312f20a7c34280b11a6d0996282818d037a196432b8013000600e427182f705f200bc06587c9119a196c4c080b310a203fc13286850162021c47b81a1113606440c7851701b6274c03383168d8b063428881bd0cae196427182f705f200bc06587c9119a196c4c08963065203c420e885101121a164fb89f50bb627ea0dec6590cae004c001803909c60bdc17c802f01961f243ee801d0036252444d86850a2206f43ff872506321ddc0d089070d891c9648586c581ce0394184872501711a1632b865909c60bdc17c802f01961f240b8865b130210b413a81030d2e1c8c3a580390036226c05983b3042e193417981d10a2615ca01cc02f0072063427c8685067a131a342c0390a1206e420b88cd135e197432d8533035a26743af89b30af61f54264cceb033909ce39884e88373268446689af0cb2195c26f84db135201ce20083e512d100e646689af0cb2195c32d898101660bdc17989ab0a2e176c44d89b31a360742017c17b0cb2195c32d89810166006401c87db00e600c4017889b0fba145c13981b902de10b4362810680e7233432c86570cb6260405982f705ce01cc28b889b03761a1452e84c913ed1a1632b86590072196c4c080b300e6145c44d80330fba06ec3e4817100e21f6c00c82f705ce179c2f281070d261d8434280bd040e07ec47b475d80a225523a2c89b00661d143ee41b984e606e2039c0390692004c03981bb021200d2039c9f50cb2195c17b82e70eb900e600986590cae196c4c080b305ee0b9c4a48515098e27d4039803903761d7652d84c983fa1f1a039c4c70cb2195c4a4801305f2138c17b80c904de1324282807284df004c27184d5082e000c1918043074501ce009826f062601840398cf30325132605986590cae196c4c08515119a137c26d8a6d080225a432c865705fe1d744aa44c78cba196c284895e80e3006432c86570cb6260405982f909c60bdc26484c707660eac3e48955019200c4017807300e2013444d87dd115e205413982a7121d1d1613a87448fb702cc32c8657042a085c44d80310f911f1e10388f68eef196432b89630166158c47b47738e961c8c3444769842e0ecc05d410582de04123afc65b0cae141c2e7475d80c2000a38dcd4100051bd63e4871b11351b8602788ae8da729ec2398a19089e25e2368c0330fb91a8600380028d3733cc2d3469180821212338c015000519b620b80f88cd7002c19f83128cc3140466e462b87be169a30dc7230d4117ae284834e85b7197432d86f4823b0b6c4088803023a1f9a16dc2db1062044c49745e9805203322c7c2490459) (ReplayFast.packedGroup 6 0x1c0438187570e321cac36681db03ee0b642878689199e07ac03a8002825307dc094435d8cb2195c49089270bf22492091c4ef09d6197432c865702461854347812306ba075c22481298a22293a091c4ef09d6197432c8555089204a4024812303f62a0c042842905ee0be4271804101920b9c10284ef09d6197432c865709b613540ef81d90aa61b2c1c787570e560ebc2868a810c7223643d78405011234e441444058cae00bc47685ff11850ebe0248a8309b613542388661193629f2094c4ef09d6197432c81290aa90cd62af87ad0112209a135c8a10abe227a094c123010a13bc275865d0cb204a419a842882531a4c17682e705360be409180851a660bdc102865909b6158c02181550d2e09ac09483af11ae234420288ba825309ac32e81290abe23a234bc1fb02451a562c08c908ac70bb4173829b05ee048c04282050892012c03185628d2713bc275865d0cb2136c26a84770d1f0d7c2a9444989de13ac32e86590aaa048c27784eb0cba19640ef855306da112433bc3550e061c6436684a783f60762224c395024510162fd84a6824710140918677008a011c2888a4f03ae19dc023803f09b60bb402284050246283417c81550142195c26a82e7053611dc541811d0c7214345404123872213bc275865d0cb20d4421480450a2215541a884ef09d6197432c81df0aa60db41aa87030e321b340ed81d9050a048c22446898d120a3454e8c9f15311a266868a248853138c26a83a2880b13bc275865d0cb210a433b8555008e011401f84ef09d6196432b82f705da077c0f5840503ae185c52782850a1e076c6678a810d96325453e4405808e011450684db05da0be401f81550cae135417b82e7053611dc54185630402027c2024563941a2a0c14684db09aa11dc32c85630c722a042878a4f03ee1a1e45e85f91181158e32b80b304d6158c4934677885227bc02489df05f234cc26d82ed0086055427784eb0cba196432b82e70aa60d7c30a89fd0536047431c850d13f510a627784eb0cba19642148554894306ec0c7442989de13ac32e86590852019c2a9442983be0d4427784eb0cba196432b84e309b60bdc17681eb0aa60db41c784290942185c30a82850882174e68981da89430bdc173833709b6011417682e705360be40aa865d09d61964277855306da077c2b987030e321b34250457386a2136c26a847706ae0d54094c129098f15942b180b282531974135855f117e1fec302812889430bb4173829b03b208bc12f844983ee0b62214c3510cb6195c17b82e7009608141ae89fd08520d5c22689f30cc21424288850d13ce27ec34281f70c7223d2214c4eb0e021c0c3ab87190e561b340ec81f713ce143c66789fb193e27da20fc7ab0f7e02343cb4405823a143c1f3c63915010ebe32e8657108220fc2b0882486bb13bc32c86570c2e04cc30a43378a22080219ac35d0aa50bfe41187ba85af12c432542bd916e334c472426f8d721cec3aa819904cb159c28b85be84a3097411782cb01ed08ee1de849109cd070e2d284990c6906f632c827f0b4217c20abc2fb047607aa0a4c2a90c5104be00584f70fa1049627e8312817b13f418b40b985fe0ea41ba4071802634c202ec17100a2122c0a4403187f20f6a017c031001a3284017403180e2001c26d84e300ba00c41c78239005d00c605986570cb225541d580710cb6260432e82f705da0b9c2ac81eb09fe154c277853d01721f2405e8031038606ec4a482010a2a24ec47b40bd80ba196432b865b130202cc32e889b0a66145c09740b980e2006401780850cb2195c32d8981016619340b88217017a1a2434387230e921d2c34a86bd0a2a145c3a2894880e3017432c86570cb62604059865d09c6137c17b82ed00e2255405c81eb024a13fc1a78553129214f428a812f94f629b41b889d2824b144c32b865900e2255427182f705f203343e4817100ba00bc04280b30cba193417682e70ab213cc35e81eb0aa61d2c0c6853d0e46080434488f70ed2247c1b881f7149d01c627182f705f2033402e802f0cb2197426f84db05da0b9c1c780470a7a0e7c05482010a220c941a784f3031a038a02ec07305fa00bc32c86570cb62604059864d05f2136c26a82ed00e225241d7851508520cd44c486f90df61d843a4871f0e2a0174670800313a601140238a1902aa29ec40a8141099a11244bc847307920fdc1f3896880bb002c00b805c8247112c0924071867e0bcc17b86570cb2196c4c080b300e2145c44d81d100ba037e12288f880e300bc19f805d002e196432b82f909c6136c17b82ed048a338400180cd13a601143e48155102a253c3ae405d805e196432b865b130202cc17b82f305da074c44d8517147e33844e981eb03c622ba017c6590cae196c4c080b305ee0bcc017807100ba01cc4fa85150a2e252444d833f03a501ce32e865b0a120cf466b405d80e2233432c86570cb6260417c84e305ee01cc077868501be1f24065801906920172077c50d1965037e038898501661934289812301be03bc02687690ee61af206fc3df005e01c44f189eb0cb2195c003800d01b2037c4ca89bb0fba205400e801b009e055c1824123922601ce03889eb119a27dc32c865709be136c03989f281df196432b80ef10a2000c03889bb005e196432b82f909c6136c176812302aa277c40a811300a2)))) (q (q (ReplayFast.packedGroup 6 0xc3437c42f985f2138c17b80cb000a0322360c5db0b8116e632e85b90d82146c28b893c8d83197432d895b0a3224fa35cc1b3033916ce0718417005911d632c8657089311a430a44298e7e1d62185c00301b203e2071c0e303131444284871681c700a428881fb0852021417382f7040e1434284812309de06241858449152618341ca8a8106d6075c07144498a1214442868029010a0b9c17b8207085207ec0c485b30617196c32b8a5b14c2183435c844881c70624014851103f6021417382f7040e1434284812309de13ac32e865909c6137c17684750b662a4c137860d072a2a041b380031a820c2c1a7800901c5183632e865b10be235428b88d28b670624014851103f610a4201808505ce0bdc103865b0cae00b41268ce30d821b74398860d0d7216cc47a46b98cba196c2da855f11dd183632d865711b216d446a44758cb6195c52d8a6114ca18e4224c0b311ea145c4354189805214440fd84290806021417382f7040e143428484ef0cb2195c1c8831b04de296c549802d049a067c36086b90dba1dac3a086c90ad6343c31c8285031110a628882f70a12048c17987430851075e23781d6885300a428881fb010a0b9c17b82070a1a142409184ef0cb2195c26d84d50e4a0c7c18e826f14b62a4c542858308920e5453d836b0c1a185c23a822f000603d4214460d88820a1436b8d0f08de1b3c54a86dd0c721dbc30644498a1a1424549851114b600a404282e705ee081c27786590cae112446c47258052021428882e705ee081c286850909de196432b88e70da2296c54984498c72112454a426f8cb609ba2dcc65d0cb616e238fc1ad19d11b5e17682e703ae0a6a224c4490c2d09be13786d710ce145442e46878d721dac36486868e2f048c3b14715848a08b2381c24504551c0607c8027804e029237dc65f030d1be6003834e8deb08c42d446e18cba196405989710bf624a2365c7570e7916ee2c086390b751a5664086ee8bd31bb418345bb8c1a15ce649876c81f7036c07d4027801a0be427182f7004d09be32e865b0d9501de4b088d50ac2256a014c50d0a22195c277865900ee185c17b82e70ae6080414c81d7140a29842f4865709de196430b829903ae142452d86150882048c275865b08d2293c3b18029072209bc1ac82290e0216a43ab8cc914b900a609180030a12138c26f80a9082e0f641918029061a0d3a137c65709de196430a84410c2e0a1432e865b07220c6c18f8cff0d2a0cdc2b085bb04dd17a60678a568ae7195c277865900ee185c4f384498532075a1f3c65d0cb619641f343378cb6195c05987b1066e14644a3426f8b6e25aa03bc5110bd201dc17b82e704021424286844913fa27d44f389fb0dc207dc2c08639049a15cc1374449824613bc1cf844906d51b8628685090cb6195c4fa89e713f607dc31c802d016623d418e851511951b4632e865b0da11b5e28b851911911b4e32c865710d621a42fc88628d9723bc432851b118d17a617682e705361b2c2f446d191ca218428b88e28bd317a417682e705361af6131822e8bd30bdc173820105da0a6c03b86570bd227f435e89de8bd3048c27782f909c6136c26a82f7073e0dac1b380a908ea105c001832300da17a2365c25f045d1b16367860d0dba1dba35ec28d13ce27ec0fb863911851a7639684e8804f009c06646958cba196c34a89151206145c48246958cba196c43788710a2a21b2214c123085208b203bc0770a221a5234bc285045d1a562868a4f03ee0bdc17382011506048c32d8657150218e405988f50a121a5453d40778a1a01da349c8bf0bf623c2344c6590cae236446b86858bf617e467f45b9910a221c28a887a866f196c32b87b111310af60fb8a6480ef144403b413d8c7215aa016c65b0cae00b203bc077027a1a12016c2bd005a16dc2da88b4805b195c32d82bd005a16e447342dd82be02b209ec2f705ce080434483370d26160416e813d050a326234ac5170ec621aa349c2f705ce0804344833705ba04f414281dd0d9a1c643818ca9089a323c54442dd8d261c0438187570e321cac36682dd03b91a3e3b5873a866f0bdc17382010d121a3c17b82e7040213bc275865d0cb21a543ab86cb0e021a4c19b813c8d271104224839106b11a3e0fb8a608d13142453281f7153a13ac32d865905ee0bcc17682e7152a1a2409e828503ba1b2c3ab86af0e56327c54c85a91a9608c46728a448d1329940fb84ef09d6197432c844108920e441ac87030e321b34343ccbd03b1112609180ad02621122342c2f705ce27f44fd82050c721a140fb851113cd1a1605984ef09d6197432d86590cae23d428489f50d0a145c43589090aa9180e54b8a890cc229c2224c123089117f6675819e8ae71dac2b1c72909d11126116815f000610a606e813487cf25ec449851b12850ebe30285ff005d04f6091815f02790cde1428cd085bb13a4094c6030bfa00ba03bc12900ed068e1ae89590bf6255a03bc4db09aa11dc17682e70536196403b8a83141a0a3419b8a7b03461a1c20241a385ee0b9c10081a30a1e0f9c16e433785ee0b9c285850704022a0431c840480ef0bb4173829b09de13ac32e865905ee154c2aa836d00ee077c0ec86cd0e321c0c19b857285b30db41ab412983da0bb4173829b024613bc275865d0cb20bdc09485530aaa0db403b81df0ae6) (q (ReplayFast.packedGroup 6 0xa4278853b0cba196417b82f305da0b9c1c98a9d0af6176c139869d0e4e22b44df866908521a3404e85bf06da156433581df136e07643988561148a147419588728727197432c857d0756263413986690bba131c456839303ba179c2f2828b0ade17ec2af88f08adf1934059802f0ae215bc31186250ce517762748cc504e619a432e8659013a0d641b683af102a15621d5c57d0bb618e40fcc5bf08521a720f7c0290c9a262453d8a93152a160431c869d016600bc21486230c4a16fc2e185df0bba100c0f78391065107be2c08c910d9613a4662809d06b204f41d5844703f207bc339482780e6196c32b88f501660bdc17985170a2a21ac41388ca91bf22f4444c5fb11d5146e32e865b066e15844b288890a36250246dca8507ca2a3a467c65d0cae238446d855f119d22c620e83288abb00a4023839f01521574192459191ba237c2c888b091cb07ec4fb48e3831600240a1834e91af00a4469c25f0355234629281829193158c3738522918f07ec0fb89e684d7197432b826a917f077c0ec48bb83ee231245bc36d0ab122d60dd81a68267196446b865711b20bb417385fb0bf222ec468829b0266000a457c4fd005233da456c4c70cba196c32b88ef0abe23d2455c1dd050a185a454c4ff0aa518ae31583049147196c32c86f50309040632e865909c6136c17b82ed020109ae454826b114522a6263865d0cae22a42b088aa914b14f4021838106cd228629e868681c7038c137489f83c61b3a361c4fd0d85226627f84f0912b14f41b3471b807e1c6a449c27b0be5221e00080c9018e089401d4885893621ee157815490f3123c23b4873802e0c4a438c437085e0c8228fc5db0a3d21be116822b10db0a141268c84815b02b40538869843a03320d2c25f0349219e662835490c72c2401f8b568f8f0f7c3e3471f83ea1c7a430c46d07b9217e00b85051a1521764e889cf05f5214650a8a1105f5213e2ed8522904b0f942ce45998bb6166238fc71f104921061b6866a907f005c2828c97140207641aa81df0722064c192827d104f0cfc0e84825831e077c462481583be076a409c247045520462018328900704fc02d47ff8656100c193476f8ede1c123fec3570882323a3fdc4eb06491f9e33487408fb714241924083882e34fc19383b7064e0f741a2878080ff020c000807e8fab187430b82d305ad1f4613d85f08f8f11041ed47c1865606b43a346638cc61aba3dfc24d0b7d1eee01f84848e9b07d43a68d0e8f6332442748a0103020d5c22083db07be0c1a3d6c33d06251e5e20b83268e3b0cac38e478188ae1184273477780220c4a3a5c3f507b1096e64884e9140206043a540c1879a0c1a03cc0c100f106fe28581bf04b606a23bac67b00b51dce1b6876282a304dc0ba815109cd1ca664887290e4d1dbe33481d88edb002c19f83148ed70ce419247698a120cf41924767835e060a3b0c5090ec11d361428cba8db7324464b874d03b91aa635482de851f0a3c0ac86a90db51d8e00a83128ec30cf419345358a6a14c414084330be11d7e0678bb28ebb33e40ec47598212001c01d4757996e0d523aacc9103ea325c0ec474f835e33a23a6c1230bf91d2e18383cd06ad1d260fa81d88497077c12547458bb6166a149c29304591d0e1c8809c8dbb141436e473f887e03aa39ec28503b51cee05880588e6b08c42d6473384921c6238ec71d06491cc60da81828e53325c66d87288e5f06ac0d481ed035a1cb60ec872b99f2060a394c18303b206b40f681a68e4b176c2b1890d0b811c8e12687028e3b0e441aa4719853208b236ec0170325120e0ed82850905193e6488c9703b61bec320c2850acb08c41164483845a10961188186842b085421241578566055a0b6c16d1a550cd62b28334861f002c18740b9890602e20a4c65102910a9632982a48a5f196c297414782da051a0a2c16d028905c63278640817705c405d410382de040a313c6510c4d18a632886288d531c8c354467d8dba19f233dc7190cf519d638c86748e0f1d2438346d98ec21b620b5c77502d503463c080d08e2f1cfc3a746e78ed61cd2372c7670e991a363b3873289d31cbc27444cd8e3a133216fc6e705bd1a2e37282de81a31a2c068416b8d1a03420acc16b02b1056e0b5815a82bb05ac0ae42d78cae0b5a0e1c65903851be60078d4e8dc705cc69c40cd82f20332063c179018d032e0bc80ca819305e4064415582ea05522bcc65d0af11b0e29e8ce68beb196c2fa464b8cae192a2f9c65b0be517c632d85f08bdf196c2f7416782e6059a324c6570c91191e32b86468c8b195c32246438cae190a31ac6590c6906de0db82df0dc61d8436146e98c421872339c2df099a19cc37446df8dbe0b7a375c2df0dd61ba205fc15f014d01f601f80bf00f91b5e0d8819c85bb011416e420989d2321c39e420384060b8c10446cf8cbe060a1aec24d0455068e1ae83af03451a5e01488fa8d1302cc32e86590d11068e32c865703451a2649185fb12b91a1e01484f08d07057c6a44681800a350a2dcc3e5060916ce340819e83131c6434140298312144401440e3898e16e2014c0e305ee0b9c014808503fe13bc275865d0cb2142428681fb14b62a4c2d9824d0d0e067a186ca810d122a72091c24d0d2d038e28982f705ce00a404281ff01c6048c27184df03f609bc18e800307b2) (ReplayFast.packedGroup 6 0x161c00786c30a7a197432b84df09b61854234835b0802156446e81df0b2a1bea0cbc14309e600a4007853d1132196432b82f705e60bb41738697148615ec1398c910cd21b2c51f85db115a01dc1cf89e303f6077409e82850c2e29120a1c8a1001d038e2bd86c0819b07f40cd405f8cb619642c8402d8afe0f941e9400f8052138c26f84db09aa0bdc179802d019a003c29d88d7032e068c0e48143069e13c427d840100be0e8c46380e3119e236c536405f819a00b432b8659001e14ec30b861509b613540cb84730262040402080a500be350a0d1c6570cb2003c29d861509b613540cb8473005a03343408100832f235c32b8659001e14ec30a8441005203bc3338a61149e04cc2788c9109f615ec52e400f819a00a432e865b05ee0bcc00784f305b614c41a488d70391003e066800f148e00a432e865b0cae0bdc1798a95032e29940e581f7036209bc432889110d6157c30683190b9e1b442da8a9c832f003c0168a73019a291c54180290cba196417b82f3034e06b40e981a309f62a640dc84e90e4e1ca40c08cdb03be06140cb8558837315ec2bf8a9d01de2a2a0d1c02d019a040401481a7035a003c5398a471506197432c81a303720db42ac81df03061abc64b81d903f6328c4fe41b9801e00b453980cd148e2a0c08081b90de21bdc50089bf06aa061445188ad0b162a620dcc02909c61354181832b064a328c1d141a38052069c0d6865d0cb213a439387290302336c0ef81851146156454c819786da0274183859311590336007802d0052197432c84ff09e214ec5398a8300da13a4139818119fa065c54a80cd034e06ec4db833106060db41b8855903ce276a066c00f09fe00a4278853b00da00b41398cfd032e033464b8a830cba196427184db05ee0bcc53281f703b2077c2ac86f906da0e3c0c7871f013a07444fe839119a9065e16d818d035a29940b7c1f703350336007802909fe13c429d8c9100db033454e80ef151615fc03641338cba196464b8a0106b20d5c2638026819b15ec036cd4b153100be39581da804f01ac0ec400f819a00a4036800f11a6231a007c02709c61354066806d074605bc01786390bee197432c84db001e157c47885f911d211c409880ef066a27ea007c02909c61354066806d07460c9401386390bee00b4099830d00d222e4130800e82df18e42fb84db09aa05bc0cb855f03460c340778470832f197432c869282df131c2b08688819b009c2fb865d0cb20bb4173829b089603341d785f91262158446040cd8cb21b842b082bd117901b601680450006017c059406b83be22da02fc4e305ee01aa013c5f7005a138c17b82ed05ce01b414d802700be34f40b7806b80d6040400480cc80d7197432c806a82df17dc17382ed00da0a6c013805f008a02ce0af80a480bf00a427184d5074634fa017c4e305ee032417c8d42804f17dc17382ed00da0a6c013822909b61354238802d005200bc022800300be0c9c34880698cba196427184df09b60e3c08088e30ab1017e022800309b6135423884e305ee03d4052813700d2001c066402f8052138c26a83a3065201dc01780b30cae193412f80f301ea231c3e7882911da22cc46c816f085a12a423f82a5074a132c266402789b617dc26a847105ce0bb4036829b016600b4014865709c606ac11580270746231c2b7832511da2364007838f0756017c0a1886b06a6330a013c15f008a34f401380f6801f0bdc1798041000635040078005037101b6117825f032d01ae035806d0ab10eae32e865909c6136c1c78d230ab1065e1d585f70052138c26d84d5032e07dc202847708e234fc20b83a3008a057c3808d3c832f00a45308a4f0b02065c52785f70cae136c26a847114ae101422688c7125e1a0c1468a04875717dc26d84d501de09842388405098e07dc63e8a4f0b0a17721c9c6ed06090af62b0888883df332c36641979a7e0e442ee402d89fa00a4278853b00e6196c32b84db09aa0e4c0d585d1005a29ec5498a95127618e46578471150a1134476402d80520e4c0d5865b0cae174427e84f10a7601cc32e8659005a2a0454e8a6103ee209c0cb8a970afa1774139855f0cd223c42fd81dc832f298454e84db09aa0bdc17986611a9611c41d58a42805b00a41c981ab09fa13c429d807305ee0bcc0168197104e18e454c8a651a96291c0e581b1112216dc42d4197872600a40d584fd09e214ec26381f714ca293c2c085dc805b196c01486570ba206ac27e84f10a76176c2bd88ad03de15c42b18077115a00a40d5807305ee0bcc3478197005a04f418c8a83192209bc0e5883f06da21ca0cbc90d0dce00a415e81970b7a177e3ff85228ae314ec53285dd149d0af631c82bc80ef22b432e865b0cae01da2b7c8ad0cb6138c26a83a3118e23521c9c69707250eae0e581b10da50e4e12681ef09fa00a4278853b0cba196c32c839315322a742d486611a9608c45458a470b061bec0ef81e30ab20e2c4ed439389fa00a4278853b049a07bc1c982fd0cb6196426d84d507562a5c30185a90cc2161422685dd045211c437084c70abe10121d5c6390b0200a42ee869d072210a440885c28727196c32c84db09aa2a045418a7d0b0218e42d486611a9608c41148471146610140fd86fb13de078c67089cc83df13f401484f10a7601cc0f7839315020eac541439389fa))) (q (ReplayFast.packedGroup 6 0xbe4079803480d701ac02f809f00de29ec0778a8e80d7017c04f806f14f601ac3788a6d0cb6196427d862a81df03bc013406b801e07b432e8659192e28040ec806b06a903be2bd857f152603bc542418d80be29ec00781ed03be079c0ec89d30d9a0dc4433406f80de0db432d865d005213cc299800f034606840c6805f0cb2195c0dc8a69145e1cbc0ef85550a761744539844904de09aa0dcc65b0cba00a42798533001e068c0d0818d035a017c32c8657066a077c2aa853b0ba20a9418186f10dee060464b8a01137e228c0dc8207150229f42bd84e883732a640dc84e8854b017c17b82f305da0b9c5198a45054a290a19ac00f03da340c0ec430d996a1b1a037c65b0cba00a42798533001e068c0d0818d035a196432b85590aa6077c29d85d100de0cd402f830d150228cc2bd86ce861b003c0f682f705e60bb417381d90d8e336c0c18a45061a290a224c05f14d229c4539830d8af609aa037c30d001e0bdc17384f3040a00fc32c865b0d3601ba19ac0290e5e2902186c05f020206340d1409f8d2e017c32c865709b6135419a83c9013e14ec186440587ca0e4a0bec1b1030634140cd413399fa1ce2013c00f03da197432c8273013a19a4013409f866a027c54e858309b6017c1e484d508e205f400781ed05ee0b9c1028273192219a409981dd089e0a143418a28866b027c19a8a8b080a262c54c4405813e0cd454e817d001e07b432e86590af6176c6488563192e1b9c48681d90a4614740ef81ad0ab20db404e82f90abe1efa19ac17d0a260cd21d7c1ed19310cd629d800f03da00a432c865705ee0b9c30b8615050a110427884fd057a33fc1c883250e3608120bec09f00be00a45408a830a7605f42bd8a7d03af13ec278417d80be075c534809f150614ec540800f03da00a432e86590cae0cd453b86670c2e22645278285146613c427d8a7d0bb605f40c08303060a0db41ef855907b2077c20181d50d921b1c4868cdb0b82061c1d5c24d074b08c4115417d8bb60a1400781ed00521b3439b87510eb6148c0d681a9049a170420181d507b205f41ef8744866b017c29d86590cae136c26a83c9061b185c30a829908e5075e04f805f115e2a0a04fc1d7013e0c3414282fd066a322c1a9cd11001d0c3617e833500be0d4c1358a810bb618e4186435b8ede0d521a9c2fd066a017c00781ed04e609ac3348a7d117e197432c855906122022186c65b0cae24dc094830d0cb6195c49b81290ac6243465885be861b017c186409f813e075a186c26b1501027e26f84e30a26068c0078069069e17dc02f84db09aa0bdc17682e70006081401f8045013e040414d847702aa06ec1a9830c8347068c007406980be350403443538cba196c32c8353075e17e449889350a2e21da1a9c6590dc20d4c28b888f0bf621d21a9c65b0cb225d42fd892a866b15f4137430d919a0c3432b8139023a34bc50e430d8cb6195c4bb83af126d0be601482f705ce06a410042db8cba196427f8764857b017c32e865909c6136c1c788a90201075e02f82bd00520c941c8857d0cb6195c2ee81d685b313f432e865905ee0bb42ac8873024a00440f542bd80be233453e8a97054b160413541d783ae2a02137c5810b0a180a135c4e904e633143348207801e07b432e865903b207740ef83af05b215620ebc5db0c72251a0d1c2f705ce08020a1c00f03be07b4462405f8d86050c0eb8a7300be15f400781ed114213cc10386390345081e5368563121a1a3c014856b07220ca420181a30bb616f20ebc1430d8614f40eb847514d5075e361853d0cb2195c30a846f019e28220e9c46b191d050e45084ff00be003c29e81ed00520bdc1738205008e0e7c452832506520d9c1b5832b08060db422083030de21bcc64b870f005a34fc17b82f305da0b9c51d885d00ef078c0ec405f80be01dc00782f705ce074c1cf820702860e440f68c910d9604f46908a9683a7003c17b82e7040a017c03b853d0d8629bc014804706ce0db4192832b0606060427485810b0a2a5c0778a86832f1b140ee41438052196c32b858112322a5a02fc05f00ef14f427d868680bf2a6400782f705ce0814023853d073e0dac2378469143a033c543400f8cb2195c007853d0286017c27d8697152e01dc6488c970d96074c1cf819711ca22ac54c41d380be050c27d8029001e14f444c8a4105ee0bb445281eb04d627520cbc391073e239409e40778cb2195c2c0858315321124543405f80be01dc0a184f30d2e2a4a02fc00f0a7a01dc02f86590cae15fc2be81b90c2a11a40eb826f1511017e0cb800f0d8601dc0d180290e4e336c65a81d30df6060c11881ad0362017c0d38a6080bf161c26f84db01de100413783e500be0c14195851a84df348452b41d3832e003c36180770346197432c82f705e60bb417381df03c615641b68381060e27641f280ef10b9068e34b8a7080ef15ec00780290e4e1a7434684290346074c2ed8077073e231c0d581a7049a06b42df85610a3d074e0a184f3001e00a40fd893b13ea069c1cf88a50ab9068e0a1857b032e324436582730cd213cc014800f0a7a226417b82ed0346074c45281eb13a609ae0f1826a83a7196432b8391027a22ac54a41a38af6065c64886cb04e619a4007865d0cb2176c4568077027a068c0ec81df03c615641c089da8347196432d88f3032e) (q (ReplayFast.packedGroup 6 0x984100425382e605d409c8a270b1e286c2be83ae82b7135c1728648828b16c40b981750272289c17584dd05ea0b940bb858f0c6a051414585fb0fae212c255815b0d4e1b64100819504c224441348252828b05cc0ba8139143620bc400892d058a12ac246862502890e0617a82e504090a8e31c85c2849714f4021838106d1070e0e1822c80530a8c01441c384620bac26e817302ea04e451381790d5217e431a824b05e20bd417281c3048e21444ff85850df51aa60b981750272289c0bc82eb09ba1ecc3e285fb0f86163c31a424b83be05cc0ba8139144e0bc40bc82eb09ba0bd417285f90c6a092c4ff81e3137a01fc1c08a0b089a00c442841c3845a070c1ed424b85d613740b981750272289c0bc85f9049618d233bc3f507b517e633b85ff0bf21eda33bc7b50c0a1f2231fc043008e26f405889dc8bdb011c0bc817303da02920a2c15b028a1a92298c4f50bda14c22d1c3950ced01a603485ff0bf62132034c069105d0a060f6817902e60e4414040ab81562772140c0ab0501051668c81448503022c4ee41039296040a00ec94b08560072138c4e102e609c413688191056168c140462789c20bc40b987830efa05c42d885f10b0e167c35445c589ae0b942e2864a837b05cc0ba81110b8e04740bc879907660a7c2708169037a1f4434d884b0c32161c54d86270ef618fc39045c789ae0b942e3864a8d53189c425401d803a041208cc1190fc9173611785cd07b9095636f895104a91a8e406811110911a6e088848d10951a660b9817502ee1f3408887ca82bb09a4354815c8d2f05cc0ba86050bf60402349c261045d1a262c882bc8d0f0a44116468583c6060a299c6630a6519b613f85a30be9199e1be83688cc70c9c1db83288cc314ec30f465f8a7618b430e465d8dce1ab232dc3b90af1196619f83268caf0f7c07645eb87ca1d12268c4d109a60ca42f5832288ff0b1c0c9847f1075193619d831486b70ed411083dd06b60f6a315c2fb095e0da2309c1ed027918460bc8173014f0e7c053460d9a0a060a301c17302ee19b2014c0290289179e27a85ed0a6d17960ef81868bbb1844324427784fa09dc0d445d18662176c18285610a4501c612280708b830d2419245bd8b7a08bc16581670b6f104c2db45bd85a203d40b385b789660f722dac4ef035606a4115822f0592086c13e82430549164621b842f064d162e26784d9074515c616984b70b9a192a2b7c2b5038515860c087368abf011c1cf8366886710cc2f7455d8a0a0642299c34f064d14be16986488a3b12c43098646899712b4265451b86e20c0a28cc3710eae0c1a28bc3310605008e05880228a2b0f0c2bc42b3801206ec0c782b30321139e20e80fc89c712ec32444df8c6e187a26dc5110355135623483dc899710c411d44c7872a0d6225cc491071d0dee1bd833b05791286163847f84f20ab610f82ad054911d60bc8177001211d203ec17302ee01f223ac1bb0069112e009817502ee3472224c50d116110fe0ba817701cd0f9e27784eb0ab615541df857886b710bc25a82bc86a711a41b44337886617ca19ac41907b10a06140852e828f12342658d190c520a340a342fb86fa225217cc2f900a201543d042f98fe6014c3c641338366148c099819c82a7054c00680e485ef12e437142f3887e17d2176c46907b50b9e1c587768443124424b83da8103020403d82210195020e29d8d1e801f003c0414151801e054216dc00f0f0108ee007823a82af003c0ab42d9801e20ca15ec00f09cd0a9600782fa82030404425426f9182230c2fc88bc841308242b5426b8cc6061a103c30703021d420f8c1f10609079e021848483730e7c1b541a3900e20e4088891c81df03bc3fa41178fbe208408b881c83370224043835a831b1134660418b8366066a0a1c017031d04a614681dc817f011405f41138b0213a2080c92d0222203a077c113103d01f612f80f6800b001403e40a38cbe061204fc13d0b02082204bc68d0e4d01be0c0830480d733ac67140698bf220c202fc3f907b100e600484a080531a643518158804f1b94393400f80be009c32c8657001e2a0c29d8617004e017c0078a830a7601a419580290cb2195c26d84d5053218543cb8472801f003c02f80270b021a5c540400f801e07b432e86591922325c01c88bf0ab100e602f80271922325c00781ed09c6136c17b82e702860d4c142828d141a076401c838f139a13f40f18a33002e08bc10081a1031d00e602f8039004e29ec034838b008229a419887791349009e037839100d20cac00781ed0052009c27e82d906da0e2c278853b00d6025c1ad83550e0a19a40ee8129148e078c4ed4097804e01a419582d906da1d0c037406b804e003c03784e300be13541d180a300d501ce00a8d3c80db06c40cd4027801e01bc271805f09aa0e8c051800300be009c0068100804f01bc1c880390df2062c013806d031a29b2036c06f072201a4195800f03da0cdc342832b0cb619641f385190a2a225a013c06d0a7601bc1c8802680db0b6c15e402780da009a037c069065600a4192406b802e000a01cc069065600a432e865b007101a60348073013e01ac007802905ee0b9c1028045014628640678d3f150901ae33880698052138c26f806f034601ac1c88329064a01a41a78003001e0bdc173820500be00fc04b81010376) (ReplayFast.packedGroup 6 0xe3415e43b1895e21e21d7c32b080604721cbc331072d0eb63768100872f06d40f8437b8cea1aca1adc2631a9906f631081bc86a70b1c1a942f789d60bda1a9c2c909b50d1630782f285ef101c2c883d885e70ac431a41e982ee05d407241e583d2079415242ef8a4e1752173c26104550b7e0678b54854707dc036429f851a31fa144c52f0ba90a0e1a2840f064d09d60ef856d0ab109c620583ef07b1056e234815b04df0d6c1b5426d891e0af2134c273049a33f40ce425386920c9a10bc41d064d08560c285930a45084e265836a842311a4125420d83ee21ba007c509001d05460208150840b194c10a41cf8a0611fa0e6c33906f5070e2bf8824837b15ec2cc41a38af61d120c7c37d0c5505c6283853082d314f4333415d839e0bbc0e640a7808e029a0adc53f06a505262468148828f10e43364145808e18420a0c5110651047e28485c0823b1444193411985060bca08bc4fd05cd0456166851c820b1414439410186620c12064c3bb019102ee28884f0813b1604151407f88f6133c23c40698212220c17b80f680bb1b2c35d401d84c608aa00dc09d0036047c00d809d022a027400d817302ea046c3f0401b82ea006c400809d02e6046200dc09d0386007402e8289003501760bc8173013a070c088879902ea1954328815d109615142a3883900fe01444c1401d82f205cc04e81c302221e6426b817505ca084410b811702ba15042a3801d0c3a192200ec17902e602740e181110f32085c0ae81750422045c2a488390a8e1a6c080829f00d205243bd861b00b9006e0b9809d0386044414f869902d205d417584dd0036130c2628421084e10b421588451086051441a85c504e2047437586270bee1a5c2cf8634803705cc04e81c302221a640ba801d04d209d4136882d028a20ac2e3811d0176040434d86190d2e05243bd87710efe041425288450b92006c0de815c820b05e40b9809d038604443cc81690e420ecc0b8815d0b62006a05dc2eb09ba16843308634803b05e40b9809d038604443cc829f0d3213840b4817509ca1a2c64482df0e0e252c00e8835028e02ec0a086730d36122c24381a3020a210c2a28019061205741a78513031d050604e81c3022205cc41a84c1010a05cc04e81c3022205e43cc84d702ea13941728397107a0e8c1a8853d06320c6c42284a5023a192430e815b107201441b940bb82d2070c14f8c89028e1bac3be868b0cde05e40b9809d02221e6426b817505ca050405d84c1009e014408b81a30aa2040431485f70c9201a20a3c17902e602740e181110f320a7c0ba83ad0766068c0ae85450a92040408b804f028d050634586730cde050405d41c3813a05cc087882e831f085c1d983b082bb05cc0ba880b0222211a00dc17302ea027426b82e50c8e047427082f10be61a640bc81770a5614a401e818f02ba006c01087bc831f05cc0ba87ed022220620aec9b50c7226c20a2c09d028a24aa080c09d02e605d4080414582e605d4351409d82e605d409c809d137a05140ae86610cbe06dc29d84e109ba08bc2e5800d087e13c427e8400813b02740a2853b0c3e1a4c0c741a183c61bea0c7c4d705ca192a0adc53b0157152c278409d813a05cc0ba81391406056c0a2865f143614ec0bc82f505ca05dc0558a17031e281c3338001008e27740ff81f501a6285c50182f102f20bd44cb81d1036618fc3ce418f8342063c1b685e8831f0da41c9800102f205dc1958331006e265a055c09d02e605d409c8a0302b6051432f8a1b02f20bd417280ab140e063c10081f709d206040d0830700a601543c541a185e20bac17a82e507be0f941ed8850831f05cc0ba81391406056c45d40ab89e614ec333837d00021eb204ec17302ea04e4505818f0156056c04e40ab82e605d409c8a0b02f20bd4172839104020e54055418f82e605d409c8a0b1406051429d836d06e2281c0d081c309fa077c0f1855713fe005c0c7852d10e5070e1b6812f132e280c02682f102f205d417582f5038627fc0f581c9035e1fa4028879a838713f419e88728343056c139866919de05cc0ba8139028a0dc450384fd06da14ec27282f50af2155a0aec1450a76135c172864b0c3d056e0b981750272051432f8a1b0a760bc417582f505ca15ec2bf861f144217344284145828a05cc0ba8139144e135c17584dd05ca19240e1858f0c6a056c0ae820504de18140d0420585e20bac17a82e503f627742f68a0b089a21440dbc41507b905760b981750272288431c815d034309bc2ff88f682bb05cc0ba813905e20bac17a82e503f627742f68a0b089a180c428415b82e605d409c8a1b0afa056c510863911da0a040fd8ca713ba17b4505415b82e605d409c8a1b02e605d409c815d02b623b20aec15d03f6237a0aec17302ea04e431d863d130e05a40bb81a104de20bc3e9892d041a07dc312815d1406098448041a182e605d409c85fb11d6056e0fb8693140505160b981750272289c17584dd05ea0b940ad81c30b1e18d412981a10c0a081431c8085028a28820d0c287051605cc0ba8139143613841788177075e28842f881a10bfe188c03487d912ee10b40f6898702d20bd41728205013e021425483a70d5506860b98175027228840bb87dd1302176c13a82f505ca08040bb87dd130e05a40ca822f0342226c00d8213036d0ebe17a82e5045e))))) (q (q (q (ReplayFast.packedGroup 6 0x26e40d7843f83ea33a21e9c17502ee112c07483df07a61c2c640841f19c6278220fc70919b6078c3b3435f800211040b9817514a6297c0678a0308de04d45318087850a16ea03dc07510fe0bd4175807b089607aa03dc2f505ca01f40ff807501ae000c1af836100f627c406789dc80f7013c029c9cf019e26f2027c17902e605d4029841f00f6227402787f680f7021c045883680eb01f422084d702e605d426e82f505ca05dc033860308e611c403a8d451a9a01ec0228041049a098c07c81ff0806170c21f83df0ca219544fc89d70c921bfc6408ce28c931104324465587be110432a89cf1372160c1e98cbf19c5195622086550b0633c41e9465593e20bfc0f1844b146d194617a82e503fe294c52f89e5138a160c1e9870d140219261ab83590722014a2e1ca7514fe29344f6858319c61afc38883d307be10fa2d1c2010149154637f87051902150e334874c81cf039c687438189fa156a17cc17902ee00da092c17902ea0be440287b9009e229a046c37d0249022629d81d680f7000426b817302ea137400d813508e501560b981770701014e0bc817300f6014c04480550f2202343cf408982f205cc0ba878b011a1e22029c17302ea014c04480510fbd01ee2a1805100f5150e0bc81750f4a01543c744e18b02170a1d1c39503f604f21c0c26301ed0bfe3a480e79906338a03dc17302ea1fe404387e280cf112c033407589ae1374239829908e1019e0bc817302ea0bac17a817703d6019c07384fd0022045c03d80410ca201d2073c54300ce0bd417581eb03be0bc40bc817502ee039c2a8807b008200fc03a853b09e2197c17f80350a22072a17fc4e109ca0d3c1c084d709ca0bd4288850d0af20e8c123862d0c920bfc2d183310caa266a2d1ca591522168c54646498c92278232fc2f505d607ac033817902ea154403d804100ea14ec073862a8cab26c44d685a38af622ea2a8c2f505d600340f541ef83de07620a8c5090105039e03382f505d607ac0bc817502a213ec00084e102ea13740bb80e70c0610022a7c1f502f9150e03382f505d607ac0ef8a2d0a9e0004020855100360a140ed86c719b6150a2a8c4d709ba11cc0b9817502ee03e41ea80e68a9f05e40ba8151801a01ea03ac4d709ba11dc0a8406785ea0bac0f581df06da019c03a838b14ce32842d189e88a87061c11881e880cf0bd4175806703d6004c26e84e505fa019c1c782eb0aa2153c2a184d705ca000c06b835f00360a6c67b86150a1a192a17fc17902e60bfa329c50d09e1194667b831d01f1054600d84e109ae05cc17584e505ca054217fc82305fe1ea4046879485ff05e40b982fe80cf01d4033800282a3054414d4649932627940fb875d0ecd10860bc81770841191e1fd83fd057918fe21c873e89630dc465c443b89620f7221ac1a9043606aa16bc64b05ae12dc1ee442f886a10ec1ec42d1885e126415e40fd85a203f215ac2b50c6904860908166859f001c31d424789d613bc2a9421d859e08720e7c247039d00e6288803881eb010c35040e184520f741ed80e101ea04e21f9c3f307b518f6316853b0cbe185c258848f08e5096612c823d045518ee07280eb09360552315c50909e11286115822d032212840c94629835e34222ccc59917622ea42268ba68b3334a422984511805157600b855c8827104c1ee4335866a30e45db845318510cd619a8451089a2ed219ac599177d03ee19a841904c603ec00e46278dfe1896347813c8c4704d4168822e8c33127c0aa41cf839e08b221ec43d0bdd184e2ab855305730ae4308c4990c6909be277826f06d11836247842f095a0af2265c4cb062917fe1b8835689970c5c26583da8bfb12bc15e45fb896a0e8a2fcc1f70bf91176024845c8bd715ec2f54145808e05120adc53f02b5063e29e818e81a7002c06942838a120a0a129c50904a5085e28682168be7052c09a45ed8a7613ec05d45d58c5a18522e9c6950201008e19881b50045173627d8bf28383142c0e081a88433011c1cf82188b930e7c19445c78c5a349a2e2c4b70c85117629e845c87cf18b432f861707ce0b8c16b45c38c72065a16ac2d50c95170611281ca8b5b0db42d3c1df0aad168631685ae8b3f07ec0ee445d87320e7415e837f08ba0da22cec37103c6174a23dc23108f616b22ccc44f186115a644985ac89c72fa42c1854488eb0a3468742b38722184a10cc325028a0ca2109c4e30b9d06ee2ec8734813b1a74214809c807311d401c4145828a0e7c109855e80730acc45a81bb007206a40c88219059e09dc1524549859a192a19bc5af04ff169c13f83368a8f0cac191454597b616045ee454183ee31fc3f38568871b13ac20e85d4870f0e1c1c6453189f62d0a297c4fb09e62e5a295c3a107360af2294c6b30a4f0604662871d060514761ca8ca68a0713ec6164487836207dc24344e38baa0b4c271440d881a0c9a13dc27b0be910b627e842c89b713fc27d84f31829133e27d84f31875131627d84f318e1130e2798bce898313cc27d8c68895313fc27e8b1a894b13ec2798b48891b13cc27d8bde891706c434244878c1a01b223fc225019111ee2ec852288f31ba42ce442d89f613cc62a442b8462061210ac1b50429109e19881b50e8d108601b87c1006901762b4805d00d9102e0d881b515bd087610e82a487672dc42bf8b6c871b) (q (ReplayFast.packedGroup 6 0xf741ed841107e20582271c57b004e068a26ec0150a0a09140be822a89af09dc0ac42eb8c1e0baa23cc4ed0e320a64118847889a3042407b44cb848a006a218c43107b112ee118801c896b19641e983248957092400e44a189361002239c24904551176124845b845a08ac142844b849a039a215c4ad08ed109631f85ee88430f042ab4079807e01e220fc41f18ba1614627441f8afa15fc62941b9808e06e220cc50d082a07a61ee83d90652198c257848f03d10b3628683290bae12ec16685dc832312bc1da816082fb0b1c0c9819104f205f2204c41b073a0c8a1fbc38b025d0f5e3b08769067a0f4e25a831485630f6c1ec845508120582093c5010b5e005411680ed0562049c30c43bd8af6176c464422984521f520d4c51103510c5600a8313062a0ed411043bb866206d40c2865d0a450ec629281848743078c180406f8d7204cc35f859300dd0e3e20b8136870f009c2cd42d980921a8209bc13707b903ee16c85bd01f50dd6158849f02aa001c09342e38a7e0b8a1b5c2970c3e0b4c11743698cd60cfc3fd435f858e05f20e7c1cf1025089e113852d0a290c7e1d084d085f3105c1eb42f7892e0bd61de81608207040c36a42f183f62dea164c2ab059205620bfc50b04be13d40bf84f0831b16140c6426f8b0a09ba0b9c2fb09fa05a40b9808c833f067c64181d885d70f542d742e58e0e0dd207ec0fd02cd0b8e22d8368859f057c09a423b802a0fdc11d40e188da35340708718856f12bc26841418a22050433184af02c1018e000810901ca018c15b82ce85b7057c07c42d981f6106435e813107b90b460f18186858b142469f8c8f082e003c14184af0502198c22c8160857b0e543138358832f160431c828d03ee065a156c10901f10a96146819685030f641d883dc84a30fd411d40cb89c616142a2409b897a026c1dd816705c6032c084825084df1134653426d8a7e086211dc23b07b109ae0d985d08037006c25041cf8036073a11dc01b0995087600d821c8443006c32341ff80360b420f9c01b04dd07ae00d860c83d3006c34441e580360e1a0e6c01b08b9072600d852a82b7006c0ad419b803607920bfc01b0b6905f600d82ac82f3006c0e6400f8036003a0bbc01b05b505d600d823a82af006c0ab417380360b620b5c01b1a75058600d82bc82b3006c152414387ca32e209bc01b09d60ca4257866307b20bdc136412586ee04940008366824b0ce41bb87fb0625045600d837d09fa02f41888001067a0cec19c818f02d20af424985530ab60446111851481df15b42d340ad808a058405640ab8036002c19f841706460c9c27580ab062a323c11083b507d617f2055c4eb06360c4a052c505028501f627e837d05f60004189407b86fa14f42a9407587f209242d74067888217fa02ac4fb0b8d014e4df842a80a3001c11c404f83c61092026c28504d500a60878056804306bc0c2401b80ea006c0b981770042000408880f6804305cc0ba8075026e00843018003001a014a010c07d05ea0b94100817302ee008407b8075003605e405280010221008602a844b00ce01d400d828505e205cc0ba82f505ca02ac010899313c201f40f181ff039227940ed81af0d8e215c40b87e910a6336c251811b090207cc014817e80430bd422582f1015601f40e482e503fe013c026805500ce01d400d828502f205dc0288a2b133207d4058879d0f0e008403d833d0f5101460bc817302ea078c0ed86cd0d8e19ec66d80ef133607d43cf881b0fe201440cd40ef83c605e40bb80b102b21cec39887850f3607d41b68a5900420cf409240ab809a112c178817905ea05dc00582f9006a0d3403e81ca809f0134225805500ce05e417a82e513da28c403e81e303fe29340fa815902fa268c53c800b069a0be2026c04d08960154033807500360a140bc84e509ba0bd4172838f00fa07fc05580ef009e0e440f48115149a268c0b58a30822b0dc408a41e982f229244cf8a2d02d707d40ac411582f20454515899903ea02c43d5411583c6331a077c2f505e2072426e84e5009a0e3c033899313c227944f689e903c606bc1b8885481570bd4172807d03fe13742728055009a0e3c225806700ea006c142817902e605d405589e113da27a40f1859d06e210843d1889d01de331c0008137050102ae0bb817300aa03e417a82e500fa07fc26e84e5009a0e3c033804f0632001c17c405580ea006c0b9817701ee08a402a800103d101ee0d781b31479015603a801b05ca0bac0b98175026e0a6c29f836906d605dc07c805509ae192c18f80ab0c2901d60bc817305ea0b9403e807500f6011c2d1407b8c0605cc0bb807b080603e2088c22903d101ee03d800700f6003403e807500f601541af817302ee03dc126800102ea04444c989a703ea338c0678997026a0a1464e411182e601ec00082f505ca01f40ff817902ea0bac08a8285026a044406789dd089607d40f589ff137a056605881e30f3d0446178817902e605d417582f505ca27c442e885103ea02c43c581110f2504560b9817701ee0154178817902ea0bac17a82e507a627c442e81f501621e2c3c987a7022a1ebc087816b09560b14352815887a70934000844102e605d423983d3019e08a4124844b002a04d44de8a0713fe286c20f802c88e7160c07389f887a7110417882eb05ea0b9422583d31382) (ReplayFast.packedGroup 6 0x1bc12683b1046202de00380b582120252037c4fb045e1a84268812d019e2c4a012c03309f6023c037846f169e2ab42c1833104be2cb405b85e30bc20094126822b0462028a012c3310d7223441d886bf054219d411b8103004901be04784fd00de2cec2ed80e500660e3c27d851302f613ac12f815d164a05b405b832b064e10cc20780b4816f04cc291824d0e72014e029822a816b13f41f183e11392271c2bf84fb011e13ac192887d066602d43f780b7046216541168897055e127c31a87190c3102de12f8b25063e093407540b5816a1a7c30d8d190e0e1dec26680b91102152c0c88897111a11140a440b5816e02d444b82a70a9a21620b6c5db0a26072c219840f1116100423e84d9092e126c24c834f11021fbc44b887d016e0ea4172869e80df00cc1c784fd09f6023c289817b09d60f9412f815d00de176c2e8898f039610cc207888b080211f426c8497091e126c24c834f110222343f7889710fa02dc154832d065e1a7c0b6870708860dca0e5c3270a6610f42c8888a80df09f45974033871e13f427d808f039614c45a285db00662aa403784ce8067136c01980e98eb213ac19286a10a8a026423f4033968a176c289832b087a148c39b8739030226fc18284a1030a0f7c01982310b2a03a444b83750459136e0d884cf84be2ca2250c1850462001c04a42158d1a336c19881b5042a1742074c5230e7226fc0c28231021203a2037c33100de0eea1c6c72704e6336c67e85a685c306d42e8427d96762d3c557833100de0e5a08cc263023108960d8843e805b113465384e907221c4419484030059023e279808f09e613f459b41cb89fa2cd2090cc81054503ae11582310362028a072c4fd1549025627580ea807704242a2803b044a02540e582e104fa048407240eb81d603942c884a08233139c08c838c898b06d4260c1f719d112961958216891b1d642a2847984ae1702237c4fb09fa2ce2093c249024d037600082990e3211bc06e813a885b100c04e435d84821a1a0b7c58100d5023e1ae827309da13ac0478b3f04322c0c3348cfd0b3e07ec142825f045e32b4595408f871e2d041ae816f019e13a43938b11198a1b940228b03098e1104226808f169a0f9423c435d871e2d042bf84a482df33f400180130d422c7c555825f165606bc0b740f7882a04da060c4ed09d613cc44c8b1e811f15e404786910949023e12f84cf018214bc0fa808f098210b41b884db09d601dc29386cc8183171c07b835d1946129406086cd0d66136c241c1e30905030604784c11946129421683710302331418383df06ae110406083db098903de26d81af011e1304216848d094a328426d842d011e13040d780f7091b13ac1b885290d0903de00684a4811f136c047835d000e08e429782d9091a033c262825f021216f426780f7049a338c07a86b7094a16d466d804e8b6b08b4003810901d622140724579891a033c1c784c4811f136c2bc852f0b6a010c02484a5091a171c014c1e301621d9c0fa86ad0d6619fc33d8029011d16d62bc852f09b616d43568c8104be133c0d780cc8b6b16d42e3c25f099d16d626d876703c61214252457989da13ac10c435d89f613cc57a425f84be0d722b7c23111f106f611881bd04510d762758276818f0f04063406f84620d7403745498b0209ca287c0410be513e6431804500822bea26fc39503f633fa0fcc5db0af607e226bc51106bd0f4e288832507a60c9a11ec29302b208f4269c257045510360d9816e86770cec20644bd889e147225ac28509bd12ce0fd81f716ed125622a8160887316a42d784391125038e2ed85df01c5119e20e8449055a042425e80fc863f06bc1d843099602078c5b642d585aa0c2418f4141891e16440a042f7802613e4122871500e208ac17b8192884306d40c243e78c7a0a421ebc57b0e4902b626980ac802f005c36e43c78026132a1afc33f0969049e1ff8126852b0a54311434589ee0f5a01cc0090071045629e811480f713f403d42f784f20d7a0c8c49103210b5621b82f6844f124c1a24105897e0b5205ec53b07cd02762c0809c814b09cc33484a6802f029400b80bd020a15bc1138558806f08e400180370086221a1cec3c708410c860d8821a85f706bc10dc1e30b39080610d820082cf119c0b0413189660b2c098816685cf12dc2a442cd844615e2148c24909ad09862968ae503622b6a121c50d082a0c820d5c3f108c605820a6c2e704c2143c0d5413584c61af428682cd09e104ae0a682910269041e11f824302b103ce02f8249045603cc124822d00be0fe401880e9020e04ac24a887a831f13f41be82fb031e16d2158c39d0732058421c82b08b87167c0fd86250d9116d62448763076e08822d3c19d0b470eac0c245a1819a320c253459d82de320c6764315873a0e6400a8221062a05e418b41118c5a140418980550222154a2cdc6010ad5164e302856a8a8b04242a242518a0209422abc679196a016c183813f0cad151600080368a5b2b545fe81b317d514ae07e80f88a4b097c13b439b87360ce419144d789f6168221ac1b10761051e21c8147112608aa1a9c5850e4d0b2629d85d484ef08ac0d5c1ab045d04961cc8124835710d40d5827705910aae155851106a610d426b44e589ee08ea149c241052505f627c801302f904ae1ea812b01d1056e023815a87e3))) (q (ReplayFast.packedGroup 6 0x160c13989bf030a08c4393868d07a600541ff832b062e148c1c585d90b560aec0764095978202540a6c14d00e106761398727072626fc34683df08f606120bfc17f00e102565e98ba7012a00e42c1807104e626fc2b78184823308b41158439050a1884304409580722f4c04a8bd107ca06b42c18393065604643ac8ac6823306b403881b5179e130c28581bf0a6e0a0c2f84095812a2f5408c8ac70072160c03886390d3a324421486cb033a2f3c0d681a5035207b41268264833b01c40e0824d013a100c1294119812a2f540d68071036a2f3c28580390b0601c464886cb0232100c0d382b306510466038809d049a06a204ac5ed00e3025403880a389ba1c52038c07104c6028c04a800b00061af401c811917a215fc5d38bb500d23384586819383c622ea08cc4ab00e1028e5d38071003a08c45638bb5035e025401c806517a215fc051409b883a046409a4071812a026c038800b0006091403186dc8137026c04a807102a7002c0508002823b123411540a1867e054a04dc071012a0d345e9809b176901c60508071012a09142ae86dd043e074413c870280e3025412286dd03be01c40d6859d1769014e1268052819310cc20d888d04420f3444540a1974e2ed456381af00722f4c2c1826917a62b1c5d383a500722ed40d785830145019600a85010492163c1ff80ed055e12240328002812b067404a809981421a8204ac19d023a026401c80090792000c0048245021202540c94099823a2f445e98ba7013200e45e08ba7179e2ed40d880c9065606740e2c6a102a715143ac84790d42001c01dc88309a2106c01d40c98b721584427409981322f4a04dc09b049a00e42c18759035a132204dc759045613440e381c504820564165822e813300e42c1819d023e0d2435087590212026c2a281ad038e071412e809901460564064823102a5026e35084d10136151208ec19d023a2e9c00481ce823b2f4c5da81f1179e06c408e803904d7160c26441f197a6067427a8473049a094c31584030a760cca0cec19d17822ed41358bd104c62b1c0f88703174d07c613181af00720f941158231094a07c2135c4ab033b2b1c5da8bd317820ea45d3872307722f4401c83e504d62f3c1d48ba70b06158c640819d035a01c21dcc3a9174e0eae00981ce875300e41c0c58306ff06bc2b187271902336c0ce833787560082199c09d17a9067e19b83db05220dfa09bccf5045d04761268472807300e45e08bcd075213ac11d40ff882a1044203850107ea09840cf816080730e045e682fd01fe0ee42888333023a04dc01c8533086e0f621dcc0ff07022f3c5e68bb5066607a4275850d17a6017c5e883d907be09ac563800909950ed62e986b88667105c5e640ff87022f3c5e683b5075213bc288850d176a2f4c2c0857b17aa2f441998417191e0f6423083df07da05840fb83b7158e0d0c19181c916b616f422d80ff0b4a08a21dbc1010d2a062a1dacba707022f3c1d48511176a0ec60d8838c875f072419143a9979a07a620b81e887030b145e6437f892611da1bcc4f50c550dd60bb83f081431074224846701420ab20c9c06303250dce1f284e2869f325c67e874c8667115c1f9432f975e0cb42c1858117522ec41978ba505220f7c08086ef190217b42068ba2865f105c3a5432d975e15ec5d64065893a01940aa40b583c602d218cc1e30b410c4e0028ad08607057c287427b8b9e09ec2eb42eb8a7a0e0215dc2bb0c31049619c8399024a0ac417542f595be2bbc0d88ad880fb0ee41e1807c85e313f417242eb89da0c4a0b5c3b702d50b9629e8612857f07ec0fb8b78856300041b384ef06490aa632d807c854f07dc178429d886e10c2147c011008605ca13ec27d0abd09fe0dc827d89de1722109c50d0562084a130c501066e124c33b419f86720c441da876a828b14fc2af8145033d097e1ea827f05d508de29e8049039a0d9a0f5c4f30a1215d429a41698a7a04541be812503d605a41b18001063202320e5c55f092206e20cfc39f08120ddc191840f02c106461b6818c82db13f411d414987ea0a420a0c16102ee104a073c1f5033e338c07385b3053a1afc15f8cc506b2128c14741338a220f640a083dc825b33f42a14103809211ac0f940c184c214b406081b5184103ae34a851681cb117c24a40e386fe0de40b040c1835e14b205cc37f064a0ca420d82f4816b07dc0cf408f877a0ebc1eb406f860e14e43788231192e1cf4116401f8d9a1b1c33d818119b60164181801f0305009601284eb09da2264254808f016a01bc1c78b1d0afe101205ac32b064d023e201802500de13ac2768899071e2c742bf84fb09e604645918027004a030403784a909d613b444c838f163a17ac118822b049a0f5a037c02509f613b427588991641009601284fb011e144c08c40338b461b5a012c4fb011e00940d880b9011e00940d881b5035a00cc1c7806f04be2a8a037c4fd00de0f9407180b5030216e4195875881c7097c59740b58ea2001c27e84fb034608c405a406f84be2c92012c033071e13f427d808f004a01bc0718b3b07ca001c0848095046203ac0f840e381ca038c0c085b901d70cac07440e584be1a8427e857f164a039427e80cf16150396022822515f9038e27586b30e6e1d6c0c283ab01c501be0128033071e13ec03780b984be2cb2037c4fd09f6) (q (ReplayFast.packedGroup 6 0x14445d140bd8072099405e800484bf0fac0a040bd975613bc275850d03ee02f4196832f158205de3168291028e0fb42d48229045e0a1414b81dd05ae1b341648cc50882097c0bb835906860e4419140bd975614345d781f709de326439388bb050a1b940ef822f045a02f413cc1bd175909ae11d8bb2847f08fc269403180ea00c402f863108550996284800484c7328c58742618af601aa12bcb630af62d8212ac12d04e506a6589857b162902d605a81e30351082e1058bc8849f2b3c2bd8acc84830fe414842358afe160c5f242338f762c5a10fc2730cd2158c34781fb0b3e14741ca8592833f13ec0cf420b8af62f1a002c52500090826126809c83e31614226851d031a0dc458484f9090907061ff81270716245a0d9cbe317be2b2c2be837e832315441ac4071849a01c209ac5850afe2f9a064cb6501922b42002c005026a026c2558004826b0014097c263083a085c17781348193328c58b408f99b63392041c4ab013501fe1ef83e505222eb2032c1b105461adc6558cdb050a15946724005807200140478bbd032203245db8083177e01fc19a8549137e019400a824117722ef45dd85db17462b0c0ae81b504121082064c16d0009023e01c808301922fa45d78a23143e00140328be5025e2f840b68bdb011e0904567408f8afa09cc4df85631902062c210808f0ece0b040d9412f807213945ed81c1025e2b3a0e0c57d1446287c0d78273011e1d3c4df82c1030a060c0d9c2350466082c12a403b891a00ea064c0c9032200e4002808303660f2403f81c100ca00540f88549089a26fc10f8241867e073a10fc15d159a2b2c2ed81b1030a08264468231084907c60a98ad0838303241c081b283230d14002412f832204ba0d9c0c9000a020c0d981c1012a07a45eb8bd903620ef419581c506fe2b220e0c005010603240d981c701960ec45eb41b3836616042728549137e0704564834d07ee1d6458781ad113d07065098a0f035e1d3c0478767030a0b04127820b0542034606886de836713dc11d8bdc8193020c0028039176207041e4807f068a01942c08bab175a11346488a010bb60d641ab839106da0ca41b48ac102ba1dac0d980c8838f0fd43a5867704c210aa0e0c1e9175106a6126804c81ff33e4676408380660012033c0ff0e9500ce27e8cf6800b00e4033800517922f2c5d28bb3010606a45e281b106a6152466d8cfd006506a65e58bc906a6336c0d481d1158906a62c081c0810700140f48bc280a7152402984c8800b019c01c8083000a2fa422683c9019613a466285ff162a0034650851d16c5001603380830792032c01c8005066a13a466285ff16120034650851d16ad00160d4806701060f240658039000a071c22684e9198a17fc1bf81f10a9219a467e8208839f073c1924209889a13a466285ff07620816588874d19462d7a0f8cacb1542003465082251561071e01c8be304e613a44df81c683c30dc429341c78362060c0ef82250916149c5b28b17098a0db418940058792032c01c80050792032c0e341d1823e073e1c8826e838f11342748cc50bfe158c347835319b609bc1c8811f03822a8400683a319422ac20e0c337011d001601c82730cd213a40fb88bb0a4e326403b81df06da0a1458b82730cd2158c640874d045e2d941268005011e2b420d4c06701060f2401c85990792032c2748cc50bfe2c1c0068ca10a3a2d52076c39106560c92041c08301d9067e1ed83d9095a067a0ccc1f71932329c3028208826f328c0d38b0881bf0a1465540838072019c09b8083176e2efc2c080df0071020e0f48ba9049a032c2748bdd141e149c1b78563121a1a3c640863903ee22ec2df85671932020c0cc4137807204dc5db8bbf0b02037a09bc473012a04da077c5630d1e18e40fb88bb01de159a06fc4e9198a34fc20b8391064e0d64195844107260f7c17c40958af616045f3408383c20a2c102406780ce2ecc04180df174a2f140d88bc9049a02240d48bc680cf020c06f809500ce2ebc5de8be1036209340448be50afe1322033c0950106037c01c80670b06093401c808903822eec5dc83e507261ffc1eb41c1849a07040d8826a8383160c1268bdf00d60f945af85e906da0dc4588825d04ae066c002808f1595019e1268bab1746160c03585630d3a13a45aa8c810e2e331429d80890d722eb456083e50bb607e465185970c6e2c1c31080670c290256076808301be00e40448094834f0dc43d84095834e093404a8bb717762ee42bd84e907ae331420183dd07b211041ef8359037f0e4c1c88546812b14ec126809517ae2f640d881a98af613220d3cba9175609345d18089175a0cb403583d71992158c5aa84031402320435c8ac119460f740338b06834b13cc315414d850a163a026c22b045e08c402640df8106037c0a68baf177a2f84115823119ca336c39380890afe2f920a6c14d17722ecc2c1822b04621a7438b80890bd62eea0bfc1b1044a227c5ac87bb161505362c1813681bf037c076c1e917b5037e29d80df012a2eda06fc0890a76037c2bd813681bf2f6404ac38f09e1023e0d784c880e308c418f40398072037c0384039829a2f4c5d3803917a203b45e7809500e214440bf824d011e0f5c0da84030cb22b1a0bfc0710a2209da076c345012900e65e9817f179e2e9c01c80950a0201c426b8ac7036a) (ReplayFast.packedGroup 6 0x30e0248154814302840a9815d0092030a0aec15302aa030e0618af905f62ac2061c1f5010e2a84061862882ab037400140a182a61a84024800102120a4c31d82310492119c050823504a902860508af882a70f2402840eb8a1a086203ac34702e90146087801f00a2033c03a8bfa80a3007c29f8149019e30342af836d00a22b64075840c829314fc0a3c509043105160fb86da826f048c64c410f82a2007c0678b6d08ba303c04d8c11020f15ec664834f04e503fe35f86cd0e9903c62a286a0819b08c4314403195de00c4554409181222e3a053cb8f09162c0200ec01d0d7a08c4142818719f2075200fc0cf003d01d629f81b908ca072c1cf855f028a05e41914043808e063a01ec4bb0141007e03a80cb0a12007c023804301e200f2034c1b1014d00f60ca8b41171e078c18c82ff035e0bd41268068803f14240ca853f021a121400f81b1007a157c1718367040602441c882a7019a1afc0c48093021e0a4c350815502ba1faa01ec0f1007a07dc24381e3155203be0778628807b14fc0dc846503960e7c0ca803d02c20d1c207832281e306c404880a7819a1adc66d80ef030902461848486803f14240ca8b4103c633b40fb86c90cfe007c1b6855f06ce2e3c1c8831b0632024405881ad0eb20bd200fc6a10ce22bbc00f8c4c807b0e7c1a183c10646029c05480f102c6080401e406980d208ba077c2310419038e26a8411080e038a065c469191d01d667b84f303d233dc13681f700ea2e3c243830900861de4044828f15762e445c282570e9d01d603a80c38462116a03ac1f70142030c02187790c5201d457740c3968200c401240a183c603fc0c3408783c60156026824d05fd00c60f1854e800b00e402a8005010e04dc2c18265033a0a842748cc500a600c42888bbf066a16ec09b85830e4e336c142851109d60d5c0f8836d018619ac1168ac304621082043c055007200c40298265000a021c28680cb01422fa4083844d0a3a2d8c2b18c81036207dc44f818b0291028606580a10362158c64080cd01de1134088c5bb050a06c4134822e81df2d9444f823281432f8c22680cb17c607dc27082bd050a2d7c116858f046206cc0d08ca31621021e018805304ca00142cc80ef17622eac31c8087045e163c12681f9175901560188ba904ca2f5c00280a10362014c5ee850d17b6152467e80cb019a0dfc02a40df8b1e11cc0fb886c80a7014c132800501be160c2bf8110826f14342888bbc8223143427580c917c9041e2868be081df14345d740df80620014050850d006209945d4805317b615ec5ec8bd70362037c1f340c38a222eca050c511176d015644f809480a7014c00285110a1a09945d18273137e00c45db84ef09d602845dc85630dce2ef444f8b0900aa2eec1de851f065615b408b8bb303060f942d685e880ab01545d9801107160442050c26500a600142888bb9174613a40c08031036a2b0c0618bbb176e1a840e280a1065616e45d940c3800a14440298ba304ca2ee40da8ac3035a14341398669006213ac1f380550c5a0a4414282971766051c2cf830f0b522d5c0618106819318b4148814719490256564826316b9014e02983b104ca00e400284eb0a1a014c0188bd7012a2f140ca837f02a62b2a04acc910ac60dfc64b8c81159601545ef83e50bd20dc41024053800a14345d78265175600c4277872719221b9464b81f703ba0a14117822d07ce09e2018c419000a008401880530a222ef42c08bbe80a700c4077817f0042001401c8511177a2efc029816d1765014e393851109d6014c5618331036a08540bb40538a2204dc10f8b5680630014275823b004205fc07781b100622f2c5e4858100a500c6010800502fe03bc0d884eb071a02545f4857d00622f9204ac02101de05fc0d8838d0b0202540cf80190072323c20b844107b20a0419183df10f20cac18285b70dde1bc467d8c811402093467185ff0191067e0108265191e105c0cf82b710f103be0108bb1000a14445d18baf007213bc275858109d203bc662836d0ff905fe1328bab00422f8c002841917c216042a48cfd0cd205fc0cec511177105fe0fb807706fe0aba0bbc19d1775052658a8ca3159d02f62a3839280df078c1b8806e804300142868020811f0a1426f4075811e01b2010c0bd04ca001427784eb00721444010826b17722ef403a8bbb0af6332439381a7192e2804365821516122b0c6518b57072a07ec263859f0ad6110425a4075977218b414882b3028e2b0c2d48177045207ec0268b5703c6328c58440218072001405e826509de13ac0bf80750292082c12884eb090e00840f1824f03521db433583eb070a0dd2128cbe10af62f7a0a4c251057600840a48ac484a32f141fa82510eda004456582fb162101d601c800504ca02f40bf80750b0e15ec5f081f7090e06c40f18b1504ae093c65182c916c5095e1db85890b1a0eea03ac039000a099405e817f09d601d41608bdf090e06c40f181a91946095c164c45b019a08c4047c08f0d6d0b0627784eb057707dc0bb407580ea093c5ef802183ee06bc0c586b71956336c1428565004101d63168074856718b414883df028e1bd41cb417f89d60acc11d817f17890ace0d3837f1922158c64b8c8107620abe1028aca80ab1c9c66d862d05220f7c0a385e90b520db411885e500a902f600280bd0543)))) (q (q (ReplayFast.packedGroup 6 0x3074017816f1895036600081e903e6117c20b80d881c714245f840d987b2036429540d38682039205dcb5715f6078c139866905850286234853f017603dc26a82ed082203ac0ff80e307320d8a014cb7900522daa033c22908710086025802080c30cfc33580d300060f04030888680970e3c1e340218096019c017802101c216f420b800f02da33ec1ec8b6f16d209341ef83b501362aca010c06701c20d4402580a10041019e07d810702ee019c5b98b7516de160420b8c8f07b211041ef85bb050a08b411884e316e21d2c0ad8b6880cf05dc083804b00ce05745cc8ba1173a15f41d8406782ee041c0ae804b06a2019c648837f1402105c64783d908820f7c247814908c60d640ad839106460a740b0833906862ada0a4c5bd02da060a033c57b00cd041e083817702b9041e083804b02ee05640bc8149183505e60bc8254820f012c0c2810702fd0616025817702630614126822f191e04c467d418584c201ac034858118ed060e20b8c8f07b221e4049812482ff3064096854882f315f40348c7882ef0d44162415998f607d41ca81990322054c30386691a1d054e1ca87050e82166c263404b8132012a0a4c57d043d019e2c08b9e8097019c20b81e9191e21842de8cfb04ba090427781490b7a03e4217845708c205841ec8351047a0c2c06d822d0096089c2bb81e5048d05262368861053235342b8861e80cf03ec033409187b2096402f83ef0bea0a2413d406782820d440bb814902aa054c0ac80670a021d2c1fa8407063a02441c183108293105c64783d908820f7c0b6814882ef05040b1817582ba05520b1c41707b20f7c647844102b505761fc805f080e13ec23982490ad1056e0df8ca682b305540e3815282ab055461f8581188105562be857b1885054e6138581184905263938ca7196a0e44191832b060a14745bb41418a1207a2043c17b010d04ee1a081ea826f0df4178412f8a2a0aa2092c4ad056d0336284812e81930df417540c18a1a0cea05ec377024900be0bd802e816b114c14685ba813314442924091835611641f840898afe305a032c02f00ca30440488089181e15ec646869d050a1c5c29d8098812300bc60884ef0122303c2bd8c8d0d3a0a1438b8099845a06f411740918a260242032c513010500be032802e80df323c22b84170736097a017c099005e054401480b5191e115c220841703ee05440ca806f03c607bc1c88323053a050419c83430182086a05ac41707b20f7c6478457071e020c12087bb04e208ec5a58b49166e07242bd80bc805f00a40a8802f0f7602d45a0409980ca007c0a880290f7602d459f4071808a333201ecc910e4e325c66d8482805f00bc014801f0ce20114064402f80e200f4014802f0f760bec1c08b3a805f00a43dd802f154a001c69e80cc805f02640f181b1005e227c142857f0b06163c62d409982a200a400f8ae5000e34f4064403d807a01c600f835b019100f60388099007903760d8889e813305440148099019a011438c82990462092418186a1155e2ab41b98aaa813300a4066804501b900f60a88029003e00f462287bb06422cca01ec03d00e3007c03880c8807b00a400f813706b600f43dd8099154d04de0a88029003e033c0298045026e0a6418186a1154d04de02281e30e3208c412481870d621c5c3508ae915da17ac575410f83c60dc429c4079833601e40ac410d879e0f4465c40dd83c60a641b880dd01fa110433d8803027503f636686b3090503ae30a82e70c3901be03787c701b9039e0fb80ee81bb17fc37e870519b619a424140cd803e0326067805281030e2c08b814b0696020203fc6a1023e0d242a2847f0eb100a60668151003e00a402987191a9a0384118824d019201fc21a8b8e80ff007c014805305321af40a880cd0192007c01480530e32353412682310a7608a431680dd0362061466d807f0e4d03765cc85830bf103360a8801f0052014c6a6824d0e3208c40668435171103366a6824d0e3208c421a8ce300e21adc5748cdb0d02061c0f18b3e8193007c01480531a9a09342fb839501cd00a6014810d0b7a105c1ec80f901b60832050c39500d9026e64784170212024c23080fc8127105c156409189f60322036c1f501fe0624662809302360d6201dc5070bcd00a6067806d005205445c781b1032a014400684851722026c5c9857b077a0dfc195803b157501b6067815103ea014404881b100d902460fa8c71013631cc2bd813700d501b622d806d0462341a043c195035e0bd203fc5830afe2e72018c50d06bd00a60678029160205440288b4101362d0c0d88b4503fa15ec6744029819e007c0148151012100a60678151021a012c3508029006101460a88473049213ec044862d0a1a10e200fc0cb010e007c03f805101ba2ea2043c01f00fe043c0618ba8803f021c06e808702b6007c03f808701422c3c1cf88a4814314fc0f18147090e2f5a043c0870422021c00f807f0142030c5ae40a1818607d407a845b019a2b22043c0c3003e01fc0658b5d010e2c3a03fc1e70292011c338814901ba052405081530a7e2e94075855f175e0db42c1807f0bd1052606180a102a62d5422e8bad0afe0952050c0a10292037606e8d3c80e31c640388d4c829302840a9853f029203ac0a38b151622160c1d841498142054c0a481e3008e1a8417d84871595) (q (ReplayFast.packedGroup 6 0x2de5c8857d172902c61be866501d9010e0108043016200843dd8127002a027c0108d3d00520012058cc1300c3033c0308004813f15f42c28c0e80c301cc010400b80160182047c09917dd01ae00180b680430084073808f004201ac2c7829905bd01ae01083c907660264010806a811f00845ba8585013201ae0a28b668043000c010809917de01ac044c151001d01ae04c800300422fbc609806b08ba303a035c57d04e619a421f806b04ce28d451c8d0f0eaa11d4143828b041e0342010c0890132008404780cf0e662e8a047c021013202245f98099019e2e8c38c8d4d06b608c41268bf502a22fc41eb83cb09c5022601080990112023c5f681fb04062fdc0608001001a001c2c784730956097458c8ad3050a2fd432280b10c72170c27087af072211040638364811f2fdc226808f0b1d0226010809917ee2fcc0448bed03f603ac5f583e50b0a0304003808315a62fd404f83ad01c503ae010809901122fb404c8021002a030606780d717450226010809917ee11340fd84df057a0a1435e8bf480a713f407b402188ba03cc00f808901822fe406780530106353412687190462007c6038c0902a2301467180210bd502260608099011203ac12a408981e6007c0418691011203ea075c57f01d62ffc590870507a217fa081c083011103ee25e8052818303040448254818303cc00f83450a1a085c20e84490182162c0b5827a81ef0e241fe848881e702ac12a40ed822a05a409b8761025e01ec174861081d704b45f940e780062db2066c08318c903262c280cc80fb16142c18ba080f701ec03e80c881cb15b40b840db809205ca011c02306f61cc2069c3710aad02262c1808881930324166807a819b160c62f40ad895e02b2065cc730b0231d205dcb450b022d1a04fc09f01da0e4a041c0cd0105026e04d82dc810314f40eb40418a0e14f468f40118082004404040ab8afe161460c409d819e00e204dc869017d024e067800480df0dc412d406583c60292025c1e303b500ae27f85cc804333f43a9400f80ca00bc60640038006105c1ec800f073e09f401082d50645003e20b83d90006012c015841707b20f7400780928057105c1ee83d9091e003c00180ab005601ba010c41700060e7c13f802104f9024e0b6812510f100ae20b80031a7a0b6c085802b075d01be43c81650305012e0af80450615003e20b800f01960f641ef80f301261064037802f00963024602809d180d01be20b80cb0126003c0798003083204cc1ec83df00de026c6158c2f185a15ec274818102022b74651804b164e028601e8bec8137312460e8c47013a3112049c04b012603cc20b83d907be0f74220800f00061064050802f0f7612c458f8b2103ee2c8c271857b0135028620b800307b20f7c1ee8441026610640b184b1014215ec3dd8b2e8143105c09980030f762cb2049c41700061064007813307b20f7c03780f30096024c0178bfd17fe300404ec5db03ee15ec1c3809b8c823262049cbeb184a308c2bd803d0f762c92048c37f154901d61c8832b0fb5017e29e82188007012c0014029851a3232010c32308be01d2001c16d0006026c010841916e5008604e8021000600a404d80930a1a10540db805f08be0242049c0e501ce024c55e409d81f6000c04d80991701026e010800301ca16c404e80a1003e2dd404d80d30c72065410181f710522d5408d81968143000c04e802116ce144409980a104ee100c1048b74813b0084001809d0176034c2c0837f1922325c0c9829f15f203d455840bb800600a4010809d01ce2afc07a8417160a094c0f184871735027601080030052034c06d858101d616ec22083dd08060274126822b045e0aac12580ba81d70a14146822f16ae0934216813281b702645c140038042000c072841701f20f6406d845a81cb074c2de40038006026407280fb17e903960108003013203940e98ba281cb000c01080cb01322fdc31c8581191e11040fd82a48007050400140d98a7a0692069c1d30041017e0078509082a06dc1ec84550426090c43880d2800700840e9805f000603642de806901f62f8467d828d08950366001805f013200a401081d301f62ef414681fb02ea3262001c05f0052000c03480fb18f1017e02f858104aa00840e9805f0b02008404c856304e61a3c334858103f6029409e812903c60e444528b0880bf16c4014800302ba04c2001c05f013200a4010841703d2323c1ec810307be0364001887f06c22cc419181e30656129c18683048137171421d864280bf026402f80fb184a01a462b405f813200a401084b300be16041398c99025a0a340e98bb280bf309c0348c588053032c010c021082e03ec6478133088200a45b58bf918122fb402f8c0b0b0216ec091806a80bf008420b813317da0b1460283d907be2dac0fe83b715ae038404d4029991e110420b8133058a03ec010805f171600a45bc8b8d17121604088405f882e0f641ef8133004203ec162805f01c20afc07280f701d630bc0348c6a81ef30c40348c6c81d716040df809e81cb30740348c4480bf105c09980fb004216f402f8c2f005e060a02fc5bd19f6093420b83d907be04cc01080e500be0a04191832b060a1bbc0c08c810226338c618405f80420b1420b81330b7a33ec12680e507b20f7c0178c2b013600bc20b802115ba017c1708c2c81cb) (ReplayFast.packedGroup 6 0x34942ac822d00a60bca00bc57f0af630bc20c8c288017002c5bb801716f201040488049010a2e0a024c00b16ee000c5bd804101220f9400b8b7900c200840678b570e3208c4087869115f5010600b8b7900062dec0678b570b1e1ccc14280ad1705005e0018b7b002e01240494017802e2ddc020802100062dec0468b8306a632d435a8ab500962df406780a88097000c5bd810107ca0eac048404180062dec0468b8306a632d400b8b7700962e04255804101222df42dc8331019e2ad416c8b56809702345c1801700962dda00bc015002d023600180a716f5005e0018b7b01b6024a005c1c101220d140418b7d1702000c5bd857f0b62176c00b800b04e61c9c5bc8ab5137e1a3404685230656028c0108421046202d45c18719012502d60018b7b039e13ac3b9818c811b06b40da885f0041005e00a8b810b0e02d45be800b156a023419583bd036a00840218016816b0cf4046400b816a002a025c00316f6160c39380b708a22d5c0018b7b0b06324464b82d9156a02e40488249045a0a14348804b15f502e60018b7b0b061c9c10a809516f902de0018b7b0b760a142c78091019e2d5c04a82d916fa085455a408580062dec1f2808515f602d60068d430006024c5bd40ad80062dec22684ab0b762e02055c509064d02a604a8b56814f030c049c0cf16ad024604c802f16fd010e27e8315008502260678c3881031a84551407f8d422b7a03ec0cf1869018e053823c806f042400380f10eb200dc1ce8d2300c501b602280a880d3070402fc5830afe30fa02ac0cf011d00ee5c18ae1004630f2017c07b0076017c034805504aa01b402a82730cd201fc1bf80f5005e2afc14f80f500f901fe036805506fe01fc067819305b22be203fc193153d01b602a825500c201b403f8681012501fe02a806d019e0dfc03ec691156101b602a807d00da09cc67e802f00fe2c1457f81d105462c0a03fc0dd00de01fc5c4407d80aa0dfa036cab900de2a7a02ac02f0b0a15fc03e806d03ea015422d81e3046218a4048845d01ea2bda03ec5830b0a00bc03680ff198a0f4426380aa80db00bc041807c80d3051402f807b011201a407a808080d3022402f807b000600bc03080810d0200140fb80ad00d204b4063811f072201b406040ad80062e545c380b5016d020600181f7005e02b422d82310c522bcc2c08080815b03bc55d408980be01ec056800303ee00bc04481e3017601540d880d9171d02de0418b92815b017c01d807b005e000c04481e3017a000c0f180fd03c201545c3405f8f76017a040c0030159017e03d803b00be051401780b680bf00ec0a2807b019202040f180bd00bd020601780030172020407140c980f600bc001808903c603f405e81e10183319c2c080cc817b00bc001850d0a12121c065409f82be0b7405f809f08e502de1e785850b06024407e80b703020c1c055830506da0e7c11c832b056102ae0418c6e8123000c044403b80f600ec048800f01561a0406080bd03ce033c030826516b208945e240bd80f600ec0488ca30157003c05e87bb001a033c05581af1a862b12055c195096633a2048c03b00f602ac0608193018202440078afd044a01fc59b40c1801e02f2055c07b0076003c05581e30c9e02f60178003017902ae048800f005e2cf42c282730cd20a7c03c8b0a8123003c05581af0436003c0178b3d0b0a0242055c02f15ce2a942c28192807701ec0178003018200ec34080c9001e314c5e18c4d051a07dc08f834919320e4420f80ab01ca1502064c03b0d0200bc001800f18a62f0c14f81210d9100ee0178003001e2cd40fb819303c6107c05580bb090e06b462683490075031e5c78c6102a631d2060c07b005e000c0078ae306fe02f604180aa8113020c05c40818a1a020203dc07b028a037c030810280f707dc36d80610006022403d847310da163a044c0610006022205dc1e30e5902e605d85850b062d4a05bc371021901e602286a0807f003401f814b052a01e2055c0c918a21604629409f825608fc10e4091807a024203dc09f0156304a03cc25906ba052c03c40178a0a0df403d83170572005a056c08315e1029e14b825d045d025e30f8105027102562848283046e073405c408781360f0405f40638d4201240314085889a12c2038c683008a057c167814f08e212b415680ac80c313fc1e3401f8a7e0de200cc3710049003e0b68345014600640078019005e007c030405d802a0fec3264043817a14fc08a837d044211941b1401982da028c00c4029812e148200cc3450382014c27e801500320df4046891705ca01ec28a82e90c6900661a281c1008600a405380190182121c0f180e28033039c139805d010e00640388669010a037404a829f168d029e0e080a70b0a15fc63b832116a1029e27e83b103262cfc5a6837f031a2104555408784e619a463a8b4103c6227c161808700e22f5a02ec0a703c60c241128b4080530d140e0804300a60e2c6708691018e00a406080d1016e0e540fa845b090e017415a8274805309cc33480e9172a00a45ae40e9844a343c63a828d17ad031e08b81c100861a440638273025a0cfc1bf80cf1561039e26081af03262aa2071cb430afa2d1a068cc670afa318a063c0cf0269029e05380c10362168405b40c198e215f463a40a78e4e1d5466d80a680170cfc08480e90015))) (q (ReplayFast.packedGroup 6 0xdc5518215019e2cac04a8b088003003c00085850045000600280d919223454002801700a200042fb84730b1e0b1c124853d09f6194c21c81190c660a6c3488639165d001600780090016009c00380010b0a1134002801109f6163c12484730052020c21c400582f6002c0048007000200340078585004e005c1f280cf000a00640418691075a32440408b2f0d960e8c27c400b8012003c0bd81c1002a00c46488a01019e001469e800b003e131a006c00f002e05ec00640278056003c004800700021614284801702f60044016800d801211340138005051a0032015c009001e001c00b858f04920a14000844d0b0a13d401485af07be00341c9807504dd00360068b2480530a140158000802f003c00b8009007a161401f8000803f00240bd844f089a00ec002401783c600f4007857f0b0a0044000853f009a007c27d862d0ca6019a007c00f0012005c00dc0430161005e00180171652078c0078009183e020c61b801b00fe011c00580a50af61604008802380a2000200dc00303c6006c005802301b230ca00dc0030a7a051c2af8c3306da109a00bc00f03ce0022007c003010630dc0078c1f002e00441a280030af630cc00d81171652227c0d687590815006e001832b067e102c1de40178006003c0e08c1e801f000c17e80070002003c5948691000605ec17e80070002003c5948351000a0cd414684df0f7600e2007c00314a229540f1837101fa19ec0c08cc500b60164183851b0bfe0d5424083a70846111c2668713090200cc1f44007807e006c001815118660144008800f0e4e020c0318c37042a2b7c03f80070212005c59480c50a8a00d41958028801f000c028800e807f05ec1a880cf0026001200dc0030036307a007c0110af6003a01dc0130001003626f800c8073026400540338afa00f2015c6210ae6182a014c1ad0779009e3488b24803b0dc4660401996561a445dc400f810630da000c0030002003c0518bf6801f000461c802b1662033c5df8671010601140078065001500066138c39004e1a445988001001200e40374001803a0e7c0148001000630e40248c2700320044067809f177d00760248c270032004401f8049184e00cc598801d000630e40f1803b019e02545df401d800630e416c801c80930054014c02901ae2efa020c0bf010e026c1e282b08033000c61c803307ca006201fc3ab17ed00e62c18083188500ce001802a806315fc008400f801e01a200cc0191872033c5df803300120b6457083ad072600c461e403380de2cc2018c50906560c941c88c3907ca00ac59880cf177e025428c8008805730e40678691177d00a60018088804f30e400ec0cf177d006e009875e803315fc2be8c38802f078c66d804f01a5004e009802f01c20a6438a80990e661a4438c82310022005c5f58c1f164a15fc0d04017803a038414c80990e6600440618009002e1a4438c8d4d04620dc400c8b290036188401381c2803714ec30e86170036154c169822302ad009e07080990e66004434880c3001200741b88b290afe009a00ec0e105321c5404c86910e66004406180090e3208c429d802901322fac59282d103c61acc357867b198a325c02c835500ee02bc1c8808b03da01b45bb401781c20a6438a80990e661a4438c8231018614ec1b6802f001200440148beb164a0b440f1801d0d66110433d861f06d6016c09f80168053026406180090e3208c414c801d0882187c30e836b002e188409f8029011e2ca40f1877501f900a61f282070385007604c83570dfa336c00e82d11652050c592401d8132023c0a18bea8037156c2aa83bf0971005e14c8139097e1af43254013802a14ec38c8d4d053200cc27e801706b618bc02e801b0026058430f8097020a12dc06a80f8803713f419c83830ec5005e11485cb0c2d004e696816680230044001807c80232eec0088bf3002e020c0aa8691165a078c0098045003607b405980af00222fcc0f1815504e60c0433e828500ae04fc167401b80222fcc0f1801d03b205546454017977600445f980e10e320d6c61a823100be1a440d08b2c802305ec01583c6801b1eec0054009802e00240088c1c8013003404e858f00120a6461885850d22053417b8bed07422c9a004c01b00122fb200dc083185e160c00d8add019e00e4340803d164d00360068c2c8037158c3738273137e30ac1988029036a0eb42108523185a0f7c28181ba80270294005400d801a2fb4009801a801b020c006801b80360272006c011183a0f942bf85870792001c56e8029013a00340088c1d07260cac01f81510fb604ec2fd8b2700e20a141d0402987ca30ac04182e1185d006e00d8691164e15fc115822d014205f4004401b9a8609145f68d3d001615fc0328b26802307046168011185e15ec1a28c2b0d3a1c5c27e801b0d420cfc3b683df0346028c118811c803707046168011185e15ec1a28273137e30ac56e800917da00a40da8685164d004627e8031038230b40b68c290afe028c5f68add007a2c9c00880288013028c00483ab185900260048017800630a2004c0170b0e307461583e500820eb456e800900d6006a020c23109c6020c617403f865602aa008cc290afe00f459380cf007200fc008402997da161c61581b509fa045c1c5832b077a30bc20c8c290afe09cc01489bf0ada1cc421081df0462) (q (ReplayFast.packedGroup 2 0x400280a30006001404c802100f6023c0678073174500160308003013200bc0478beb000e0014004801317ee16142268691003a2c62002c00700421a4403c8004800f02640178ba3000600bc02a4005873e010411c4001800a003c00b8001002215fc00d853d0e4e32d40f38025164a194c2dc8b2f0656) (ReplayFast.packedGroup 0 0x2f0132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23651 : (runProg 6 (evenMask 217) (s23651,get4 s23651 0) p23651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h74 h75 h85 h89 h99 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u99 (R u75 (R u65 Z129 65) 75) 99)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s23651 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5143,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z6296,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2183,Z7529,Z2183,Z2183⟩,Z3117⟩,⟨⟨Z298,Z5387,Z298,Z298⟩,⟨(R u96 Z1457 96),Z6624,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2352 48),Z3385⟩,⟨⟨Z565,Z5658,Z565,Z565⟩,⟨(R (R Z1733 u33 33) u50 50),Z6894,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2556 113),Z3665⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5872,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u118 Z1960 118),Z7105,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u49 Z2904 49),Z3881⟩⟩,⟨⟨⟨Z161,Z5217,Z161,Z161⟩,⟨(R u96 Z1241 96),Z6342,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2249 48),Z7591,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3158⟩,⟨⟨Z341,Z5427,Z341,Z341⟩,⟨(R u32 Z1530 32),Z6716,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2402 48),Z3456⟩,⟨⟨Z646,Z5727,Z646,Z646⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6956,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R (R Z2651 u50 50) u51 51),Z3762⟩,⟨⟨Z967,Z5992,Z967,Z967⟩,⟨(R u99 Z2021 99),Z7172,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2985,Z4803⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5291,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6392,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2295,Z7631,Z2295,Z2295⟩,Z3234⟩,⟨⟨Z382,Z5540,Z382,Z382⟩,⟨(R u32 Z1577 32),Z6779,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2456 48),Z3506⟩,⟨⟨Z680,Z5770,Z680,Z680⟩,⟨(R u99 Z1850 99),Z7016,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u118 Z2764 118),Z3825⟩,⟨⟨Z1025,Z6046,Z1025,Z1025⟩,⟨(R u112 Z2071 112),Z7445,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3023 u51 51),Z4875⟩⟩,⟨⟨⟨Z277,Z5334,Z277,Z277⟩,⟨(R u89 Z1401 89),Z6444,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2333,Z7797,Z2333,Z2333⟩,Z3320⟩,⟨⟨(R u74 Z504 74),Z5571,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1644 96),Z6817,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2483 112),Z3615⟩,⟨⟨Z765,Z5836,Z765,Z765⟩,⟨Z1912,Z7079,Z1912,Z1912⟩,(R u55 Z2796 55),Z3861⟩,⟨⟨(R u21 Z1100 21),Z6114,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2139,Z7477,Z2139,Z2139⟩,Z3060,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5164,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6312,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2218,Z7544,Z2218,Z2218⟩,(R Z3127 u53 53)⟩,⟨⟨Z309,Z5399,Z309,Z309⟩,⟨(R u21 Z1480 21),Z6648,(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2362 48),Z3397⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5679,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨Z1749,Z6933,Z1749,Z1749⟩,(R u113 (R u99 Z2604 99) 113),Z3697⟩,⟨⟨Z920,Z5930,Z920,Z920⟩,⟨(R u118 Z1967 118),Z7146,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2949,Z4751⟩⟩,⟨⟨⟨Z180,Z5234,Z180,Z180⟩,⟨(R u89 Z1281 89),Z6348,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2259 48),Z7605,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z349 u67 67),Z5484,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1535 32),Z6724,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2410 48),Z3465⟩,⟨⟨Z653,Z5743,Z653,Z653⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z6964,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,Z2671,Z3767⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6004,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u48 Z2041 48),Z7404,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2994 u121 121),Z4816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5304,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6410,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2310,Z7746,Z2310,Z2310⟩,(R Z3261 u119 119)⟩,⟨⟨Z403,Z5548,Z403,Z403⟩,⟨(R u96 Z1600 96),Z6786,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2465 48),Z3519⟩,⟨⟨(R Z697 u10 10),Z5788,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u99 Z1854 99),Z7024,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u118 Z2776 118),Z3830⟩,⟨⟨Z1036,Z6063,Z1036,Z1036⟩,⟨Z2083,Z7451,Z2083,Z2083⟩,Z3035,Z4903⟩⟩,⟨⟨⟨Z284,Z5338,Z284,Z284⟩,⟨(R u32 Z1419 32),Z6540,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2338,Z7805,Z2338,Z2338⟩,Z3328⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5577,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1649 96),Z6857,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3619⟩,⟨⟨Z777,Z5852,Z777,Z777⟩,⟨(R Z1922 u97 97),Z7085,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3867⟩,⟨⟨(R u118 Z1141 118),Z6130,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z2159 u10 10),Z7488,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3075,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5186,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1215 32),Z6322,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2226 99),Z7550,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3146⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5412,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1498 89),Z6666,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2376 112),Z3433⟩,⟨⟨Z621,Z5700,Z621,Z621⟩,⟨(R Z1759 u97 97),Z6940,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 (R u99 Z2617 99) 113),Z3704⟩,⟨⟨(R Z933 u81 81),Z5956,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1977,Z7155,Z1977,Z1977⟩,Z2959,Z4769⟩⟩,⟨⟨⟨Z186,Z5267,Z186,Z186⟩,⟨Z1307,Z6370,Z1307,Z1307⟩,⟨(R u112 Z2273 112),Z7611,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u118 Z3201 118)⟩,⟨⟨Z354,Z5514,Z354,Z354⟩,⟨(R u96 Z1549 96),Z6733,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2430 112),Z3493⟩,⟨⟨Z660,Z5748,Z660,Z660⟩,⟨Z1834,Z6970,Z1834,Z1834⟩,Z2675,Z3774⟩,⟨⟨Z993,Z6022,Z993,Z993⟩,⟨(R u48 Z2048 48),Z7410,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2999,Z4848⟩⟩,⟨⟨⟨Z262,Z5312,Z262,Z262⟩,⟨(R (R Z1381 u11 11) u25 25),Z6421,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2314,Z7752,Z2314,Z2314⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z5561,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1604 96),Z6792,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2473 112),Z3564⟩,⟨⟨Z706,Z5813,Z706,Z706⟩,⟨Z1871,Z7035,Z1871,Z1871⟩,(R u118 Z2780 118),Z3848⟩,⟨⟨Z1040,Z6076,Z1040,Z1040⟩,⟨(R u9 Z2102 9),Z7465,(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R Z3047 u121 121),Z5001⟩⟩,⟨⟨⟨Z288,Z5360,Z288,Z288⟩,⟨(R u32 Z1430 32),Z6564,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2342,Z7820,Z2342,Z2342⟩,Z3337⟩,⟨⟨(R u75 Z545 75),Z5582,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1653 96),Z6867,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3635⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5864,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1931,Z7092,Z1931,Z1931⟩,(R u55 Z2847 55),Z3873⟩,⟨⟨(R u55 Z1155 55),Z6142,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2167,Z7495,Z2167,Z2167⟩,Z3101,Z5088⟩⟩⟩,⟨⟨⟨⟨Z141,Z5203,Z141,Z141⟩,⟨(R u96 Z1229 96),Z6328,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u75 Z2231 75),Z7565,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3154 u121 121)⟩,⟨⟨Z330,Z5416,Z330,Z330⟩,⟨(R u89 Z1511 89),Z6708,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2386 112),Z3451⟩,⟨⟨(R u9 Z630 9),Z5706,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u99 Z1796 99),Z6946,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2647,Z3756⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5974,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u99 Z2004 99),Z7161,(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R Z2968 u50 50),Z4779⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5280,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1333 u10 10),Z6375,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2280 112),Z7617,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u55 Z3222 55)⟩,⟨⟨Z360,Z5531,Z360,Z360⟩,⟨(R u96 Z1560 96),Z6740,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2434 112),Z3500⟩,⟨⟨(R Z667 u73 73),Z5752,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u99 Z1845 99),Z6998,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2680,Z3800⟩,⟨⟨Z1015,Z6030,Z1015,Z1015⟩,⟨(R u112 Z2064 112),Z7417,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3009,Z4859⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5324,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1390 89),Z6426,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2328,Z7758,Z2328,Z2328⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z500 74),Z5565,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1628 32),Z6799,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2478 112),Z3575⟩,⟨⟨(R Z747 u11 11),Z5831,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7072,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u118 Z2784 118),Z3855⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6096,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7471,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3052,Z5050⟩⟩,⟨⟨⟨Z294,Z5372,Z294,Z294⟩,⟨(R u96 Z1444 96),Z6606,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2346,Z7842,Z2346,Z2346⟩,Z3372⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5597,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1657 96),Z6886,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2552 113),Z3654⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5868,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1953 118),Z7099,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z2891 u119 119),Z3877⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z6162,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u74 Z2172 74),Z7523,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3108,Z5107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5147,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6298,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2189,Z7539,Z2189,Z2189⟩,Z3118⟩,⟨⟨Z299,Z5389,Z299,Z299⟩,⟨(R u96 Z1458 96),Z6628,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2359 48),Z3388⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5668,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6895,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2557 113),Z3668⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5879,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1962 118),Z7106,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u49 Z2907 49),Z3886⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5225,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z6343,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2253 48),Z7594,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3164⟩,⟨⟨Z342,Z5430,Z342,Z342⟩,⟨(R u32 Z1531 32),Z6718,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2405 48),Z3460⟩,⟨⟨Z647,Z5728,Z647,Z647⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z6957,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,(R (R Z2652 u50 50) u51 51),Z3763⟩,⟨⟨Z969,Z5998,Z969,Z969⟩,⟨(R Z2027 u119 119),Z7398,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2988,Z4804⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5293,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1340 89),Z6396,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2306,Z7632,Z2306,Z2306⟩,(R Z3258 u119 119)⟩,⟨⟨Z385,Z5541,Z385,Z385⟩,⟨(R u32 Z1578 32),Z6780,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2457 48),Z3510⟩,⟨⟨(R Z692 u10 10),Z5784,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u99 Z1851 99),Z7019,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u118 Z2770 118),Z3827⟩,⟨⟨Z1031,Z6048,Z1031,Z1031⟩,⟨(R u112 Z2073 112),Z7446,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3025 u51 51),Z4896⟩⟩,⟨⟨⟨Z281,Z5335,Z281,Z281⟩,⟨(R u89 (R u75 Z1402 75) 89),Z6446,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2334,Z7800,Z2334,Z2334⟩,Z3322⟩,⟨⟨(R u74 Z505 74),Z5573,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1645 96),Z6841,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2484 112),Z3616⟩,⟨⟨(R u75 Z767 75),Z5837,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1918 u97 97),Z7080,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u55 Z2797 55),Z3862⟩,⟨⟨(R u21 Z1101 21),Z6116,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2142,Z7478,Z2142,Z2142⟩,Z3061,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5183,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1203 32),Z6318,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u75 Z2219 75),Z7545,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3130 u53 53)⟩,⟨⟨Z310,Z5400,Z310,Z310⟩,⟨(R u21 Z1481 21),Z6652,(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u48 Z2363 48),Z3401⟩,⟨⟨(R u75 Z600 75),Z5686,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1751,Z6936,Z1751,Z1751⟩,(R u113 Z2605 113),Z3699⟩,⟨⟨Z921,Z5942,Z921,Z921⟩,⟨(R u118 Z1969 118),Z7150,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2950,Z4754⟩⟩,⟨⟨⟨Z182,Z5242,Z182,Z182⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6350,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2260 48),Z7606,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z351 u67 67),Z5487,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1546 96),Z6725,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2411 48),Z3488⟩,⟨⟨Z654,Z5744,Z654,Z654⟩,⟨Z1818,Z6965,Z1818,Z1818⟩,Z2672,Z3769⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6008,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u48 Z2044 48),Z7405,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2995 u121 121),Z4817⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5305,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u74 Z1353 74),Z6412,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2311,Z7747,Z2311,Z2311⟩,(R Z3262 u119 119)⟩,⟨⟨Z404,Z5550,Z404,Z404⟩,⟨(R u96 Z1601 96),Z6787,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2469 48),Z3521⟩,⟨⟨(R u74 Z702 74),Z5795,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1856,Z7025,Z1856,Z1856⟩,(R u118 Z2777 118),Z3831⟩,⟨⟨Z1037,Z6064,Z1037,Z1037⟩,⟨(R u9 Z2087 9),Z7452,(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3043,Z4916⟩⟩,⟨⟨⟨Z285,Z5339,Z285,Z285⟩,⟨(R u32 Z1420 32),Z6544,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2339,Z7806,Z2339,Z2339⟩,Z3331⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5579,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1650 96),Z6860,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5857,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1923 u97 97),Z7087,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3868⟩,⟨⟨(R Z1142 u85 85),Z6132,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2164,Z7491,Z2164,Z2164⟩,Z3078,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5189,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1218 32),Z6323,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u75 Z2228 75),Z7551,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3147⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5413,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1499 89),Z6668,(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2377 112),Z3434⟩,⟨⟨Z622,Z5701,Z622,Z622⟩,⟨(R Z1761 u97 97),Z6943,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2628,Z3708⟩,⟨⟨(R Z934 u81 81),Z5958,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u55 Z1991 55),Z7156,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2962,Z4770⟩⟩,⟨⟨⟨Z187,Z5269,Z187,Z187⟩,⟨Z1322,Z6372,Z1322,Z1322⟩,⟨(R u112 Z2274 112),Z7612,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u118 Z3202 118)⟩,⟨⟨Z356,Z5520,Z356,Z356⟩,⟨(R u96 Z1556 96),Z6734,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2431 112),Z3495⟩,⟨⟨Z664,Z5749,Z664,Z664⟩,⟨Z1837,Z6993,Z1837,Z1837⟩,Z2676,Z3793⟩,⟨⟨Z999,Z6024,Z999,Z999⟩,⟨(R u48 Z2050 48),Z7413,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3002,Z4854⟩⟩,⟨⟨⟨Z263,Z5313,Z263,Z263⟩,⟨(R Z1382 u25 25),Z6422,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2315,Z7753,Z2315,Z2315⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z496 74),Z5562,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1605 96),Z6793,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2474 112),Z3566⟩,⟨⟨(R u74 Z714 74),Z5815,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1873,Z7036,Z1873,Z1873⟩,(R u118 Z2781 118),Z3849⟩,⟨⟨Z1041,Z6080,Z1041,Z1041⟩,⟨(R Z2104 u33 33),Z7466,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3048 u121 121),Z5007⟩⟩,⟨⟨⟨Z289,Z5362,Z289,Z289⟩,⟨(R u32 Z1431 32),Z6568,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2343,Z7821,Z2343,Z2343⟩,Z3339⟩,⟨⟨(R u75 Z548 75),Z5584,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1654 96),Z6868,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 (R u113 Z2549 113) 118),Z3637⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5865,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1948 u54 54),Z7093,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2866 u54 54),Z3874⟩,⟨⟨(R u21 Z1159 21),Z6144,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2168,Z7498,Z2168,Z2168⟩,Z3103,Z5092⟩⟩⟩,⟨⟨⟨⟨Z158,Z5208,Z158,Z158⟩,⟨(R u96 Z1232 96),Z6338,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u99 (R u75 Z2233 75) 99),Z7566,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,Z3155⟩,⟨⟨Z335,Z5417,Z335,Z335⟩,⟨(R Z1516 u85 85),Z6710,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2387 112),Z3452⟩,⟨⟨(R u9 Z631 9),Z5707,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u99 Z1797 99),Z6949,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2648,Z3758⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5978,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z2010 99),Z7162,(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R Z2970 u50 50),Z4784⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5284,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u89 Z1335 89),Z6376,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2281 112),Z7620,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u55 Z3225 55)⟩,⟨⟨Z377,Z5534,Z377,Z377⟩,⟨(R u96 Z1561 96),Z6741,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2435 112),Z3501⟩,⟨⟨(R Z669 u73 73),Z5760,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u99 Z1846 99),Z6999,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u118 (R u113 Z2712 113) 118),Z3820⟩,⟨⟨Z1018,Z6032,Z1018,Z1018⟩,⟨(R u112 Z2065 112),Z7420,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3018,Z4860⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5328,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u75 Z1394 75),Z6428,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2329,Z7766,Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z501 74),Z5568,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1629 32),Z6808,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2479 112),Z3595⟩,⟨⟨Z748,Z5832,Z748,Z748⟩,⟨Z1899,Z7074,Z1899,Z1899⟩,(R u118 Z2785 118),Z3856⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z6100,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7472,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3054,Z5053⟩⟩,⟨⟨⟨Z295,Z5374,Z295,Z295⟩,⟨(R u96 Z1446 96),Z6608,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2347,Z7852,Z2347,Z2347⟩,Z3378⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5624,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1658 96),Z6888,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u118 (R u113 Z2553 113) 118),Z3656⟩,⟨⟨Z883,Z5869,Z883,Z883⟩,⟨Z1955,Z7100,Z1955,Z1955⟩,(R u49 Z2895 49),Z3878⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z6164,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u74 Z2177 74),Z7524,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3109,Z5111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5148,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6300,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2211 u11 11) u35 35),Z7540,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,Z3121⟩,⟨⟨Z300,Z5393,Z300,Z300⟩,⟨Z1466,Z6632,Z1466,Z1466⟩,(R u48 Z2360 48),Z3394⟩,⟨⟨(R Z590 u11 11),Z5669,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6900,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2558 113),Z3670⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5882,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1963,Z7130,Z1963,Z1963⟩,(R u49 Z2910 49),Z4736⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5227,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z6344,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2254 48),Z7595,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3165⟩,⟨⟨(R Z347 u67 67),Z5453,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1532 32),Z6721,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2407 48),Z3462⟩,⟨⟨Z648,Z5730,Z648,Z648⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z6961,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,Z2664,Z3764⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6000,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2038 48),Z7401,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2991,Z4805⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5298,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6398,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2307,Z7742,Z2307,Z2307⟩,(R Z3259 u119 119)⟩,⟨⟨Z391,Z5543,Z391,Z391⟩,⟨(R u32 Z1582 32),Z6783,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2461 48),Z3512⟩,⟨⟨(R Z694 u10 10),Z5785,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u99 Z1852 99),Z7020,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u118 Z2774 118),Z3828⟩,⟨⟨Z1034,Z6050,Z1034,Z1034⟩,⟨(R u112 Z2074 112),Z7447,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3031,Z4897⟩⟩,⟨⟨⟨Z282,Z5336,Z282,Z282⟩,⟨(R u75 Z1406 75),Z6448,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2335,Z7801,Z2335,Z2335⟩,Z3324⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5574,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1646 96),Z6842,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2485 112),Z3617⟩,⟨⟨(R u75 Z768 75),Z5847,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1919 u97 97),Z7081,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u55 Z2807 55),Z3863⟩,⟨⟨(R u118 Z1137 118),Z6118,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2144,Z7486,Z2144,Z2144⟩,Z3066,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5184,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1209 32),Z6320,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2223 99),Z7546,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R Z3131 u53 53)⟩,⟨⟨Z320,Z5409,Z320,Z320⟩,⟨(R u21 Z1486 21),Z6662,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2364 48),Z3403⟩,⟨⟨Z618,Z5692,Z618,Z618⟩,⟨Z1753,Z6938,Z1753,Z1753⟩,(R u113 (R u99 Z2615 99) 113),Z3701⟩,⟨⟨Z927,Z5946,Z927,Z927⟩,⟨(R u118 Z1970 118),Z7151,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2956,Z4758⟩⟩,⟨⟨⟨Z183,Z5253,Z183,Z183⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6362,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2261 48),Z7609,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z352 u67 67),Z5505,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1547 96),Z6728,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2428 112),Z3489⟩,⟨⟨Z658,Z5745,Z658,Z658⟩,⟨Z1830,Z6968,Z1830,Z1830⟩,Z2673,Z3771⟩,⟨⟨Z989,Z6018,Z989,Z989⟩,⟨(R u48 Z2045 48),Z7408,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2996 u121 121),Z4822⟩⟩,⟨⟨⟨Z247,Z5306,Z247,Z247⟩,⟨Z1360,Z6418,Z1360,Z1360⟩,⟨Z2312,Z7748,Z2312,Z2312⟩,Z3264⟩,⟨⟨Z405,Z5558,Z405,Z405⟩,⟨(R u96 Z1602 96),Z6790,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2471 48),Z3524⟩,⟨⟨(R u74 Z703 74),Z5801,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1860,Z7026,Z1860,Z1860⟩,(R u118 Z2778 118),Z3842⟩,⟨⟨Z1038,Z6072,Z1038,Z1038⟩,⟨(R u9 Z2090 9),Z7461,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3044,Z4932⟩⟩,⟨⟨⟨Z286,Z5353,Z286,Z286⟩,⟨(R u32 Z1425 32),Z6548,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2340,Z7807,Z2340,Z2340⟩,Z3333⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5580,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1651 96),Z6861,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5859,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z7088,Z1924,Z1924⟩,Z2840,Z3869⟩,⟨⟨Z1148,Z6138,Z1148,Z1148⟩,⟨Z2165,Z7493,Z2165,Z2165⟩,Z3080,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5192,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 Z1219 32),Z6324,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2229 99),Z7554,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3152 u121 121)⟩,⟨⟨Z328,Z5414,Z328,Z328⟩,⟨(R u89 Z1504 89),Z6672,(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2378 112),Z3436⟩,⟨⟨(R u9 Z625 9),Z5702,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R Z1762 u97 97),Z6944,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2645,Z3712⟩,⟨⟨Z936,Z5960,Z936,Z936⟩,⟨(R u55 Z1993 55),Z7157,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2965,Z4774⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5272,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1325,Z6373,Z1325,Z1325⟩,⟨(R u112 Z2275 112),Z7615,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3207⟩,⟨⟨Z357,Z5526,Z357,Z357⟩,⟨(R u96 Z1558 96),Z6735,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2432 112),Z3496⟩,⟨⟨(R Z665 u73 73),Z5750,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1839 u35 35),Z6994,(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z2677,Z3794⟩,⟨⟨Z1005,Z6026,Z1005,Z1005⟩,⟨(R u112 Z2058 112),Z7415,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3005,Z4857⟩⟩,⟨⟨⟨Z267,Z5318,Z267,Z267⟩,⟨(R (R Z1383 u11 11) u25 25),Z6423,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2326,Z7756,Z2326,Z2326⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z497 74),Z5563,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1608 96),Z6796,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2475 112),Z3569⟩,⟨⟨Z721,Z5816,Z721,Z721⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7068,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u118 Z2782 118),Z3852⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6092,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2110,Z7467,Z2110,Z2110⟩,(R Z3049 u121 121),Z5028⟩⟩,⟨⟨⟨Z292,Z5368,Z292,Z292⟩,⟨(R u32 Z1432 32),Z6602,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2344,Z7822,Z2344,Z2344⟩,Z3357⟩,⟨⟨(R u75 Z557 75),Z5585,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1655 96),Z6871,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2550 113),Z3639⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5866,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1950 u54 54),Z7094,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u118 Z2878 118),Z3875⟩,⟨⟨(R u21 Z1160 21),Z6148,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2170,Z7499,Z2170,Z2170⟩,Z3104,Z5093⟩⟩⟩,⟨⟨⟨⟨Z159,Z5211,Z159,Z159⟩,⟨(R u96 Z1235 96),Z6340,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z7589,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,(R Z3156 u121 121)⟩,⟨⟨Z336,Z5422,Z336,Z336⟩,⟨(R u32 Z1521 32),Z6712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2389 112),Z3454⟩,⟨⟨Z634,Z5720,Z634,Z634⟩,⟨(R u99 Z1799 99),Z6952,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R Z2649 u50 50) u51 51),Z3759⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5980,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z2014 99),Z7170,(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R Z2971 u50 50),Z4785⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5287,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6378,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2285 112),Z7622,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u55 Z3226 55)⟩,⟨⟨Z378,Z5537,Z378,Z378⟩,⟨(R u32 Z1573 32),Z6746,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2436 112),Z3503⟩,⟨⟨(R Z670 u73 73),Z5764,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u99 Z1847 99),Z7000,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u118 (R u113 Z2713 113) 118),Z3821⟩,⟨⟨Z1019,Z6042,Z1019,Z1019⟩,⟨(R u112 Z2067 112),Z7421,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3020 u51 51),Z4863⟩⟩,⟨⟨⟨Z275,Z5330,Z275,Z275⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6440,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2330,Z7767,Z2330,Z2330⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 Z502 74),Z5569,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1636 32),Z6810,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2480 112),Z3613⟩,⟨⟨(R Z749 u11 11),Z5833,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1901,Z7075,Z1901,Z1901⟩,(R u118 Z2786 118),Z3859⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6110,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7473,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3055,Z5056⟩⟩,⟨⟨⟨Z296,Z5379,Z296,Z296⟩,⟨(R u96 Z1450 96),Z6620,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2348,Z3380⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5649,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1712,Z6891,Z1712,Z1712⟩,(R u118 (R u113 Z2554 113) 118),Z3661⟩,⟨⟨Z894,Z5870,Z894,Z894⟩,⟨(R u118 Z1956 118),Z7101,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u49 Z2898 49),Z3879⟩,⟨⟨(R u55 Z1167 55),Z6168,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u74 Z2180 74),Z7525,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3112,Z5114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5160,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1199 u119 119),Z6310,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u99 Z2217 99),Z7543,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3124⟩,⟨⟨Z308,Z5394,Z308,Z308⟩,⟨(R u21 Z1475 21),Z6644,(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u48 Z2361 48),Z3395⟩,⟨⟨(R Z591 u10 10),Z5671,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6932,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2603 113),Z3675⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5895,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1966 118),Z7145,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2946,Z4737⟩⟩,⟨⟨⟨Z178,Z5231,Z178,Z178⟩,⟨(R u96 Z1245 96),Z6346,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2255 48),Z7596,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3181⟩,⟨⟨(R Z348 u67 67),Z5464,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1533 32),Z6723,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2408 48),Z3463⟩,⟨⟨Z652,Z5731,Z652,Z652⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z6963,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,Z2668,Z3765⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6002,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u48 Z2039 48),Z7403,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2993 u121 121),Z4815⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5303,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1342 89),Z6400,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2309,Z7745,Z2309,Z2309⟩,Z3260⟩,⟨⟨Z401,Z5547,Z401,Z401⟩,⟨(R u96 Z1599 96),Z6785,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2462 48),Z3517⟩,⟨⟨Z695,Z5787,Z695,Z695⟩,⟨(R u99 Z1853 99),Z7021,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u118 Z2775 118),Z3829⟩,⟨⟨Z1035,Z6061,Z1035,Z1035⟩,⟨(R u112 Z2076 112),Z7450,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3032,Z4900⟩⟩,⟨⟨⟨Z283,Z5337,Z283,Z283⟩,⟨(R u32 Z1418 32),Z6538,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2337,Z7802,Z2337,Z2337⟩,Z3326⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5576,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1647 96),Z6847,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2487 112),Z3618⟩,⟨⟨Z774,Z5849,Z774,Z774⟩,⟨(R Z1920 u97 97),Z7082,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3866⟩,⟨⟨(R u118 Z1140 118),Z6120,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2158 u10 10),Z7487,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3067,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5185,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1212 32),Z6321,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z7549,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,Z3141⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5410,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1489 u25 25),Z6664,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2375 112),Z3432⟩,⟨⟨(R u9 Z619 9),Z5697,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1755,Z6939,Z1755,Z1755⟩,(R u113 Z2616 113),Z3703⟩,⟨⟨(R Z932 u81 81),Z5955,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1972,Z7152,Z1972,Z1972⟩,Z2958,Z4760⟩⟩,⟨⟨⟨Z185,Z5263,Z185,Z185⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6364,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2269 112),Z7610,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u118 Z3192 118)⟩,⟨⟨Z353,Z5508,Z353,Z353⟩,⟨(R u96 Z1548 96),Z6729,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2429 112),Z3491⟩,⟨⟨Z659,Z5746,Z659,Z659⟩,⟨Z1832,Z6969,Z1832,Z1832⟩,Z2674,Z3773⟩,⟨⟨Z992,Z6020,Z992,Z992⟩,⟨(R u48 Z2047 48),Z7409,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2997 u121 121),Z4825⟩⟩,⟨⟨⟨Z261,Z5309,Z261,Z261⟩,⟨Z1369,Z6420,Z1369,Z1369⟩,⟨Z2313,Z7751,Z2313,Z2313⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5559,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1603 96),Z6791,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2472 112),Z3525⟩,⟨⟨(R u74 Z704 74),Z5810,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1870,Z7034,Z1870,Z1870⟩,(R u118 Z2779 118),Z3847⟩,⟨⟨Z1039,Z6074,Z1039,Z1039⟩,⟨(R u9 Z2093 9),Z7462,(R u9 Z2093 9),(R u9 Z2093 9)⟩,(R Z3046 u121 121),Z4978⟩⟩,⟨⟨⟨Z287,Z5359,Z287,Z287⟩,⟨(R u32 Z1426 32),Z6560,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2341,Z7817,Z2341,Z2341⟩,Z3335⟩,⟨⟨(R u75 Z544 75),Z5581,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1652 96),Z6863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2511 113),Z3633⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5862,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1925,Z7089,Z1925,Z1925⟩,(R u55 Z2846 55),Z3872⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z6140,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u74 Z2166 74),Z7494,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3099,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5193,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1221 32),Z6326,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z7564,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,(R Z3153 u121 121)⟩,⟨⟨Z329,Z5415,Z329,Z329⟩,⟨(R u89 Z1505 89),Z6704,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2385 112),Z3437⟩,⟨⟨Z628,Z5704,Z628,Z628⟩,⟨(R Z1763 u97 97),Z6945,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2646,Z3716⟩,⟨⟨Z941,Z5970,Z941,Z941⟩,⟨(R u55 Z1997 55),Z7160,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R Z2967 u50 50),Z4775⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5277,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6374,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2279 112),Z7616,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3211⟩,⟨⟨Z359,Z5529,Z359,Z359⟩,⟨(R u96 Z1559 96),Z6738,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2433 112),Z3498⟩,⟨⟨(R Z666 u73 73),Z5751,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1843 u35 35),Z6995,(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2678,Z3799⟩,⟨⟨Z1014,Z6028,Z1014,Z1014⟩,⟨(R u112 Z2061 112),Z7416,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3006,Z4858⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5322,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6424,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2327,Z7757,Z2327,Z2327⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z498 74),Z5564,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1627 32),Z6798,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2476 112),Z3572⟩,⟨⟨Z738,Z5830,Z738,Z738⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7069,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u118 Z2783 118),Z3854⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6094,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7468,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R Z3051 u121 121),Z5049⟩⟩,⟨⟨⟨Z293,Z5371,Z293,Z293⟩,⟨(R u96 Z1440 96),Z6604,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2345,Z7841,Z2345,Z2345⟩,Z3359⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5586,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1656 96),Z6882,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2551 113),Z3641⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5867,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1951,Z7097,Z1951,Z1951⟩,(R u118 Z2882 118),Z3876⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z6160,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u74 Z2171 74),Z7500,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3105,Z5106⟩⟩⟩,⟨⟨⟨⟨Z160,Z5213,Z160,Z160⟩,⟨(R u96 Z1238 96),Z6341,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2248 48),Z7590,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3157 u121 121)⟩,⟨⟨Z340,Z5423,Z340,Z340⟩,⟨(R u32 Z1522 32),Z6713,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2390 112),Z3455⟩,⟨⟨(R u9 Z637 9),Z5724,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u99 Z1808 99),Z6953,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R (R Z2650 u50 50) u51 51),Z3760⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5990,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z2016 99),Z7171,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2984,Z4799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5288,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1337 89),Z6380,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2287 112),Z7630,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u55 Z3228 55)⟩,⟨⟨Z380,Z5538,Z380,Z380⟩,⟨(R u32 Z1575 32),Z6747,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2437 112),Z3505⟩,⟨⟨Z671,Z5765,Z671,Z671⟩,⟨(R u99 Z1848 99),Z7010,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2724 113),Z3823⟩,⟨⟨Z1024,Z6044,Z1024,Z1024⟩,⟨(R u112 Z2070 112),Z7422,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3021 u51 51),Z4868⟩⟩,⟨⟨⟨Z276,Z5332,Z276,Z276⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6442,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2332,Z7768,Z2332,Z2332⟩,Z3318⟩,⟨⟨(R u74 Z503 74),Z5570,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1642 32),Z6811,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2482 112),Z3614⟩,⟨⟨(R u75 Z761 75),Z5834,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1906,Z7076,Z1906,Z1906⟩,(R u55 Z2795 55),Z3860⟩,⟨⟨Z1095,Z6112,Z1095,Z1095⟩,⟨Z2136,Z7476,Z2136,Z2136⟩,Z3056,Z5058⟩⟩,⟨⟨⟨Z297,Z5381,Z297,Z297⟩,⟨(R u96 Z1452 96),Z6622,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2351 48),Z3384⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5652,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1723,Z6893,Z1723,Z1723⟩,(R u118 (R u113 Z2555 113) 118),Z3663⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5871,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u118 Z1958 118),Z7104,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u49 Z2901 49),Z3880⟩,⟨⟨(R Z1195 u85 85),Z6294,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u74 Z2182 74),Z7528,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3115,Z5137⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23651 ok23651)
