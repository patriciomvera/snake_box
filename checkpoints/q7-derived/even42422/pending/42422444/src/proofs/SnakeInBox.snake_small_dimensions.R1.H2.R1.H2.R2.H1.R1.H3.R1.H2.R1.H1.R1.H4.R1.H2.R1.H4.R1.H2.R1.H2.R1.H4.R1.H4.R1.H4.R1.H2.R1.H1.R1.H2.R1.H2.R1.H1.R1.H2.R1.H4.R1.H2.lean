import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s34856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 7526983236581629083676) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 88520082333708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676901) (lf 8707601871202370748430) (lf 15906676901) (lf 15906676901))) (node (node (lf 111060205011083) (lf 3539313) (lf 111060205011083) (lf 111060205011083)) (node (lf 12483739828) (lf 7822194193255813709854) (lf 12483739828) (lf 12483739828)) (node (lf 7583965257) (lf 108862456905750) (lf 7583965257) (lf 7583965257)) (node (lf 16174948529) (lf 9224470997635414523926) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 6862900443329807499280) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624193450011) (lf 8043600163634562908200) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116066455) (lf 141300801781834) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702429936633724986) (lf 945866983562952778) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1286173) (lf 9371702677753190219800) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 7822320302841473335342) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 6051171644292049518604) (lf 14832853197) (lf 14832853197)) (lf 3285391))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 3020201997) (lf 9297933718055750565916) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 108862456791048) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925323) (lf 945864782929084430) (lf 1925323) (lf 1925323))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443154597) (lf 9297978755151535980574) (lf 16443154597) (lf 16443154597)) (node (lf 185823237144659) (lf 13288611866) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528305913909) (lf 135253084110874) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558702772356) (lf 9297933711458680799248) (lf 116558702772356) (lf 116558702772356)) (node (lf 8389107741) (lf 9150512894450206359592) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1157562559026380908) (lf 5973286937) (lf 5973286937)) (node (lf 9372076526007534436538) (lf 135253219377220) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 52228882915343) (lf 9150368770466037219352) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 9150485880549023481910) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 882782497342177292) (lf 6376054815) (lf 6376054815)) (lf 3293453))) (node (node (node (lf 40133315338245) (lf 3457359) (lf 40133315338245) (lf 40133315338245)) (node (lf 1062952877763625100) (lf 8043618171436002656284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 882782501436162060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 108861717692438) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603766799) (lf 927848735823216664) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292311) (lf 9150485867354883948574) (lf 12819292311) (lf 12819292311)) (node (lf 134704738771155) (lf 108862658322468) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618382004) (lf 1062940782531280932) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118208171548823) (lf 7526974227183351070744) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 738665108095582216) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345131228) (lf 1108000970610720842) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270361) (lf 9371765728147973521432) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 9298239979323086733370) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 945847190608822284) (lf 778321) (lf 778321)) (lf 3490073))) (node (node (node (lf 900812294652502148) (lf 3318163) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288702993) (lf 9372080982320913285148) (lf 3288702993) (lf 3288702993)) (node (lf 14966972619) (lf 738678859104550926) (lf 14966972619) (lf 14966972619)) (node (lf 17114734767) (lf 891820488425766934) (lf 17114734767) (lf 17114734767))) (node (node (lf 927828394321764490) (lf 1144046259834699888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639513) (lf 9371927861033094037534) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470487) (lf 129753513468012) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050111280234678) (lf 1108015261711958052) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462601) (lf 9150296712871999160344) (lf 101715094462601) (lf 101715094462601)) (node (lf 9371806279240076607646) (lf 8043699245025388494892) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126021967399051474) (lf 945847190340386824) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 2105473)) (node (node (lf 810742502202318980) (lf 9298086838244058185752) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7969930299079227113608) (lf 9372026965513663807564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105565) (lf 1126035156169080844) (lf 2105565) (lf 2105565)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 8855148809891132719132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388921925) (lf 141303082745889) (lf 44535388921925) (lf 44535388921925)) (node (lf 1099008066820014244) (lf 909818393724010510) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (node (lf 16241868982) (lf 9297933719155262193694) (lf 16241868982) (lf 16241868982)) (node (lf 14027448521) (lf 1098966829831716886) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 945846087204503578) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559501) (lf 9297870661063897497616) (lf 114910844559501) (lf 114910844559501)) (node (lf 16845889723) (lf 8043618178033072422952) (lf 16845889723) (lf 16845889723)) (node (lf 9076770979996205891734) (lf 1157540566511796298) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204713140411) (lf 1126010968658100298) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10478164982626875817996) (lf 7527046284777389129752) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1515697) (lf 9298239972726016966702) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 7748272099076415275020) (lf 16980353237) (lf 16980353237)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 7600842270470639566876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 135250735857672) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 1107996568537612302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058213) (lf 7822257243650597011486) (lf 12685058213) (lf 12685058213)) (node (lf 8929206034056162730178) (lf 115457378631706) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641320629) (lf 135253486813210) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087519273092) (lf 7379535378184181071888) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16980091067) (lf 9298140890235679752232) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 6051162634893771505672) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019261) (lf 9002956971651933814852) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52231030431759) (lf 7379508360984463310872) (lf 52231030431759) (lf 52231030431759)) (node (lf 1459212463857246212) (lf 7896107285733515526202) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070935) (lf 1098955282677186572) (lf 14967070935) (lf 14967070935)) (lf 3408145))) (node (node (node (lf 79791760605864921497911300) (lf 3277139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1360121175547961358) (lf 9371783744745506291740) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1695823) (lf 1157540562351046668) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 747687708163604502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794823) (lf 981891931620196380) (lf 43432789794823) (lf 43432789794823)) (node (lf 16577388695) (lf 8043699237328807100446) (lf 16577388695) (lf 16577388695)) (node (lf 14832804051) (lf 1157554857613033508) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672243) (lf 7453367401470543560740) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117658348617879) (lf 6346391613663047041048) (lf 117658348617879) (lf 117658348617879)) (node (lf 8523341871) (lf 8043591158634331406380) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 135249057234952) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872510601273245884) (lf 1108015264798965842) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319065) (lf 8043618169236979400728) (lf 1319065) (lf 1319065)) (node (lf 117661570228418) (lf 9371864833728054919240) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056861) (lf 1125991175703969804) (lf 1056861) (lf 1056861)) (lf 3277083))) (node (node (node (lf 1812045835) (lf 3473761) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 6715371534432717832222) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 108862456840206) (lf 122609439662223) (lf 122609439662223)) (node (lf 15772278959) (lf 945864783465955350) (lf 15772278959) (lf 15772278959))) (node (node (lf 1187857) (lf 7526956208386795044880) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 9372080983420424912926) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 141304022745210) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710125068344) (lf 909834888009039940) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 32437673631771) (lf 6420223625954293252120) (lf 32437673631771) (lf 32437673631771)) (node (lf 499769) (lf 8043708252224643252268) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 1125991175435534344) (lf 1810525) (lf 1810525)) (lf 1056881)) (node (node (lf 1026919682631049348) (lf 9150548914451132366872) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 50033081294923) (lf 9372026966613175435342) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777825) (lf 8707538820807587446798) (lf 1777825) (lf 1777825)) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 3959808045) (lf 6420223628153316507676) (lf 3959808045) (lf 3959808045)) (node (lf 42336231399437) (lf 725156514947497992) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098313) (lf 135251071451150) (lf 8121098313) (lf 8121098313))) (node (node (lf 81000834017453136196747268) (lf 3539321) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716799950966136868) (lf 8855220868584682405918) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 1157562553255018518) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 13288914970) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252833928) (lf 6862963493724590800912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 7600959370658021179432) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 1126010968322555978) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857179) (lf 1126015366704611410) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 12684861581) (lf 6715398552731947221016) (lf 12684861581) (lf 12684861581)) (node (lf 2105521) (lf 8043618184630142189620) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 675616911664529420) (lf 16980353181) (lf 16980353181)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 6863008536317934354460) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 725162012774154252) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329504812) (lf 1108015260235563022) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1396149973103861782) (lf 9150422816960100646942) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1089990970954113218) (lf 134151224066074) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028021) (lf 1126015363751493658) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47830836387863) (lf 9372026932528314974224) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 6641611587432091074604) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 1107962483273990152) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 1126035159927177284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 855771900802154638) (lf 7379517368183718068248) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907571875973) (lf 9371864826031473524794) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038159) (lf 891802895568371724) (lf 14967038159) (lf 14967038159)) (lf 3522833))) (node (node (node (lf 110512261111941) (lf 3424597) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 8043708243428550230044) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 1157559254048997388) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007368016167116) (lf 882796796496609302) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81605370723245044522893318) (lf 1080971123556745246) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515577) (lf 9371864810638310735902) (lf 1515577) (lf 1515577)) (node (lf 14564368581) (lf 1157562554194542628) (lf 14564368581) (lf 14564368581)) (node (lf 136905775308983) (lf 909835987386449956) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 7379535393577343860780) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 7748371176069194350600) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889002893577273406) (lf 1126035163148402804) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1315079681447624741) (lf 9298059816646293913624) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614661) (lf 9371927884122838220872) (lf 114912455614661) (lf 114912455614661)) (node (lf 106390194915959185433296928) (lf 135253218918412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391773))) (node (node (node (lf 122891) (lf 3178861) (lf 122891) (lf 122891)) (node (lf 16174686383) (lf 7822176178857304195102) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 135250735906830) (lf 1712209) (lf 1712209)) (node (lf 131957100495022) (lf 1126008768561102870) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 26939175854089) (lf 6420169578360718196752) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 6715425583125804515368) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 945863684692525124) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315055288) (lf 135253084913732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738724379) (lf 7379454317788934766616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056825) (lf 9298239971626505338924) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 1126008767621578760) (lf 6241869853) (lf 6241869853)) (lf 2105585)) (node (node (lf 11678318759) (lf 9372062965723380514840) (lf 11678318759) (lf 11678318759)) (node (lf 120410416455883) (lf 9372081014206750490710) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925349) (lf 882783596853805070) (lf 1925349) (lf 1925349)) (lf 3195179)))) (node (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 163831125229578) (lf 6641602571436743295004) (lf 163831125229578) (lf 163831125229578)) (node (lf 59928551661581) (lf 88519813054472) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941739) (lf 7748515294555805351950) (lf 1941739) (lf 1941739))) (node (node (lf 95118293049483) (lf 3277179) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685058213) (lf 8043591150937750011934) (lf 12685058213) (lf 12685058213)) (node (lf 16174948497) (lf 17248337946) (lf 16174948497) (lf 16174948497)) (node (lf 1990867) (lf 134151559610394) (lf 1990867) (lf 1990867))) (node (node (lf 14295670937) (lf 7895981161854204739600) (lf 14295670937) (lf 14295670937)) (node (lf 4094074909) (lf 9150485872852442087464) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157562557281550418) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134042) (lf 135256306139252) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 17044242358287) (lf 7600842268271616311320) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630403) (lf 9372026952319524274228) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 1107967981100646412) (lf 8523604059) (lf 8523604059)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 7527109337371195686940) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886822541) (lf 738678858970333196) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1126035156303298574) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204107) (lf 900827137522073616) (lf 17043571204107) (lf 17043571204107)) (node (lf 101717107859607) (lf 7600959365160463040542) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230546) (lf 137449758998554) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664461493) (lf 882796797436133412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044749778950) (lf 6346382606463792283672) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4228341815) (lf 9371729710346070769708) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 747680010642571272) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 1126015368852095058) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627843072142) (lf 7896026202248525037592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7822338331541218279556) (lf 8855419042361449857082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 9224110704167666089996) (lf 14966972575) (lf 14966972575)) (lf 3375385))) (node (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 9150566931048665137180) (lf 3288719401) (lf 3288719401)) (node (lf 14027448463) (lf 725162012908371982) (lf 14027448463) (lf 14027448463)) (node (lf 9298226494919463764140) (lf 1062940781591756822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938927759) (lf 981891933633462330) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639449) (lf 8043744273325080887326) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 17248600230) (lf 16443416773) (lf 16443416773)) (node (lf 1144050661371822294) (lf 9224281854147646013476) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10330573028833030774792) (lf 7822131139562495524888) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 7896107278036934131756) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 9224110701968642834440) (lf 138003676356811) (lf 138003676356811)) (lf 17114816703)) (node (node (lf 99517413531813) (lf 7822347312344609701912) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 8855419052257054507084) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105567) (lf 9224317869750525509644) (lf 2105567) (lf 2105567)) (lf 3522845))) (node (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 11879653521) (lf 6641602572536254922782) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 88520752578582) (lf 5436465169) (lf 5436465169)) (node (lf 7584194609) (lf 9224317875248083648534) (lf 7584194609) (lf 7584194609))) (node (node (lf 44533509398537) (lf 7895909104260166680592) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124059) (lf 7379517376979811090472) (lf 4094124059) (lf 4094124059)) (node (lf 118211661586583) (lf 1126007669787672644) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979451) (lf 129755660992620) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404224882845128286218) (lf 7895963151853741735960) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564857) (lf 7379508373079091216430) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 1108000966181535752) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 2751766537) (lf 6641539521041959993372) (lf 2751766537) (lf 2751766537)) (node (lf 129207314800843) (lf 9372063002007264231514) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990851) (lf 135249459888142) (lf 1990851) (lf 1990851)) (lf 3326251))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 90117) (lf 90117)) (node (lf 97318121824393) (lf 7600770212876601507868) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058123378647646346) (lf 88520216551438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443547845) (lf 1107975677816373262) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 133053390700724) (lf 8043555122140730982430) (lf 133053390700724) (lf 133053390700724)) (node (lf 5436416017) (lf 909815645481811990) (lf 5436416017) (lf 5436416017)) (node (lf 132507057660081) (lf 1126035156840169494) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 79724190736521) (lf 7379409277394614468624) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254873627) (lf 9150404808059149271080) (lf 8254873627) (lf 8254873627)) (node (lf 9076798002144061571270) (lf 129755660951660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140467) (lf 1062960573874798666) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 33537051025421) (lf 6420241640352802766872) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 7896107279136445759534) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 747675612864430092) (lf 16980353243) (lf 16980353243)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 6862972507520915324956) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323595) (lf 909815644542287880) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250187) (lf 1062958373240930318) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 2007221) (lf 7379535385880762466334) (lf 2007221) (lf 2007221)) (node (lf 185823505580115) (lf 111061479538714) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727329169461) (lf 111063962566682) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116560313417880) (lf 7527055287578597376016) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107381) (lf 7896161319033439420456) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 1157562559563251828) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 1126008771648110660) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 9297942723055982067736) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 9372026953419035902006) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 108861046603788) (lf 8523604047) (lf 8523604047)) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488437388) (lf 8855274910680699322396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 108862456823820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 945838390623027222) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43432789811215) (lf 963877532842246168) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577454263) (lf 9298059819944828796958) (lf 16577454263) (lf 16577454263)) (node (lf 14564368595) (lf 909817295487451172) (lf 14564368595) (lf 14564368595)) (node (lf 9150688575524852891828) (lf 1098969579550310436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118209782161559) (lf 7600761203478323494936) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309023) (lf 7600869300864496861228) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 91268592123912) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131196) (lf 1108015264262094922) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270353) (lf 7379535382582227583000) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 9372026955618059157562) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056863) (lf 1062940780920668172) (lf 1056863) (lf 1056863)) (lf 3522841))) (node (node (node (lf 900812294652559497) (lf 3375457) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703085) (lf 6346436652957855711262) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 91270270795790) (lf 122609439694991) (lf 122609439694991)) (node (lf 16174932143) (lf 7748515298953851863062) (lf 16174932143) (lf 16174932143))) (node (node (lf 927837190414786698) (lf 1144052856904466556) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639157) (lf 9298239963929923944478) (lf 12416639157) (lf 12416639157)) (node (lf 12617996333166656897046) (lf 141303083221100) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2039929) (lf 1108019659758534692) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 9297870665461944008728) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 9150503889449974857772) (lf 516153) (lf 516153)) (node (lf 1126021967399051466) (lf 1062940780652232712) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 1056895)) (node (node (lf 1026919682631073957) (lf 9371873814539030609944) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 972891882211819656) (lf 9298276018015710412876) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810593) (lf 675618011176157198) (lf 1810593) (lf 1810593)) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 828759099802173604) (lf 9150296715071022415900) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535388921869) (lf 141303619682337) (lf 44535388921869) (lf 44535388921869)) (node (lf 991345) (lf 945847190743040014) (lf 991345) (lf 991345))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 6862972508620426952734) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 1157559254720086038) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1062939679260966938) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674566190327676371080) (lf 7379454313390888255504) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 9297996775047603634216) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061472918) (lf 1062960573539254346) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067229371) (lf 1062964971921309778) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10478164998020239958042) (lf 7600833261072361553944) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515681) (lf 9372026949020989390894) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 8707502790911056789516) (lf 14832803997) (lf 14832803997)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 8043564128240474112028) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 141303754063880) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 8707809036785230168078) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702859460773) (lf 7896044219945569435678) (lf 134702859460773) (lf 134702859460773)) (node (lf 981902380739748034) (lf 141301337702426) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664576213) (lf 1062964968028782618) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 9371927866530652176424) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 747674513084350472) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 1108000970208067652) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614550798358) (lf 7600869289869380583448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 8043681238323460374586) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 135249325670412) (lf 14967070927) (lf 14967070927)) (lf 3440913))) (node (node (node (lf 79791760605869319544422404) (lf 3293523) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318524477583) (lf 8043681221830785957916) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 1062938032141598732) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127590573) (lf 7748371183765775745046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 878304192522305566) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642742935) (lf 8855355976573503766558) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 1098968479837356068) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538359) (lf 7748515306650433257508) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117659959230615) (lf 6420178589958019465240) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341855) (lf 8855247897879028072492) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 747687707224080392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 9224435001823744327762) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 7600959361861928157208) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 7748515293456293724172) (lf 729169) (lf 729169)) (lf 3293467))) (node (node (node (lf 106507) (lf 3490145) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 6862945487022662680606) (lf 11879702701) (lf 11879702701)) (node (lf 13893165199) (lf 909815644944941070) (lf 13893165199) (lf 13893165199)) (node (lf 17114456239) (lf 1062958373777801238) (lf 17114456239) (lf 17114456239))) (node (node (lf 9346855575561) (lf 8043465042451602014224) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 6641602578033813061672) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 108864805806148) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 945863685028069444) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50029859676187) (lf 6641584554839210524696) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 8855419034664868462636) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 891820487486242824) (lf 6241869909) (lf 6241869909)) (lf 2105599)) (node (node (lf 100617059377319) (lf 9298122867041077215256) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486230763086635018) (lf 9372081009808703979598) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2105553) (lf 1107967981234864142) (lf 2105553) (lf 2105553)) (lf 3326245)))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 1342104577880981514) (lf 6862945485923151052828) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 51132458688525) (lf 1157502079175065608) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121098281) (lf 1125991175838187534) (lf 8121098281) (lf 8121098281))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622757) (lf 9297942726354516951070) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 90170758299674) (lf 14027432081) (lf 14027432081)) (node (lf 2023667) (lf 111061815083034) (lf 2023667) (lf 2023667))) (node (node (lf 12147990681) (lf 7379472327789397770256) (lf 12147990681) (lf 12147990681)) (node (lf 4094124061) (lf 7822320299542938452008) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 1157562556744679498) (lf 5973401673) (lf 5973401673)) (node (lf 140204578791611) (lf 1099008062591500396) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 14832345229) (lf 6862972505321892069400) (lf 14832345229) (lf 14832345229)) (node (lf 2105505) (lf 7822320306140008218676) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 7379517370382741323804) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 1157507577001721868) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441399271468) (lf 9224434964440348983310) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7527046286980775231620) (lf 3473791) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639143) (lf 9297996769550045495326) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 141303619682330) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 135255768793114) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 47832447000599) (lf 9372080975723843518480) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 747675612595994632) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 135253487829066) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999887088878010510) (lf 7527091320773662916632) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125908377247941) (lf 8043708259921224646714) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 7748371178268217606156) (lf 17114587351) (lf 17114587351)) (lf 3211543))) (node (node (node (lf 92919001391241) (lf 3539285) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 135250735890444) (lf 14027448523) (lf 14027448523)) (node (lf 9298240007368016167084) (lf 108862792450070) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87420906365067) (lf 900827139132686376) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655861) (lf 8043708244528061857822) (lf 3825655861) (lf 3825655861)) (node (lf 16443449557) (lf 107763280912452) (lf 16443449557) (lf 16443449557)) (node (lf 140204310421719) (lf 945864784405479460) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573015638421454856) (lf 7379409281792660979736) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17114325179) (lf 7527109346167288709164) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 8707601867903835865096) (lf 138003542139083) (lf 138003542139083)) (lf 1720445434923302974)) (node (node (lf 1315075283132653572) (lf 9371846792941266337816) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119310502125765) (lf 9372026963314640552008) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827037) (lf 8707809035685718540300) (lf 1827037) (lf 1827037)) (lf 3440925))) (node (node (node (lf 5033287691) (lf 3244397) (lf 5033287691) (lf 5033287691)) (node (lf 11879686313) (lf 7895963155152276619294) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 141303754113038) (lf 5436465229) (lf 5436465229)) (node (lf 139654084542638) (lf 1107996569074483222) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 7379508369780556333096) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 1062957275004371012) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153058410180837560) (lf 1126007670123216964) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 32437673615371) (lf 7527028270378879615000) (lf 32437673615371) (lf 32437673615371)) (node (lf 1056817) (lf 9372026947921477763116) (lf 1056817) (lf 1056817)) (node (lf 6241820749) (lf 1107996568134959112) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 12215189671) (lf 9372080980121890029592) (lf 12215189671) (lf 12215189671)) (node (lf 113813212455051) (lf 9298239996915272777818) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990885) (lf 108861180821518) (lf 1990885) (lf 1990885)) (lf 3244331)))) (node (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 6862963500321660567580) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 738678858701897736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1107993270002679822) (lf 16846266603) (lf 16846266603))) (node (node (lf 112710479093899) (lf 3309947) (lf 112710479093899) (lf 112710479093899)) (node (lf 1548469) (lf 6863008537417445982238) (lf 1548469) (lf 1548469)) (node (lf 1728595) (lf 107762944606234) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 16510140442) (lf 2007157) (lf 2007157))) (node (node (lf 14295670941) (lf 8043555114444149587984) (lf 14295670941) (lf 14295670941)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 1157559260491448428) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 1126034058402283636) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 34636696870935) (lf 7822203197156533583896) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663171) (lf 7379535399074901999670) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 9224047653772882788364) (lf 6376087583) (lf 6376087583)) (lf 3326217))) (node (node (node (lf 13745036271623) (lf 3490125) (lf 13745036271623) (lf 13745036271623)) (node (lf 1062952877965025444) (lf 7600896313666168111132) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629901) (lf 1157515273583230988) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 738672804676976662) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25839664226315) (lf 878288798956634136) (lf 25839664226315) (lf 25839664226315)) (node (lf 135802102669479) (lf 7822320294045380313118) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 141304022384666) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664330421) (lf 108862792564772) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238889312262) (lf 6420169582758764707864) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341807) (lf 6715425585324827770924) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278171) (lf 891795198718427144) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527069) (lf 135255769530476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 8043600154838469885976) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 9150566947541339553850) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 882796795825520652) (lf 17114587295) (lf 17114587295)) (lf 3408153))) (node (node (node (lf 756688309946753156) (lf 3359067) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288719377) (lf 9298140883638609985564) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1157507577135939598) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007367613317292) (lf 1098969578610786326) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113810124972175) (lf 927851487487967304) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 8855419026968287068190) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 111061815795786) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822262) (lf 8707809048879858073636) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10268893321) (lf 7895918115857467949080) (lf 10268893321) (lf 10268893321)) (node (lf 12819226783) (lf 8043681230626878980140) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 882796795557085192) (lf 138003407855819) (lf 138003407855819)) (lf 17114783967)) (node (node (lf 99517145063557) (lf 7896134288639582126104) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455598217) (lf 9298140910026889052236) (lf 114912455598217) (lf 114912455598217)) (node (lf 1826977) (lf 1108015260101345292) (lf 1826977) (lf 1826977)) (lf 3359007))) (node (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 6862963501421172195358) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 738678859641421846) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132188794928) (lf 1108015260772433942) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907356971112272592904) (lf 8043483056850111528976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67624059232283) (lf 7600878305864728363048) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164759) (lf 1157562556342026308) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 134153707503732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10404368998033204142090) (lf 8043537104443686584344) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564849) (lf 8043618181331607306286) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 9224317867551502254088) (lf 6241755165) (lf 6241755165)) (lf 3227907)) (node (node (lf 10920724719606218129416) (lf 6715326497336932417564) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410416439435) (lf 9372063014101892137072) (lf 120410416439435) (lf 120410416439435)) (node (lf 133056612303042) (lf 747687707626733582) (lf 133056612303042) (lf 133056612303042)) (lf 3391789))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 90119) (lf 90119)) (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 10805583898) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547813) (lf 882796795959738382) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559941) (lf 3342709) (lf 15944059559941) (lf 15944059559941)) (node (lf 16241836212) (lf 8855211861385427648542) (lf 16241836212) (lf 16241836212)) (node (lf 7583965201) (lf 945844442500841494) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011597390000) (lf 91270471254042) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 97316511015049) (lf 7526983229984559317008) (lf 97316511015049) (lf 97316511015049)) (node (lf 11585104751533025091610) (lf 7379535391378320605224) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8191327264458147414166) (lf 16510402721) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140459) (lf 1098989370893828170) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 51129237069837) (lf 6641602569237720039448) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 8043681231726390607918) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 7231763265011608305676) (lf 14832853149) (lf 14832853149)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 7315234829) (lf 7379481341585722294300) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082829) (lf 1062938031873163272) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1098987170259959822) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 7527109338470707314718) (lf 12416622757) (lf 12416622757)) (node (lf 185823505596499) (lf 141300800765978) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768852) (lf 115462009143322) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 116560313385092) (lf 7379508356586416799760) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685107373) (lf 8043744278822639026216) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 141304023400570) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084845) (lf 1107996572161491012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 34636696838159) (lf 9371729699350954491928) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459208065542299652) (lf 9372062982216054931510) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6375989279) (lf 945832893064888332) (lf 6375989279) (lf 6375989279)) (lf 3244303))) (node (node (node (lf 40133852274697) (lf 3195219) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 909815644810723340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1098960780235325462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863553039) (lf 878288799225069596) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282290327) (lf 7600977379558972555294) (lf 12282290327) (lf 12282290327)) (node (lf 121510330785989) (lf 1157536165915082788) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298262528114529304756) (lf 135251071631396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 8043483061248158040088) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 108860778168328) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 1108019662308671562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 7600896311467144855576) (lf 1319071) (lf 1319071)) (node (lf 113263121064130) (lf 9298276008120105762874) (lf 113263121064130) (lf 113263121064130)) (node (lf 761945) (lf 1098969577939697676) (lf 761945) (lf 761945)) (lf 3195163))) (node (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 3288670225) (lf 6420223629252828135454) (lf 3288670225) (lf 3288670225)) (node (lf 13893197967) (lf 141298385403918) (lf 13893197967) (lf 13893197967)) (node (lf 17114685647) (lf 1107993270539550742) (lf 17114685647) (lf 17114685647))) (node (node (lf 927837191354318991) (lf 5756068777307456864272) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 9372026940224896368670) (lf 12416639145) (lf 12416639145)) (node (lf 1540282755513507862) (lf 141303620092020) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 8121131065) (lf 1126035157779693604) (lf 8121131065) (lf 8121131065))) (node (node (lf 14563877001) (lf 9371657641756916432920) (lf 14563877001) (lf 14563877001)) (node (lf 516145) (lf 9298077842039919706156) (lf 516145) (lf 516145)) (node (lf 1126020867820241098) (lf 1098969577671262216) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1056893)) (node (node (lf 1026915284316102788) (lf 7896161310237346398232) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 972891882211803272) (lf 9372062994310682837068) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1777873) (lf 747680011045224462) (lf 1777873) (lf 1777873)) (lf 3178789)))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 828759099802173576) (lf 9297870667660967264284) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 51132458688581) (lf 141304022384673) (lf 51132458688581) (lf 51132458688581)) (node (lf 925769) (lf 1062940781054885902) (lf 925769) (lf 925769))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387141674337476644) (lf 7379481342685233922078) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027448465) (lf 135250735972374) (lf 14027448465) (lf 14027448465)) (node (lf 2007283) (lf 135250936365082) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252850316) (lf 6420241635954756255760) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 9371783751342576058408) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1157559258209747018) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067163867) (lf 1098993768940339282) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 85837127663781805736280076) (lf 7895981166252251250712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9372080992216517935150) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 1107963583054069772) (lf 16980353229) (lf 16980353229)) (lf 3449251))) (node (node (node (lf 1351813) (lf 3195211) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 6862999529118679597084) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 1125988426656464904) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 1108000966584188942) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443154597) (lf 8043618172535514284062) (lf 16443154597) (lf 16443154597)) (node (lf 1089988771796639938) (lf 129753177489434) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664576181) (lf 1098993765584617498) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 17044108140551) (lf 7600977371862391160848) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058205) (lf 9372026945722454507560) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 891789701160206344) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 9224317900536851087428) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550798350) (lf 7896017195049270280216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125907840344261) (lf 8043699252721969889338) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 747687707492515852) (lf 17114587355) (lf 17114587355)) (lf 3457297))) (node (node (node (lf 92918464454789) (lf 3342675) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702695) (lf 8043699236229295472668) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623630) (lf 1157554856002420748) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 130307497500845) (lf 1107975678353244182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81604190059559036492267526) (lf 900827138461597726) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135801968320663) (lf 9150503881753393463326) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916741) (lf 135250937389092) (lf 14295916741) (lf 14295916741)) (node (lf 140204444672215) (lf 1107993271479074852) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870386419859607) (lf 6641539518842936737816) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325111) (lf 9150395803058917769260) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 891802895299936264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1720445434923532350) (lf 1126035160866701394) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 1351717) (lf 8043681219631762702360) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 9150548940839411433544) (lf 5973286981) (lf 5973286981)) (node (lf 1056857) (lf 1107993269868462092) (lf 1056857) (lf 1056857)) (lf 3326235))) (node (node (node (lf 5033271307) (lf 3514795) (lf 5033271307) (lf 5033271307)) (node (lf 11879702697) (lf 7379454321087469649950) (lf 11879702697) (lf 11879702697)) (node (lf 14966972559) (lf 1157536164438687758) (lf 14966972559) (lf 14966972559)) (node (lf 139654084772046) (lf 1098987170796830742) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 26939175854093) (lf 5829873768000938803216) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 6641611585233067819048) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 909834887673495620) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284664) (lf 1062957275339915332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 32437539397643) (lf 6715371531134182948888) (lf 32437539397643) (lf 32437539397643)) (node (lf 1056829) (lf 9298140892434703007788) (lf 1056829) (lf 1056829)) (node (lf 6241869901) (lf 1107993269600026632) (lf 6241869901) (lf 6241869901)) (lf 2105597)) (node (node (lf 100067236446375) (lf 9371909843336049639448) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486237360156401674) (lf 9372026969911710318676) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1712289) (lf 738668406630465550) (lf 1712289) (lf 1712289)) (lf 3408169)))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 163830319906826) (lf 7379454319987958022172) (lf 163830319906826) (lf 163830319906826)) (node (lf 59928551710733) (lf 725157614459142152) (lf 59928551710733) (lf 59928551710733)) (node (lf 7583899689) (lf 891820487888896014) (lf 7583899689) (lf 7583899689))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 1515701) (lf 6862999530218191224862) (lf 1515701) (lf 1515701)) (node (lf 16174948553) (lf 141298250317850) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 115459861659674) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474329) (lf 7527046280379342618640) (lf 14295474329) (lf 14295474329)) (node (lf 8389107771) (lf 7896107275837910876200) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 141303754670162) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 135255769268332) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14832607389) (lf 7379481339386699038744) (lf 14832607389) (lf 14832607389)) (node (lf 9445588753034933305504) (lf 7896107282434980642868) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 747680010911006732) (lf 6376087639) (lf 6376087639)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 8043600157037493141532) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 88520081489932) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 1108019658282139662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980976582788) (lf 3506559) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639127) (lf 9371783745845017919518) (lf 12416639127) (lf 12416639127)) (node (lf 64327135158341) (lf 16510099482) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 135256305729562) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447049751) (lf 5829873772398985314328) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 8855220876281263800364) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 7748272096877392019464) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 1062964974068793426) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 999903581619609750) (lf 7600878297068635340824) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111747289221) (lf 8043735281518988918842) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 8707601870102859120652) (lf 14967038111) (lf 14967038111)) (lf 3227927))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745419407) (lf 8043744272225569259548) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 1125988426924900364) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855504637150434525356) (lf 909818394260881430) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96216999387275) (lf 878300894926897196) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655833) (lf 9298086841542593069086) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 13288915105) (lf 14832804037) (lf 14832804037)) (node (lf 135805995245751) (lf 135253219115044) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028833030774806) (lf 7526983234382605828120) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292335) (lf 8043618180232095678508) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 9002749773083725561864) (lf 122610245066955) (lf 122610245066955)) (lf 17114816759)) (node (node (lf 1315079681179164676) (lf 7600977376260437671960) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 110514274869385) (lf 9372081006510169096264) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 9002956940865608237068) (lf 1827033) (lf 1827033)) (lf 3473693))) (node (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 8043537107742221467678) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 1125988427059118094) (lf 5436465225) (lf 5436465225)) (node (lf 139653681889454) (lf 8707809041183276679190) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 26939175837705) (lf 7379400270195359711248) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622809) (lf 7600869298665473605672) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 1157559257807093828) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 111063963320394) (lf 2056315) (lf 2056315))) (node (node (lf 50029859659787) (lf 7600815246673852039192) (lf 50029859659787) (lf 50029859659787)) (node (lf 96718788214909369626001440) (lf 9298276000423524368428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 8707809033486695284744) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 12215238823) (lf 6198817663272125448220) (lf 12215238823) (lf 12215238823)) (node (lf 129207314784459) (lf 9372026973210245202010) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876163) (lf 945833992576516110) (lf 1876163) (lf 1876163)) (lf 3260715)))) (node (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 3288702989) (lf 7527046286976412385308) (lf 3288702989) (lf 3288702989)) (node (lf 100344827939109294114947084) (lf 91270270746632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 9224254820455253835790) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3342715) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443220149) (lf 7379517371482252951582) (lf 16443220149) (lf 16443220149)) (node (lf 50033618231379) (lf 141300398063642) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 137450094542874) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295670917) (lf 8855211853688846254096) (lf 14295670917) (lf 14295670917)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 141303754883180) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034554964132026) (lf 137455463612538) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915351) (lf 7895990173451506008088) (lf 52228882915351) (lf 52228882915351)) (node (lf 1728707) (lf 8043618185729653817398) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 738667307118837772) (lf 6376054863) (lf 6376054863)) (lf 3178765))) (node (node (node (lf 13745036271621) (lf 3539277) (lf 13745036271621) (lf 13745036271621)) (node (lf 1062946280693858444) (lf 7822257242551085383708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 91270270779404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 91269531648022) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17043571204103) (lf 878294296514854936) (lf 17043571204103) (lf 17043571204103)) (node (lf 135802102669463) (lf 7896107270340352737310) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262711230532) (lf 91270472278052) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9298276040563618513108) (lf 909818395200405540) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256777044239291965446) (lf 6862891440528599253016) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341791) (lf 6862999537914772619308) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 7748308125674411048968) (lf 67626206978075) (lf 67626206978075)) (node (lf 139104664527037) (lf 135256306401396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270367) (lf 9150404799263056248856) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 9298140900131284402234) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778333) (lf 108862792368140) (lf 778333) (lf 778333)) (lf 3424537))) (node (node (node (lf 900803498022609028) (lf 3391835) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703087) (lf 9371927859933582409756) (lf 7583703087) (lf 7583703087)) (node (lf 13893198023) (lf 88520215707662) (lf 13893198023) (lf 13893198023)) (node (lf 17114734827) (lf 135251071516694) (lf 17114734827) (lf 17114734827))) (node (node (lf 113811198828687) (lf 1080973874818842696) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 141300801519690) (lf 1761367) (lf 1761367)) (node (lf 1117028513516011702) (lf 1108000968060583972) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12416393367) (lf 8043492068447412797464) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 8855337969871575646252) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 108862792335368) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17114783935)) (node (node (lf 125906229469349) (lf 8043708241229526974488) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502109321) (lf 9371927886321861476428) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810649) (lf 1108019658147921932) (lf 1810649) (lf 1810649)) (lf 3408159))) (node (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 12550856885) (lf 7379472335485979164702) (lf 12550856885) (lf 12550856885)) (node (lf 7583965261) (lf 91270270861334) (lf 7583965261) (lf 7583965261)) (node (lf 16175177937) (lf 9224434968838395494422) (lf 16175177937) (lf 16175177937))) (node (node (lf 82209907429036952849072140) (lf 9150287701274697891856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341787) (lf 7822239234749645635624) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068487) (lf 111063962566689) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 16510402726) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10404369013426366930954) (lf 9150341748868272947224) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564833) (lf 7527172397661583638574) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 1126035155900645384) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 97318121824421) (lf 6862900449926877265948) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478226456770) (lf 9372081028500401651824) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443613413) (lf 891802895702589454) (lf 16443613413) (lf 16443613413)) (lf 3440941))))) (node (node (node (node (node (lf 141837671120900) (lf 3391797) (lf 141837671120900) (lf 141837671120900)) (node (lf 97318121808009) (lf 8043492070646436053020) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 107762945105988) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 108862792384526) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 16241868980) (lf 9150359766565317345310) (lf 16241868980) (lf 16241868980)) (node (lf 14027448525) (lf 1062938032812687382) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 882795691481792538) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316510998665) (lf 8043492064049366286352) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845873339) (lf 7600896320263237877800) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571222) (lf 17248993478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140443) (lf 135253487566922) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10478020867438799962124) (lf 7379472332187444281368) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105533) (lf 9150485876150976970798) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 7453124193896525578252) (lf 14832804045) (lf 14832804045)) (lf 3326211))) (node (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 1157559253780561928) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 135253218934798) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 7600896314765679738910) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 115459526115354) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 16510402586) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 116560313417860) (lf 7379517363785671557136) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685107357) (lf 9150548923247225389096) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 630578716367486984) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 8707809066472044118084) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52228882882575) (lf 6715425574329711493144) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463588810756) (lf 9372080996614564446262) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523603999) (lf 1062926485121351692) (lf 8523603999) (lf 8523603999)) (lf 3375377))) (node (node (node (lf 40134926016521) (lf 3227987) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243471) (lf 9297996768450533867548) (lf 4228243471) (lf 4228243471)) (node (lf 8707854109071898083468) (lf 945844441829752844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 135249996759062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750407) (lf 878304192388087836) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577388711) (lf 7822338308443889827870) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 945846092506480676) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040562678857908) (lf 1125991177314582564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100066162573463) (lf 6198817661073102192664) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 945830694041632776) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513899808129212) (lf 1126035160329830474) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 7896044216647034552344) (lf 1319069) (lf 1319069)) (node (lf 117661167575234) (lf 9372062984415078187066) (lf 117661167575234) (lf 117661167575234)) (node (lf 761937) (lf 135251071434764) (lf 761937) (lf 761937)) (lf 3244315))) (node (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 6641584558137745408030) (lf 7583703081) (lf 7583703081)) (node (lf 14966972615) (lf 882794047180668942) (lf 14966972615) (lf 14966972615)) (node (lf 17114685615) (lf 9224254824853300346902) (lf 17114685615) (lf 17114685615))) (node (node (lf 927837191354310794) (lf 6346364587667236257808) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639129) (lf 9298275992726942973982) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 137450094862458) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 108864805847108) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7969822190145161576584) (lf 6346436649659320827928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056831) (lf 9371864818334892130348) (lf 1056831) (lf 1056831)) (node (lf 1126021967331868874) (lf 135251071401992) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1056889)) (node (node (lf 1026919682362613892) (lf 8043744270026546003992) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663051) (lf 9372081008709192351820) (lf 1663051) (lf 1663051)) (node (lf 2105561) (lf 7453160223793056235534) (lf 2105561) (lf 2105561)) (lf 3227941)))) (node (node (node (node (lf 13020250244) (lf 3522875) (lf 13020250244) (lf 13020250244)) (node (lf 828759099802157192) (lf 9371657643955939688476) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59928551710789) (lf 137449759055994) (lf 59928551710789) (lf 59928551710789)) (node (lf 598057) (lf 1098969578073915406) (lf 598057) (lf 598057))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460931514421) (lf 8043564129339985739806) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432137) (lf 1125988427595989014) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 107763280150554) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850312) (lf 6641602564839673528336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 7527172394363048755240) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 141303754604618) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 135254024437842) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164998020239958028) (lf 6641611576436974796824) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 7379517383576880857140) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 9224011624975863758860) (lf 14832738461) (lf 14832738461)) (lf 3482023))) (node (node (node (lf 1613957) (lf 3244363) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 8043591149838238384156) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 725157614727577612) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868396) (lf 9224317870850037137422) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 8855274911780210950174) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895490) (lf 141303082745882) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104933028053) (lf 135254023749658) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30238650343447) (lf 9371864802941729341456) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 9372080988917983051816) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 7748263089678137262088) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 1108015263859441732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550765582) (lf 6863008534118911098904) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377215173) (lf 9298077849736501100602) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 7231862344203410636812) (lf 14967070879) (lf 14967070879)) (lf 3490065))) (node (node (node (lf 110511187370117) (lf 3391829) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702671) (lf 9371864809538799108124) (lf 11879702671) (lf 11879702671)) (node (lf 1504253957957607438) (lf 1098966829160628236) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139104127393965) (lf 9224110709665224228886) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370651179753903570950) (lf 981891931754414110) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9076653869361651826838) (lf 9298077834343338311710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443416787) (lf 1125990077601628196) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 9224254832549881741348) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959279767) (lf 6715326495137909162008) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325103) (lf 9371756731943835041836) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 7453223270889304653832) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577273406) (lf 1126035162611531884) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 29140078370853) (lf 9150485864056349065240) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899512329) (lf 9298140907827865796680) (lf 4899512329) (lf 4899512329)) (node (lf 1056849) (lf 9224254819355742208012) (lf 1056849) (lf 1056849)) (lf 3375389))) (node (node (node (lf 1812062219) (lf 3539297) (lf 1812062219) (lf 1812062219)) (node (lf 11879702673) (lf 7527028273677414498334) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 1157559254183215118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654084772014) (lf 135253219000342) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 44531361898509) (lf 6346382602065745772560) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 9150368779262130241576) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 1157536168062566468) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 1098986072358944836) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029725442059) (lf 6862945483724127797272) (lf 50029725442059) (lf 50029725442059)) (node (lf 466993) (lf 9150666019036560490540) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 135253218885640) (lf 8389369947) (lf 8389369947)) (lf 2105593)) (node (node (lf 100067236446375) (lf 9372026936926361485336) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486237360290619402) (lf 9372026971011221946454) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9445732885817342951584) (lf 91268994777102) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162411)))) (node (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 163831125213194) (lf 8043537106642709839900) (lf 163831125213194) (lf 163831125213194)) (node (lf 44535388872717) (lf 725162012505718792) (lf 44535388872717) (lf 44535388872717)) (node (lf 8120770601) (lf 7453367389375915655182) (lf 8120770601) (lf 8120770601))) (node (node (lf 112709673787531) (lf 3244411) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443187381) (lf 7379508364282998194206) (lf 16443187381) (lf 16443187381)) (node (lf 14027399313) (lf 11141390362) (lf 14027399313) (lf 14027399313)) (node (lf 2056435) (lf 129753513033754) (lf 2056435) (lf 2056435))) (node (node (lf 14295441541) (lf 7600833256674315042832) (lf 14295441541) (lf 14295441541)) (node (lf 4094074925) (lf 8043681228427855724584) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 1126015366369067090) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 1126029660355772524) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 990895282853224588) (lf 7527055291976643887128) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1614019) (lf 9371864822732938641460) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 7748308127873434304524) (lf 6376087631) (lf 6376087631)) (lf 3178761))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 7379535384781250838556) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 141296639623180) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 9224470993237368012814) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 16577405111) (lf 7527172388865490616350) (lf 16577405111) (lf 16577405111)) (node (lf 12544200349672429731908) (lf 17248993306) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664461525) (lf 137455463251994) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632915856673923078) (lf 6198808653873847435288) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 9297942734051098345516) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1107963582785634312) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180253) (lf 135254024699986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581619609742) (lf 7822239225953552613400) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670172896167502018) (lf 8043744288718243676218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587343) (lf 1107975677682155532) (lf 17114587343) (lf 17114587343)) (lf 3277079))) (node (node (node (lf 110512261177481) (lf 3424599) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780697969049742) (lf 8855419025868775440412) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 1157562552583929868) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368015970476) (lf 945847191279910934) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113809185431691) (lf 900827139535339566) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639543) (lf 8043735266125826129950) (lf 8120639543) (lf 8120639543)) (node (lf 16443482325) (lf 13288915073) (lf 16443482325) (lf 16443482325)) (node (lf 140204310192311) (lf 1107996570014007332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210760) (lf 7600770210677578252312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 8855274919476792344620) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 1107975677413720072) (lf 138003676356819) (lf 138003676356819)) (lf 17114816735)) (node (node (lf 1315079681447600132) (lf 9371864807339775852568) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 114912455614601) (lf 9371900864724097204300) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827025) (lf 1108000966449971212) (lf 1827025) (lf 1827025)) (lf 3490077))) (node (node (node (lf 5033385995) (lf 3342701) (lf 5033385995) (lf 5033385995)) (node (lf 16174686381) (lf 9150341752166807830558) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 1157562552718147598) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 1108000967121059862) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 7600761199080276983824) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 7896017203845363302440) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 135253084872772) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 115462009831506) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738740763) (lf 7822176175558769311768) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 9372080991117006307372) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9002956938666584981512) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 1384489) (lf 6346391615862070296604) (lf 1384489) (lf 1384489)) (node (lf 120410282221707) (lf 9298276025712291807322) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990891) (lf 1098956382188814350) (lf 1990891) (lf 1990891)) (lf 3309867)))) (node (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 7315267629) (lf 8043555121041219354652) (lf 7315267629) (lf 7315267629)) (node (lf 100344827939109294114897932) (lf 882794046778015752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056427) (lf 909835985910054926) (lf 2056427) (lf 2056427))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482917) (lf 8043600158137004769310) (lf 1482917) (lf 1482917)) (node (lf 1522266157846528083) (lf 13288874010) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867061) (lf 945863679390810138) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 98966516727940) (lf 9150359758868735950864) (lf 98966516727940) (lf 98966516727940)) (node (lf 8389107757) (lf 9371864816135868874792) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 1126029660020228204) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 945864786552963140) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 34636696870927) (lf 8043564126041450856472) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 7822320307239519846454) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 91268860559372) (lf 8523604055) (lf 8523604055)) (lf 3244301))) (node (node (node (lf 22541129293829) (lf 3359055) (lf 22541129293829) (lf 22541129293829)) (node (lf 1062952877965025420) (lf 7896044218846057807900) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8117504253868195217548) (lf 882794047046451212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 882787994900316182) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 25839664226311) (lf 878297595049787416) (lf 25839664226311) (lf 25839664226311)) (node (lf 12819292327) (lf 8043681222930297585694) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530437) (lf 882795697723179044) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618513076) (lf 945847192219435044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100615985504407) (lf 7379400274593406222360) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341883) (lf 7379508371979579588652) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 1107967980832210952) (lf 52232909840411) (lf 52232909840411)) (node (lf 139104664395965) (lf 137455463874682) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270365) (lf 9297978751853001097240) (lf 270365) (lf 270365)) (node (lf 8412670172895966150788) (lf 9371927876426256826426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778329) (lf 909818393589792780) (lf 778329) (lf 778329)) (lf 3473689))) (node (node (node (lf 900812294115631236) (lf 3539291) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3288703017) (lf 9372026939125384740892) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 141296773840910) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734799) (lf 1125991176375058454) (lf 17114734799) (lf 17114734799))) (node (node (lf 783713206245908618) (lf 1144026468625399884) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587159) (lf 115459862306898) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371592886) (lf 9224317882944665042980) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14563877015) (lf 8855148807692109463576) (lf 14563877015) (lf 14563877015)) (node (lf 17114325151) (lf 9150485875051465343020) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867210) (lf 909818393321357320) (lf 999920078253867210) (lf 999920078253867210)) (lf 9445881521099733975230)) (node (node (lf 125906229502117) (lf 9150512885654113337368) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882211819716) (lf 9150666036628746534988) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1810641) (lf 9224470992137856385036) (lf 1810641) (lf 1810641)) (lf 3440927))) (node (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 16308953269) (lf 7527046288075924013086) (lf 16308953269) (lf 16308953269)) (node (lf 5436448785) (lf 882794047717539862) (lf 5436448785) (lf 5436448785)) (node (lf 16175177905) (lf 1108019658819010582) (lf 16175177905) (lf 16175177905))) (node (node (lf 82209907429036952849072136) (lf 6346391609265000529936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254906427) (lf 7896026211044618059816) (lf 8254906427) (lf 8254906427)) (node (lf 122609976533143) (lf 111063963279434) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702428837122097210) (lf 137452242387066) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10404369013426501148682) (lf 9297915701458217795608) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105535) (lf 7600959373956556062766) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 639588114645499916) (lf 14832853205) (lf 14832853205)) (lf 3260675)) (node (node (lf 101716168335525) (lf 7379409283991684235292) (lf 101716168335525) (lf 101716168335525)) (node (lf 8043708269824413548682) (lf 9372081032898448162936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676933) (lf 7748371179367729233934) (lf 15906676933) (lf 15906676933)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p34856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33441ca4ff383923f742f383949fe307641074fef831e0a443e9888d10113f8605b81c503623f540b88fe09fdb0c4c16882ed05e20b9c5338a690b930ce42e4828c9fd707247ee85e70a6214d40938a6d1fd30cac13983949fcf18040f44fe583ea08327f1c6010c0e10f27f0c37d016e06cc1ad85d50b5e16e47ee899f018a27727edc1c503613f66296848f1faf0eac1f24fd586fa02dc0d9835106b617542dc8fdd138a03144c94fd394d60bc44a84fcb8fae0dd43c8881a9f9316343a44b1b92fe3f7c58d4fbf838a07244a34fbb8eb219ba7dcc17f0f02085a7d5c399001d3e8e15281ff03cd3e4608f8ecb1ef13b7e5468fdf12953b4e1cb8fa29d9309140fa41ed830204ac00a8039002207b42f986930d2e3b9414f811f1ef2079c1788eca8f031f2443c87f483db3b240f68181033200f400180010f02031476982af026e1ecc3bc882d07dd3b4e14482f71f411e0601e80e90022000c0008781055e04dc3d987790fe220b476f8003043608523c0c0e90022000c14482f702fe1f243c087f510623b4c76fcfab01693b4e17b8fd89d9300547698ec900fa3af476f82451fad3b7e00a8ed31d9201f475e81ed03323f54001828905ee05fc3e487810fea0862764ced3002e00540088fc91f723b22769c1ed033200f400180011fa60abc09b87b30ef21f140bf82f70f470a7c14341ed830204ac00a8039002207b42a28ed30f453b2e2988fdc8f4707b42a287a3018a09140b8853903020664095803d016e005c00a803900223b7c0068fbb1f2232fc75c8ecb095e130c0fa82b3057e3f740d8811f04fa25427c8c0c5048a00f407480150022000c0008f911f4607d475f4fbb833206040b887a3018a07b401e80e90022000c0008fd31f230abc09b87b30ef21fc44168fbf016a101c1f54f6d853e047a76fc0e9002202ac056821b080e000c76cc3eb1a233db410b41ed8f4609140c0812b002a00e400881ed0d2e3e4403e8f091a223b647e58ede9f2317e40074edf9e1234440f7829f03fe3eea0f6c7a3048a05c40c081990256005c00a8039002207b403e8edf1f223af47ebc1f51fab0b1c76b4f919fa63e443038ced1dd23f2e14f8fca9f77047c7dd8f789dbf00f400a80030002086c76f8fd69f9b17fc2fd4fbf84363f320f6c7a302e206040cc803d01d2005c00a80110006000405580ad04363efc76f81ec9f9b000c10b41ed848a0a241928fcd1d923ae421881ec9f9b091421584391d7a07b60f6823a9f7f060407480110156086c0b88199007a000c0008fd31dbf0abc09b87b30ef21fc410b4ed18d2e17ea3d1c1810256005401c80111da215143d18ed38be61a5c34c8d171f7e3b7a3d1c171033200f400180011fb63b442a28fd5001a05c429c8181033204ac01e80e9016e00540088289050a3f3c3d180b5080e3f4c001800104323f343f884490ef21ecc09c84dd09623b4a3d1c041007a00fc01c80030002086c04e8fe107d203443d187790fe2084a7f0ca6f12aa2adc1758fdf839214d40b34fdd8392059a768cfd500fa05c40cc801500223f7476885f30d2e3c2476c81f5053e07a41408231069e0c2a7eec03d000600047edc2af026e1ecc3bc87f104313f66001821b04253b467ea807d001a05c40cc803d002a000c0008285053e08643f887790f461ecc0688139089213741e48ed09faf0a2414283231fa63af476c8cc519860c2414a839504d607b613981ec9fab05c40c08199007a03a400b80150022000c00080ab0436084c3f887790f6604dc157800f072e0e641cd839d0bf23f542a28f1e9fab3b247e9c29f05093f461cb800e9f9f07141a881b09f9b000c00080d107d61e8c44a882c9f973de408f82b31f753f261cb8011001d3f1e2518fc587da3f0e41788469f83000c0bf86ff0f96218444d4fbf853e3de408f81e70a620bc40b34fbd86423e9a7ddc53102cd3ee61cd800e9f6f221c3d24fb589c2137c2e84fb38d2e3ec630f85fa9f5f1d543704ed387923b4a1e1c39907853eb63aa861f0cd93eae20383ec8ea71d8c2d187529f531d8c3a94fa78eca15f41ba818f102a3e9645187d09f4713342574fa1800605fc3e4878110620fba7cfc847112f221c44b4f9d8c321a347cdc6050bf53e6634985fa9f2f00341e44f95915e215241fc8af107d3e4e1cc83c88c5f18bc3f78871912621c23bac2150fde1dd443886329f230a7c0f44f8f855a07a22e4c80710121e2c3c688150fa60dd42e4818e8f6f21e43db4f739ee60fba3bdc77b000d3e3603c8f8b87de3db410c4f7b80f63dea3c4c7890ff11e163fb8783800e1e143c14f8987de3db47ad4f87912a1e8a7c2c02d001d20be443882e9f0700740eb47f38fe6074c3be87e68fd71e243f54f818fca1fba7bfc82110853d7e0038f5f03ad212e430884a9efb21e44244f7b8056003a7bcc02d024d1f9644987e48f3b224c3ce4f778ede1db426786bc9eeb0fb47b9c007105e221c3bd4f7180f20fb27b7c01d03a52e263b7876d05421afa59ac7710eda2e2459a4f699ed20e927b6c7f7106721844194f6b881e0fb27b4c82b1043224c4104f678ede1dac27b86d89ecb01ec08180e297131dc43b6862b0c5a2e2259acb370c4e2cd27b1c1d51ec3001c7afc7e511261dca7aec07b001d3d6e03a82189eb3221c3f94f578c5618b45f94f5583d6082a7a9c3c107bd) (ReplayFast.packedGroup 6 0x70c07980f1007e00f4020819903da091c0d8895302561c244a6901b1dbe03144ab848906fe0dec1bb8935038e251c008836112920c5c20d895f201e36bc0cb858b0b1e256480c89548837083c7f3868486c31c241bb8199007a00e400a8013002e070c07980f1007e01040f68247036224d40e3901d12b20d840cb85690b0a163c2c8895d12aa258c81087650d46408c37d872f114a229c3c6878f10a220e425d854508350d860cc803d036200e400a8017038603cc078803f008207b4123901d12b2254c095870920363b7c062895709120dfc49a81c7000600040c980a912aa15cc810902305ee40944b283610ec60abc09b87b30ef21f140bd85992052256c29385b10bdd40a6288849d0ba212dc813c865109f228c427502589120dfc19b83590b6e253c2f7828d0a661d9c4b05023866e000c000895102f20d341a987c5129e25943bc82d30ec61ecc1ba8139103614442cf886b8f2221ac2e8501b869e406c4a850218ae61c2419b81b1007200540098017038603cc078803f007a01040cc81ed048e04ac001800106da0c3c4a8817906a60d3c3e289651dbe1de406287b3027214442cf85d110c621943ca878b115a20dc3a7841b203f15247d0501d8e120ddc0cc803d0072005400b81c301e200fc02081ed048e06c449a81c7117600442c581970132003a80dc33706aa0d744a7896515871d8c1464709833200f401c80150026005c0e180f301e200fc02081ed048e06c449a8ac3065a071c4a388bb0022046c4ac901312921ff41ca827b12be1c2480c8955202f163c80b8196a03315cc3158800a02f026c00750158baa11ba384c039007a00fc4a38935065a071c1ca826d04f6404c4a48311063e25444b1859105461d243a2861b0e1219ba3fec76d0ede1dc44b1896112be15d418f869d0a3618a425e822910a222343fe501384e63fc2561c199007a00e400a8013002e070c07980f1007e01040f68247036225344a98947126a0044561830d07060cc419a894912c620ec4aa848f20220f941d681e9041d404628785330a5a25844ac82db0d4215d4535483b8af218b4400c229083e2004436883a9587070c078803d033207b401c80150026005c01f8041048e06c44a68ac3126a071c4a98947025600441ca827304f609b44a4895f1dbe0c5c3b480c512ae403c6d781970ad2162c2c7859112b225544b186a30c5a08a439987ff10fa229a6d7c1c7032636ba807c769062e000c00085930b6e25941a4900f026e1ecc3bc87c5042205e2807c2d3201b0dd47d4900390263f5645788ac9b5f12242f7852d02492b0e00a800300021d843b5876d0ede25944b1896106361a7c16d8291100e1e2c40a8375067e0d140bc813715831f1454bc8950f6529f63b0876b0eda1dbc4b2896312c20d244a1c31b05b60d7e34f8fec836300e400a8017038603c401f803d008206640f68247025602dc0e281b103660d5c1ad835f1faa0cdc1bb85d30baa175c2da85b91276065c53e8a970ec60a344a18ac3158225a406289749587265406289ca95830dec01c8ac103ea0822560c11b007200440ee8abb1f260f8255dc3971fa2026c1df428d861e0b4c1ba8daf05192ade4518806952f269406289e294fb264406289b49287263c06289aa927724ec0628942848f04ac05b81c91fba143c2ea85dd0bce14c429a8537036629b455d8ac113fe1d9c0898a970d420b6c1238a6b0ae615d455b8ac3066a0e540cb8337015229f418b8fed85220dd46d7c80711462052535c767097a213c2e4c78b11121ba2123c27304da29f476f83170522201c3c58815048e0dd20f6c199025600f401f80f1038602dc009801503da1bd46d782d106f20e047ed8a6b128e0bac172894d129e17241858fd294d70e041bc82f11fda0c2c5354feb8a661bc27f0c4a302fe211c3e3c8870f8d36be01c803d02563f840cc80410022004c00b81c301e600fc0f68daf1fd6070c0cc812b1fc236bc4a3837b157a3ff27f5c039007a3f840c0900b20060c8c7f5500b8022047a801c6f506163fae18189509b5f06040958fdd0a6214d47f5812714da0dec55ec29f041d07b60c081990256010401e803f01e6070c05b80170026005400881ed157a0de41c08389071a3f6c805894712a60bac4a68319201a07fc8018daea01b253418c81811b76400e8018128a0170e241c082ed05e20b9c80581e103e636b2805c23903ce4026300823ea00713541d584d912aa15ec0c787d50f1e20e420f86250e92258c313895f187712543424abd802200e400a8013002e070c079803f007a01040f6812b1fc230ec0c08199157a400c08f50078c361962802c31d09aa0eac4aa857b031e1f543c787ff04521894316874912c5400e14f8db91fee36b27fec181023d3fde18482bf1b6b1a5c1444abd830204ac7ee850f0a6214d429b852b024e23345368abd15762b042bb87671b6a29f418e8ff69b6b0dec1bb81d91b5e090c1de864d077130ee0cc81811fd6251c4a98ffd023e2524090829f053630ec61c8daf1b720e541d583af04f625544af862b1b6a400630d86549fff30ec61c83949ffb047c7fdc2730656076411c4ff9864a0a1a7f5c18102563f747f5850f0a6214d429b852b14fa2af455d8ac1063a15dc3b38ff7831e1f443e9878b0f1a21944288fb5096d172618c85c89feb0eac26d4cd1999e)) (q (ReplayFast.packedGroup 6 0xd3c7f9428d851a1c241878ba10d423fb249bcb9b026a2ea246bcb8f026a2e523e2c1c315722e045c188d716f22e1c35082db0ece29ac0f68573170a2df41a0c3f1048f29c42af41dd8302091a0c4c18907120de416881b3036200f401f80f1038602dc00981dd0682251c49b80c1034a030c4b4897514ca172418c896b05c61f12532c7630cd626021a0c2d1016e0bb417382f506820e241bc87c494230e041bc830b12971a5c142434183860d0406081a515da28444a58aee868327d45338a7714d2299418c8767068217224a5c3190ece1722373c0c50186252a0eec18905e20bac8054189836606c40958041007a00fc07981c3002600e40ee86e712e229b450a8fdd034e143c298853716262c642bb876703111b9e0ee81b3036204ac01e803f01e203cc0e180e9016e005c0098015007200447ef8947018206940d380c312d21b9c4ba4ca7869e0e52406c6890bf51b9e0958fdf128e1b9c406496f84d608fa406cd9d1b42181c14f81e68dcf04ac7ef86e709120d544b6813512f2149c3ffc3c107c51b9e0958fdf126e047c810896f0626061c3e887d50f161e3c40a88650ffe04ac7ef8937023e40844b783130912048480e807d1f6a09ac406809d194e13644b987610ede32cc2bd837512fa1b9c2e84fb592ce02d411483ab0b0e189421e4ca780fa1224135880d065602747ec8395099a25cc2378ca7180a15ec1e08fb512f140861918121053e324c64a8e87072a0eac13580b4a03b14b42448fab015a40661d583e0a02f16ac2f74b7f96fe261a802c397091216ac55d8fe70bde0fc429683be9fcb16a42f74c3b8ee230ea7ecc5d90bb60e525e5c3ab0b0e10fa342c7710d092dfe06280c31dbd2aee2bf8581077d29be3478fb093331dbc29986f292bf0d741a7835512bd261e4ab80c1133124ee40a8374901b32747438da119362aea0eec1dd036606c4020803d01e2070c0098015130e0cdc1bb837f1276254c060899506ba0d3c1aa880d12bd24ee5bf898703ba06c407480170026005401c801112762f2c24481210a5a0dfc1be8fd91d0e0f840ec80b50b0e119c2f7493b83ba00440908b7f130e0dec0d981b1007a03c400b8013002a00e480b8d9d1b42076415689d306fe0ddc0e1893b14de40140608fe4a02f0484296837f06fa03a47ec8e8703b20ab405580b5001a123c2c385ef07c2136c27883c89fb30dec1d58ff101692dfe0ee900a93a7094c10649cb826a26d24c3c1dd036606c4020803d0386004c00a80111fb2254c49f80c1034a069c06189951396047c4e9898703b232545bf49d3863a061c3e78795115a19ac7d489d2a00708c40f44fd983ba06c400b8013002a00e40088fd9023d3f9e2448fe70bdd26464a780c113213f9606189989fb303a40908fd9192a30dc64e81d9075602d27ecc0e916fe3f6405a8bcb853e36725bfc1d919263fa255dc23107290776095803900223f7429881dd06f6083c14f812694e312ac25686950ac5077601c812b036606c40208017002600540088fdd0a6a14c407480b703ba049c5388ab883bb3f7429585350a62179c2f285d50392049c7f481dd0156003403e83c708dd2ae655c80c501862a3255ccab901822dfa538c26d14e23fca0eecd9d1b420774400c397077906ce09580b7100206ca4e1c74f0e17400c1ba41b38e160714095803d007e02dc5e5835b138625a406281b312e927367508e8d03ba2aea4e1cbcb06b60d5c01c837b1fc906ce2dc81b2901b24fc4e989c313621d8c18981870f9e1f443ca878b101a20541ba82d7139e0c1437a86fd0df227344e886b10b061d124afc95f13a5403e0e281b29fcf0f4c2374fcb88de18843374bcb825602dc7ed4b9f859e2e4e349828694e30aa410746a98de61bc435486e094df260c062898a93e31d8c3b389f094c71e4c437495f8ec6222e4d889a90d46270a385c12b016e00e4385880186f23f6a3e2c1f304ad1ece3c6888a831306243bcc5d10fa2228c432470b838a04ac7ee85d503651c265e58b93173e1d9c14641ed8ad607b22e4cfcb030d0db62b485850b1625744ac81ed8b2a40a20d8c1c301e200fc01e819903da06c405b812b06f23f6c1b6894705e625840008003002a0bac4a682e5129e1d9c35181790f8a1de43d981390a2a3f4c49a838d07020b442e483610d361a8434f895912c6162c3a2870b05091a8e19c828c8b9300fc01e819903da06c405b812b06f23f6c1b6894705d6253449a838b0702004418b831b1292258c2c881970977026445d800e86db0e041688017002a0bb417882f513ea299c53b811514e21a8428d8361062e298c20d8a6f0ae629aa1b0c7670522172440341b186c21c241bf837b06ee066401e8039002a004c00b81c301e603c401f804103da091c0d88935038e254c4a3811b12b23fc44a484bb12aa1a8c18f836d12c616440cb46a38ae640644af84950d0a1894400436d81d212ec0088039002a005c01e8041038603cc078803f033207b412381b1126a251c384837b06c23fc4057807d0326046c4ac89550ae62524095800300020db4188831f12a205e44b18353069e1f144b28edf0ef203143d989570272167c814895d0b561c3c2b144bb833200f401c8015002e070c078803f008207b412381b1002224d43848377038e22ec80b441b838e163c054819686c300e400a8013002e) (ReplayFast.packedGroup 6 0x162c2f785b70b6226044bc8763026a25b41aa8337072a09ac0f08967062e0d044be82db20190d0674384d90de50cde4b8830d06620cd40f08967163620ec4b983ab1d0d0a3609581c31fba3f7c08981150a1e17542ee85370a5629b44698af316262c6458a80c30d421d9c16d81ed162229ac58b857306822c3a0eec1890366010401e803f01e203cc0e180b7002e005401c81dd051a254c06081a5132a0cdc1368abc866f09b40e389a912be0cdc1ca87610eda1dbc4e88943139d0cde4af826d064e0cd44e8876511160b4e0f58256851b004401c80150026005c07980f1007e00f402081b3031207740e381b102560a3419682d3066e17542ee85e70a4e14cc29686a904da260a354c0c10256070c5bf88bf133a26844cd876703da1ff44cf43378186069c0d281c3066e1aa43b0876d0ede046c45d87c513be27844ec88ad8a3622b245dcab90ede26923ffc9b7026a2792354c26d065a071c1ca835d069e0d5435489f10ffe1f144f189c513be046c4ec851b11ae27742c285a90bde123c4c989d48fff0cb40e3826d072a0d741a783550d5227c43ff848906be046c38489e913da271c4f289e70a36235a384c135136e07b44dd46a98de61ad4354869b0d621f144f089e3138a27643b28708866f069c060812b03862dfc3e2899d0236266c28883370ec21db43b789a3134222b634e85750e17174481384bc866f12241af899f03da1d943b389a313421ac437942d3865a071c0e188bb0e1609b455c82d30baa17742f385270a6614b41ca895b12c225641ae876703da1b7c4ae81c7032e091c750807d1fa10b4e45d8ab9066e255c3e282d2866f2ae44a7826d066e1d843b5876d0ede25944b189610b460d1416b8fa9115a1e544098375063e3fc44a4433784da0cb40e38395066e0d741a7896512a2168c4cb89cb12c2046c4ac851b12aa235c4ae85851fc9235e3b1856b0dfa1d3e2e888d70e9d272e3b186f30d6a1a6c358895912c61c2618a86f90aea1c224cbc32d038e09b41ca835d12ca1d8c55c895b0d521b7c08d895903da25742c2832d038e27340cb49558b461d8c2478955132715cc4c7c5d11f52235e7ea88628e1722ec0e18b7f0e1617542ee85270a6614b44ad896112b21d9c0f6895d0ffb003c1fd82468e1712243e2895b0e1625843b3811b12b207b44ae835f0ffa404c4a4470b89121dbc37986b506be1ac44ac895d12c61d940f642d385a6269445d87c512b60b4c4b0876709120d7c4ae81ed023625621afc1c713250b4e24481c70ede1bcc35486b50d660f942db83bf0b1e17ba146c0110072005400b80f301e200fc01e8041036606240ee81b103860a340d281a701861c2c1af850f0bce149c299852d11ae2ae413681c7131e26e44f489e505a61d9c35086a306c2271c1868ca6931f09b40e38135137a263c4c1c9d307291ffe4ed8ab913950d7e136898306be12243ff87c51572071c4cb89b913d21d9c35189c7064e0d3c4d28394932f04d44de898f132e26963b586df196d265e0e3839506ba0d3c4e089af0efa26ec4c9c585202d263e16d8767061a0cd41ba89bf102a1a7c3c5880705210d7e13681c7157226d4169898f14fa277c3b386a3138a0c9c1ca876d06be27824c7c35d069e278c56189c4930726ac3e288d7935a04d455c89a68fff09b43b786f314fa1f14378868706ba0d54370470b8182071c09581c3016e2dfc4c784890e16143c2ea85dd0bce149c299852d133a26844cd876705b61a840f68a6b133e15d42b989a3132e0fc47f3843f087a02a432481e91d0d1c2e24480c1034e06940e1870b13421d9c16d87c5133a04d44c888d70ffe1db44d1835f86360d7a3ffc1c70ffe17ba46bc5850b16267c0f6899a8fff0b6c3b385ab0b6e267c4d2877d132624dc13987ff13051e963ca88ad1f511df616d876714e11c2e24480c1034e06940e381c3016e1dbc37987c50de20f9434d899d0c0604d48028991133e1b3c4d2876303da266c35788d713450a360088039002a005c07980f1007e00f402081b3031207740d881c3129a0a34122826d20362ae44a7870b12c214cc53e470b8312071c0d9803d01e2070c00a800300021d9c16d86a30e16254406883270f4a0e543be876d0f6a258c09c831b0d3e14541b04ab984da07ac106470b85b61d9c0e386a312a20c9c1ca876b0eda25944b1834506361c2c3a94a7d838e1dbc3798395041e181419881e8851b04ac0e180b716fe0a3476f48d7863615bc37b87098e9e1cbc45688af113d0a364a68a7d038e0a342ea85dd2022258c19a8daf032d0db62b9841b12a90a360e3894d14fa0a344b0876709121f144ad870911ae0db42f748d785b61d9c2c985ab0b6e25744b2834911ae24dc4a88a71861e1bf44e14937838e0c9c1a6839491af0d2416d876704e625243ffc31720191f1624487fe8e1325340e38a7d051a25843b3894f0d46254416d848912b6145438489590d4229ac0f68569202e2572384c489038e162c2f785b70dbe0c9c2c581c7032e3a347508fd1075e02640f4428d891222ec29986f307ca0f8c378860309b20f04343900512b2256c254895d093a32a40f641dd8256070c7ee8fdf0226045428785d50bba14dc29581dd018206943e2826d0e1224dc46b828d05a60b6c5d0493786aa07ac5cf428d91ae24dc1468767179a04d45d04709864e))) (q (q (ReplayFast.packedGroup 6 0x1dac3b78be50eda2f9c050869f0d3a2e5c5eb81d902361c2e2f58393072202d4059807b021d02860ed8029010607343b7876b17ca1db45f385eb07260e44385892f021e01ec0508a4f016615f419081d9172e0b6c4b3c1bf1fdd02860ed80290cb61dac3b68be70ee22f840508b670c52346c3028f8e8e17196c3b5876d17ce1dc45f0870b03b22d9c31482ad1a351c2e3b8876b17c2121413481c303b6020c0e6876f17ca1db45f38761172e0c6c16d81a513ae0a4440388090f161e343d488150fa603f41ba89670e16293a4b3c0b70ede1db43b58393022a01043608ad1033e32ca0d2c76f0ed62f9429182db0eda2f9c18d877117c2121413481c303b6020c0e687610bb20e4c1bf8291100e1e2c3d487bb102a03f40aa8375016e04ac0d281b915a1076e32d8391070e08fc0ed876b0ee22f8432d876d17ce2d9c3148d1b12cb1814156802d03d1076e3b5876f17ca1dc45f086111792184c58f8961125e196c3b68be70d3e1a745cb8bd703b2076c5b389470236293a4b0c5eb07260e4402b81108cb7196c4afc95f0c020db24afc76d0ee225364a6865692b70e944aac79703a5237e3b8876f0eda17f435f85f70ca1196e32d85fd06d9196e041876d0ee2195c4aa803912b2196c3b588df0ede2f945f38be10726302c308861317922c7c02b8059001e24bc4eb807b013209a41708041196631bc5278fbd033e2b424acc76f0ed62f943b68be70d3e1a745cb8bd70236046452789d7037e15f4190818f0a460b840ac89578fa2228c3dd49558eda1dc432b82350ede1dac5f28be107220e3410789538c262c7a43dc78f10f5253e37a876b0eda2f9c2f085d9070e0dfc185856317621bec5ee465b8eda1dc432b8027129d195e32d85f10cad253e016894d87220e1c11c494987220e1c11d49478302086c3148087016a3132363c76f0ed61b6a360c6c70be61b024a1c2350ca5230e09588c291af1a4c36d48d3803e003a461c5d907260dfc0da48c1804e003a45fc0a7001d22f603e800e91771e4443f867a915b0404445c7ab0f1a1ef40ac48498dea0c2a41dc5491a11209e18d87328fff22243fec8a311411f1600e83a90f8720a43f581d68f2f1fa43bec861104d1de63c987c28e3b1dac3b78ba50ee2182c5d1470b8afa063a384cc4d04423322373c5e107260e1c0cb46a98c3e1c72351c5f305111a8603983ea897718143468b8886db1dc43b686190ca10d862528341800e212443c877e866f17ac2f3802b003e0f9218bc8930f2d0b462a184a2851b1dac2db85ee83db16140cb41dd86a206da0d9c5710b2a06220d8c1b1062a0c4451041b194360c7c52341a7891e40620c4c779031d02a62ec876b1f9501061bf85d9036d00fe020803d007e03c407981c3016e005c00a8039002206c40d98189038e0774168838d051a069c4a389710182030c4b4897514ca122418b89770682143c2ea85dd0a4e14cc4bc897d026a07b44b6897b05c625ac3508a6b0ae625cc1f88fe7087e02a40f08e86862f12241c681c70b1614b42f785b112f204d44b6838906f20acc12b41a7851a070c05b82eb05ca0bcc19b86e7034a069c0618317139e1d9c508888a862f0bcc17282eb071a0b4425d86a30d520db43ff89ad13d2146c3508361062e0c6c4c689eb05e60b94461838907020de412b81ff0cd608e411d86df0152192c1df8ecc8d530bcc175838907020de416888c11356277c4ec851b0d420d8418b831b13161aa44f046a3838e137409a87ff136a269c4de851b0d4229ac24487670ad215d42b98709137e26cc2d583f11fce10fc21e866b0152192436f81e91d1912ee17982e505d614b4385877d0f8a26e44d689e90ece1a8c25d89c68efb0bcc17282eb135626d44ef87670d4612ec4e2470b8a5a162c17982e505d60e340e38135136a269c4de848906be17bc4dd85b713821df425d89ae8dcf0bcc17282eb038625344a789610ece1a8c25d8fd28d53095c0ff8239047602a432583bf1d0d12ee17282eb14210cde172828d0dce26444c38337018204d44ca899d06db149c3e24337851a0bcc175838105a2254c4a68961066e256428d86a106c20c5c4a4836d14d50cde373898709120b94179838d038e162c29685ef0f8a16dc36f858b05d60e040e381971d423a341d784bb03d10a360e182ed05e20b9c17a828d034e030c19b8af315f22c643b386a314222c1219bc2f505ce0bc4176838d05a214d408a833709120d7c35487c515ee2c9c5918b250ece146c350856b0e151aa609a8b0115e22bf4581856b0a361a84535433796422bd457d87670d462844583428d85ea0b9c17882ed14ce29a453b87670d4628447e941dd831206cc0d8812b008200f401f80f101e6070c07480b7002e004c00a803900220774146894712e203040d281a7018625a44ba83370d521d843b6876f163625f408d88ad12ed1aa619688bd038e299408d8977068217542ee852712f204d40f6896d12f60d541ca826b038e091c0cb83fb07e202ba19bc12b12d60cdc3b0876d0ede2c6c4a1897c866f25ac4b88489117a071c0958a65066e25dc1a0850f0baa1774293853312f225f409a81ed05b61a844b6897b14d60d542ba857312fe25cc19a83f1072a3f9c21e8669049a19242fd8693059d0d064bb848906be1f144bd81ed12f10cde4b8852d12d625c424481c70256) (ReplayFast.packedGroup 6 0x147c5e9851517de16fc3dd809513de0b6c40a87dd0eda2ff419081bf00821d84619814102862b9438e834306ea06bc13280f1165a016460940fb8ed61dbc3b88bfb0f7602544f7886501f61db43b5877117fa1dbc5fd869f051601044708391071a0e1c1bf83371fe6322c01086c10f5712ec26c899b001d0cde3b5876f0ee22fec16d876d17fa1a7c14583210afa06fc0c0804111c21d842f585e10bb20e4c1c8838d02b604444988089014206a45e9894f0906083c2e881cd005a3de4007829113362024266878d0fa622940c5872f0a82202a0d4c5eb0bce0f9401783ab024d03ee3b5876f0ee22fec16d876d17fa1a7c190857d00820e441c68c3312ce056c0e68c13041e07e4596409585b606fc291815480831db43b5877117fa1dbc5fd808301f627bc0e0852305c20104456876b0ee20cdc470800f0eda1dac3b88bfd0ede2fec3d58b990d3e026404d8b730cae028425d81a880831dc43b580fb13de0104572813117de04ac3b68bfd0ede2fec3d58b990d3e0cdc04a88e10bce17643de85070d32003c03e8ffd14be026404d8b730cae07ec0d480a08f7b1dbc3b582c711ad1eae19b876b0ede1dc45fd80fb13de0b8429181c101061db45fe88e1053e267c007807b134205643dd87bd0f161e343e887ab12b2297c04c809301362dcc49880a104c211fc08049a18ee21dac2f5839307220e3401c820f021e2cb4021893091bf070446f499f8eda1dac3b88bfd0afa15d452f811b17d9267601c820e92e71dbc3b684cb0d161af240bc37502ae205c4a3c88d0f790cde1c8838d00520cda020c7710ed6238402088c0866f007c1078336915b297c2be895912ae055232dc81706e901061c9807b008102563b8876b11c2196c04a800e90171bd42b08bf4812b1dc43b6876b07260e441bf807b1016095c0208b8b15ca03044988097012a028432b89728cb70e441c68029003e082419bc3370cb5202e03d8c648fdb2f0c37d8bf481531dc43b585eb015219ca3cac1c111591b1e3de888d0f5507ee2f585e109763ddc2fe8603087903ee04180fb004e04ac3b8876b0eda2ff4470876f17f61d842f585e10726003c03d807d03f6010452f8ae5037e15f419089590fa61f5c3c6879110a222a43ed87950d8e1ccc38e84bb0c4a050c21e8bef073e136428a84bd17d91f6e3b6876b0ee22ff43b78bfb0d3a1a7c5f6811917311e563b6876b0ee22ff4190857d037e1d842f085d906861fb40c687cf0fae1e543c887db115206ac397859b0dea158c5fa47ed86861dac3b7877117f60b5c3b68bfd064215f43b085e10bb205ac5fa85630dea1cbc158889f0f5322bc40546c78eda1dac3b88bfd064215f41c9804115ca04ac3b78bfb0ec217842ec8cb318de05ac0cf8bf50ac61bd43978ce5113e0b143ca871d10160b5c15840fb87220e341c3837f01f63fca0fdc76d0ed61dc45fe876f03f62fea07dc01f0ee21dac47080fb001d097e2b086f50e5d03ee1c9876d0ed61dc45fe876f17f617641bf807b03722b9407d8a5f03f704544a3809b01322fb4050865716e61a740d4c62d1a3503ee0de803901061db43b5877117fa1dbc5fd87610afa0c844ac87d10f161fb440a80fb16e606a459682df04be0dd41a1833d0e3a2f0c13e81fb039e2e620d4c76b0ede1dc45fd805900a62f4c4988261035103ee3b6876b0ee22ff42be81bd010625643e8878b0f520c8403d80390ede2fec3b08391070e0dfc04a809d1262028423f810101f6096c1328b8b165a095c02c820103d62f4c11d851f06da06242f981a10d8e32da0d4c7710ed61db45fe857d09061d8428f81bf10ca17442d08bef102a1ea419085e7071a040407e8039008a06a44f783751fba0b5c0a1871c93371dc43b585eb0bc20e4c1c88387087e0fdc03f83f317ea04340cb804117d224c452f8ae5018605ac62f49978c4a111a4cac86d0f81264e03f800e93231dc43b586190cd926360a18fdc92b30c840c748278d3e209a4a7c7710ed6253c3088958929f1dc43b5894f17a5262e1c8838d1fe1261e4bf88629307065c09049818ba21eb63de888d10cd1e3e3c787ac92ff22bc3ed497d8c3219ba4bdc3970bfe25de01783be92eb0a8c36048df82b2255c0c744bb92ea028425d868d05460a1446f8949058e0c7c68e4975814212ec15188df129225ce18f8ce28f2f056c0a5431f8ee21db43b5831f0f2e2ff24b5c76f0eda1a3415186be92d3044449849598c2e2cb24a9c60503cd253e3098b1c928f1dbc3b6811502261b02497c76d0ed61dbc5ff877117fa17ac2f383e50ff718445ea47b18a0a1b623cbc62b16ed0c7e3b8876b063d196e3b8876f0ed62fec596861717a50c7e313862d16e5098e16686de84530ea40edc79703a906963c987b08143028432d89490142196c3b5876f17ca1db45f3877117c217841c98391071a0e1c5b386110c262f2458f820f0072015c028892f128e293c0cb87710ed62f8449784850cb61db45f38b670c52302418f82630ec2020c0578959020201f43d4894f0f16228439640a18ed61dbc5f2877117c2254c3b5876f17ca1dc45f080a10c222f22050c1db010607343b5876d17ce1dc45f080a10072015c49781c304d2121408087a90f161fec0d28b9703b22d9c314831f045106963b580a100b2275c02b892f0ede2f943b68be70d3e0692050c1db0052)) (q (ReplayFast.packedGroup 6 0x15f44ac878d0e651eae27c814881f71dc43b680fb01411e4e020876d0ed618a40438a608f230e6401283d507751e36454878b90da1f5a38ec6870bf51c5e34685fa823b047400747098c0617ea0fdc1fb14ba29240bb8a0e83f707ec55a816b177d12ee1cc85fa89731a341518286882f0eac223431f8eda1dac2f085d90ac6157c30d86950e350a463c987e284bf0f5402f424380821dbc3b58bc70c262c320fdc17102d22b82077c303042d02563b8876b0cd901063b8876b0bc20e4c1c38041012a065c52f40ed87aa017204ac0410eda1dac3b88bfd0ede2fec2f5839307220e341c3837f012a04ac07681111fe624c44f780ef014202246098043165a12ec628869f1732262c07dc657063e3132077c76b0ede1dc45fd839106fe0e1c1c68095025603b47f989ef05c2148c2f583930082044449880ef0eda2ff4190857d01f61a745f681fb17962f4c022811681f703ec2f5804101de178421f802f0ed61dc41c8837f070e0e3404a812b01da3fcc4f78393022224c40c08c2718a20114021808717a62cb45b98bcb131604a207dc5eb008203bc2f084430c4a1dac3b7877117f60e441bf8387071a025409580ed1fe627bc17085230eda2ff4190857d0ec21a6c07d873281db1dac3b8803909722fb407689ef0eda2ff42be832103f61dbc5fd8523082d045e0df811681db07ec077876d0ed61dc45fe83210afa06fc020876f17f61d842f585e107220e1c3ed81191732062c3e987d70f1a1e4440488a901da1ccc0e6862504860a420fdc0ef012a04ac02087710ed617ac2f085d907260dfc0da8ae502d205ac5e18bf50ac6157c38b825f13de1f6c0fd84cd18a233d4686843f0822028225cc0ef012a04ac3b6876b0ee22ff4190857d0ede2fec3b085e10bb20e4c1bf869d0a361c240da8ae502d62fd42b1855f0dea126c39788a50f1a214425c47098ed61dbc3b88bfb0a361db45fe869d01de0c842be81bf00821d842f585e103161f4c3eb878d0f22214445484bd0e660e7c21f80a10976106462846d58a36105e0df82e1022f05644ab818a81e7008400740ef812a04ac02087710ed617641c9837f036a2b940778bf502d6166c61b80f313de1dac3b7877117f60b84291876d17fa0c842be81bf00821d842f583930722062c3e8878b0f7621940ac85d1007203dc4b440f38ed61dc41bf85d9012a04ac1c981b515ca05ac3b68bfd064215f40df80410ec217ac2f087db031632cc3eb84bb0f2222a43998625088e180c4b540ef8eda1dac3b88bfd064215f40df80410ec217ac2f080f3022e27bc3ed818b19661f5c25d879111521ccc0778996822f03cc3b5877106fe176404a812b072606d4572876d17fa1dbc5fd85e70bc204c40978bef0e3a105c08b8bed094e158428386230daa1c6a08bc76f0eda12cc08b44178ed61dc43b78bfb01e61db45fe825f17da045e34e8975196503ce3b8876b022e2fb41bf85d9012a04ac1c981b515ca05a45e1819d070e212407941178ed61dc41bf85d9012a04ac1c981b515ca05a45e1825f13de06643ed8117082e01fc1fb84bb18dd105e3b5877111c2003a12fc76b0ee20dfc2ec809502560e4c0da8ae50eda2ff43b78bfb0ec2178429182e1026204bc5f7871d094e158437a825f0d3e09f45cc425f864215f439780fb8ffe1ba2079c76d0ed61dc45fe83210afa06fc020876f17f61d842f5839307221a7428d872f11422294454878b0f1a1e443dd886510a21f5c2e884bd12b2105c05083f117d211e423a893117a604444b0805500722cb44f782df02b103be190857d0ec217842ec869b0c0625cc12f40958ed61dc40208391070e03cc04a823916e502563b6876b0ee22ff42be81bf012a1e2c3e887610ede2fec45080ef0c4a209c5cc83210e66256434e8bed023a1eac02088e10bd60e4c1c8821b010e24c4086800f01f60ecc4cd40ef81e601043b8876b07220e341c3837f04862dcc38480ef04463ffa077c7090ed61dc40208387072203cc12180ee8e131dac3b88041070e0e4407982430e122dca3d5c0f300821dc43b58391070e02843d5824316e60c7c0468c4c8f5703cc3b687710082253219bc60707790a46221831f014103ee3b6876b0ee22ff4190857d00821d842f585e10bb20e1c1bf807f0886189432987310c36158c18587ec81e7073404a878b100e1db43b5877117fa0c843b78bfb01da0a7c5cc40ef844a2dca076c69f05b60a4204ac76b0ee206fc3b78bfb0f7602544f7852305c2055204ac76b0ee202545cc80ed0fb60a8c64540ed80821dac3b885eb07260e44076893102b60442076c76b0ede1dc45fd80ed17de145443287dd0eda2ff42be81bf00821d8407d836305ae1c7409f815b15ca16842e881af01e603bc60940fb91121dac3b8876f17f603b45f785150ec21f6c37440ed8ed61dc404a8b99102a1db45fe8321037e01043b78bfb0ec217ac1c983910282050c572871d05ae0d0c1ba815b022224c41328261165a262c5b94095902a1f743dd876d0ed61dc45fe8321037e01043b78bfb0ec217ac1c983910d3e0b6c04a89ef01f616fc28a851b0a3e2fbc5f68bd30f5605040a18ae50e3a0d0c1ba81af016e043449880ed066d1eae02087710ed6238464581170f5503b63b8876b0bce0e341b2826501da2cb40d7805915ca05047ee43378ed61dc43b78bfb01f6) (q (ReplayFast.packedGroup 6 0x21263b68848934b1dbc7f548bb8eda22ea445c1cb1115172e01585ca90170e74405433780620cda403c397100d268e192896e81f7008c07d47fb872e1fea3e8c1c30fa10f262b883c892ef0e5c4bb49a1872e2aea0d3c52d034d07b60e381ec83bb07140ee499f891e2f2a4cdc76d1f91265e0168fa28223072c088410b8396042a087c1cb021d0eee1cb83ba821b072c0864197838e065a200c39b080106e60e281b8836b07140da43b9872e0ee21dfc397077d12b61ce84ac89570e7425544a9873a12a21dbc397076d0f1e1cc83c6878b0e641e244af873a12ba258c39d09610ff61cd83fc880b0e6c20243ff87360ffa201c39b08051d263b687488de71dbc37946f18ede1bc2377c76f0ddd1bb63b786ec836f07140db475f8ed61d7a3a3c76d0e8d1d163b687448e871db43a147418eda1d0220dc3310835262e33b84490ce120761ba85d114c62072409c81306e9261e1ba881f1039260e2358f9292eb01ec08180ae900722bc40147b18db60b343d8477f8efe001a169c76d0ed60b4a4b9c76d0ed6156c38c489990f2226241dc973107632aa4b9c5470a8632924b4c76f0ed601045fc86131655259e2f085d90ac525863b8876d00822fcc37c8bb892bf01dc1a0495980ee15241f7495780f23e2244ec7011f3e12923fcc7f90e02204444e49558df21bdc7c5494f8dfa1bec028494d8eda02845d786f7175924ce2078c9c926301e476c492d98ae10546904923924624b40658904925f030c0628a8e91c72f6c5ec862916c123860df82dd02b1235e0228261010e1e52355c6ab0d6e17ea0b1c16302490b06160828906a2051a45dc3350e8d22b624785810bdd22860e481410371222e24b810c90ab097433d48498d7616243a248158eda0bbc35886ee90171a4c258480986421cc2403c5ff07751fee2ff83be8fb7174c2eb84428f83149c2d884890bdd1eb630c86748f270e8423d841e8dcf17444c381ae879306fc189817103150ef628b813102a90e4e0e180890af6063a16fc1bf063a021c0c742678d160e7426784ae82cf0b8429181058ba21eb40aa40fb820a081c02f405181f6009c028807b05bd03ee13380210bc217ac0b380fb087e014403f82df8eda1dac471800e85a71a3c38d40fb8eda1dac1c985e107220e1c5f3895f047e2ddc07d808d05bd099e497816782ce1db43b588e304c700bc007416782ce014405b876d0ed61dbc5ff8041072617ac2f385e1070e01ec0cb8a61037e18443098bd5165e0f8c02b803904ce016449989f3090a0b84291888b01fd06a61dc83bd0bfe110a0b3c76d0ed61dbc5ff80410ff60f541c683910ed61db43b78bff0082184c597820d00a2059c303803111c60e4c2f083871ef6065c3b8876d07220e341c3829f1f2207a40d482c5047e19442fb828482cf1db43b5876f17fe01041c8838d041e2022094c955074d028e11c843f0cad01463c9876d0ed61dbc5ff80410c262cbc020812907220e34107805107aa1dac3b680571266099c05180390ede2ffc02c89f30a460b843ca86e70ec2070c0ac88bb0f8104a63b6876b0ede2ffc02087fb02521db43b58391100e1dbc5ff8041071a08344044129872601442ec837f02520f040db876d0ed6059c2f583910726201c08789330ede2ffc0208ae9029e0b3463980c1171a07ac404412980a204a40b3876b0eda17ac1c88393100e043c49988e317d60f240a0850115d2030c63941298eda1dac0b381290bd60e441c98807021e24cc02885d906fe27cc022804317aa2cbc13182d307821f6c0f581b7028d0b4e1c985d906fe06dc0a442638ed61db42f583910726201c08789330252010c597838d0419059e094876b0eda17ac1c88393100e043c49981c300a2179c2ec838d06fe059c0dc89f315d201140218bd5165e098c1e08beb0fb6030c62d812f05a62e9a131c76d0ed61dbc5ff852305c22fc409885a102aa1ee4457885509c904a640380510eda1dac3b78bff0726179c1c6826302ce27cc29182e10251098e3b6876b0ede2ffc0208391071a184c5978c2b041a1404131412980821dac3b685eb07220e4c403810f12661214134802d0ede2ffc0a887950c22184c4978bd502522cba403c76d0ed61dbc5ff80410f26201c02b88098c262cba403c79300a20f54051826700721db43b5876f17fe01043b089330386184c597805913e60b8429181590f2a1f04436887f0cf61b9e041876d0ed617ac2f086250dce111c530808917cd1ffe04b800e8fdb1a447b340518bd601442f383e30f271dac3b6876f17fe1fec02045cb885611f603e80ac80a31db43b5876f17fe010401c86110c262f54597826700b2015c4f9893305c2148c24280510f2904a60418041090a1db43b5876f17fe27cc29182e103821d840ac87c110da21fc33d86e714c21e4c0448b7717ce07641d5812880a3020c020876b0eda1dbc5ff861117aa184c59780571266016402885eb0bce0f7c1c985e1070e11f44c141298dce04a223ec0830eda1dac1c985e1070e0eac5f3808905bf065c53040a58aee237a051c0390eda1dac3b78bff00820e4c2f583910b96171c242847d12662f9c086805700aa02940518083165e27cc5bb8a6105be0c7446f426780821db43b5826704d22cbc02b89328fc71a4c36c47db8ed61dc433947d790fe1ebe43687ae8fa309a424280fc8f1b) (ReplayFast.packedGroup 6 0x302e00e8f6897cb2f144be8245196e255c2248094978f17f42fd4bc597ea343a1b6cbf512fa09143b8876d0ed61864336836d1a1e194c224840700f2086c572cae507d52c2e37a8bf512ce2f4c58580410c162f1a585cb0b178325843058c0a96171dc43b7876d129e1bdc5e0860b1789090e5858242965320cc1f78cc51a1a33bc684801d17c925a64be87710ed60e441bf82570c3211ac33642438486253c4b44b0b8ee21dbc3b68b29129e1bdc5e08bc50c262c2a594c76d12c2302c3098b290df22c22605c76f0eda2fdc37c8bba978f1dbc3b58bf9129e2f1a5e9c38706fe0c2a4a1c7710eda18044a140a397ea1dc43b685eb0bc210fc5e980a297a318642fd4bcf8eda1dac5d58bd10df22f3a604c821074d22ce459867a97ff1dc43b5839106fe095c232866c97eb2fd45fd4bfd8f0a08625fdcd070f7a33625fac61d17dd25ce34a89728f871f0c1d24229803a08a25f8c1f71edd2fbe3b8876b08ba19b25f6c1f704363dba3fcc7f904312fae44c87f497d3137433c4be590961df45f24be7896a127a5f2c4b5074e2c9c24f4be18c0217ea4aac07912a92f763fe881a97b3150c2524bd780f20faa4dec06713791b7e28086de916721ec4594bd5840207c25e9c6010ca1028e3b8876d0bd617841c8838701452f36035821492fb1dc43b5897c979718742004bc985d21bc2196c197065a04925e1c327032d2efe2bf856297631a5c3d14baf80620eea5d4c331047d2e9e1ad81b6974b14b429283c297470f2c1e34ba19b3e01ec6f74b9f8ffa24ea5cdcf59163d2e663c28216972f07fc15981f2972b1dfc3e4817a971f0cac1358394971b1c8438d8583162d2e2e6248c4707292e2630f82531f752e1e29c8f70970b1e1410a4b738062181c5b9827b07762e0e2488684965f10542078dba95ef2cbc411882f07d6112457b8f9294431a5c14c8a209703394425a8e5a96ff086c10b4b7d89160f125bcc82f07d92dde150828496e700c43038c3b04f609dc0f24b6780523d72597c3a307960f1c57bc4dd15ed2cb6112808e96571284593c3cb09ba0f1a592c3991f652b9657288349647005c6a54b21875212cc2574b1f802e00d43bd4b1d807e1e0a05ac77b15ea20bc4e240b1816a00240584b1b8d2a12bc25684e716012c6622b8abc962f0cbc3a44b1585d21bba589c695095d2bb61e28aed078d2c463f38f59042d2c3e1ea83c6961b29941d44b07899212ba582c695099a12b425783b909ce0f445804b038fee1df441983a5138b27141f54b018aa2155c2f74afd80560eea57dc4cb09592be634a84b095ef12844238843105e20841f589c5074527664ec84a495eb29941d24af387de2bc67e184a295df187c4d64aed88ce141a4eec54513b92b963c4821495a300941ea880095870b8440e4abd87a20f1255dc02f077129f600a89cc94ef1f841ba4a7182b629ae010806094cf007400a8d5a94cb20840034a638206017a530c031109620cc2a28f710946101c25989a694bf07dc0f94a5d84020782527c0330f0d29263c3883507d528861838286854f0a9c0ff895294231c0c2fd4a0f8eae19b24f9c2f7042d27c612681fd03e127be21b83be93db088c4f449eb891609ec34249e983f200540e949e783ee07424f2c3ef13c713744f0c4491f25277e2a283c5078e112426e89dd87de3f0c44149db8a8a220c4eccfc31ee1275e151860893ab1c8438c83070e91274e3bd80071eb21f944e8c21703ae21f617b887c939f0f144238449105e0fba4e6c0350f05272e12a81f0938f11ac1e249c183ea07cc12281f7138127161e58449078927063f98214937f093410181f0937b00cc07580130ef61e7c04749bb858a07d24dcc697058a0a224dbc22300f2103c00e83eb105620d43f2878903a626d610a89b383ee09140f849af8032074a4d6c3970d121c2233cc4b50941087e33c821f0c6126ae0ad8120935321ac45a49a78c0e0efa470c60700620efa46bc225082a18ca457c4a11efe0ea2451c6891f35225620a83ea912719c433b8630911b0bdc14448878a7211241f748838a8a129243ec28b050d21e6013812690e719ec43d886490df1364301897690db16042b04189837e06222e4c1bf0b9106ce0df81b290c3120c46b41a9872e06a20b3c1c102cd1e360df878c90ab06fc7d340a58a3a029236ac5770da9209e28e88e08f271da442a41638042058a12fc02504bd0ef60e083bc8ae715cc3c948098eca202240fc767104d20461758fe8831b06fc0c6418b837e062a0c3c1bf030d063e0df818e8ea31d8c3a8474d8ec61d32374c7670dd11cb63b2872c8203070c08040fd838603f20acc1c102b1054e0e0815282ab07040aa41578382055a397c7650e5d1cce3b287328e571d9439547318eca1cc233dc7690cf5203e40f880e8fb3207c3ec47e190da1f823c3c8110f0d1f3640887cc8f3720443cd47cb90c21f2a3d0c8610f41210643e8840907321f441c4857911a215a428c88d10a12176451885c906f228c41b485b915e216a3e4c8790f9121a644388728f3f221c3cf4799912a1e62433c8931105174643785d090cb21a42e8486390ce174240dc8650ba1206643185d086eb206c1ba477390320dd2003c773000d1e1e3c380068eef1ddc00341bd872e3dea0d5c1bd035506b60de81ac81ff070c07f41af837a06ba450c5b51141))))) (q (q (q (ReplayFast.packedGroup 6 0xe54020c0510bee01045f786931a0d0eb60548ade872305ac523405180820e6c02883878c4217ea0edc01d03b60e9a04ac20103e501064b68041012a32445fd8d25075a0b34674437f844a2f3210fc34b0ea1025604a802f070e0254008837f17f61fb4349876b0ede1b6426e86df0082348c67d821f1a320e3625a88ae870f01044b68d2486ff01444b5436d9faa1d42051ca4d159205a45d6409592aa189c461809512da028a18fcb53143a05a453f42d396ea2872051c04118ae028c18f892d0bc217642b18cbb0bd6110c4a78391070e0dfc11f830b11c608943b6817716a502560328627118604ac0208bfb00a21dc43b7876b0bd6179c2f085d907220dfc03d896d17a632ec2b18c77006e066404a85f70cd20f147c9867309ba091412b836d0eda0e340f282d303d61c2c1f286db075612bc283436d80ca01043b7876b043608543f88a97027a0abc1b646698bee01044b685e10bb2158c65d86690d4233a4051894903e2076414346a1929e1a843b0876d93ee2a0c0b88a7a8ec31dc43b68211155e18a455946a1929e0c7c3b8876d0ec22a4c3148a90812b0c7c4a7804117f601443b8876b0cde0254122844901a23e1c3f8882d042a1a8410d840716161c2a534c4a70abd189e313896d97f6014459246278bc20e1c0cb862701322552313c5e1070e065c0208cbb1186253c3b6896d0c4e255403d809b18ee0664544862b159d189e4b685e1070e065c0208cbb1186253c313862912aa01ec04d8c77033229fa4b6c5e1070e065c0208cbb1186253c3b8876d12aa01ec04d8c7703322b8c565862d150925a653f891512cf030c0608ae492c3040c02e403f807e1e1a4adc18d12af1f443c787d492ab3eac5fd494f8146347402080a31a421b7c5fd48e38ee21db44718b6116da189c5b548e384361dc43b68f5711c520ee01881e48083010441d831f008215245fd87ed196d010637a85e10bb2158c020494d87de11244ad8f928083010437a838706fe0c2c5e040418ede1dac020860b17f124ce18182188f7b29a457f813112d91d863b58b390eda2cdc05187710cde19cc30f844915ca255459a8d20863f0c7c66e46df80a21a3c59443ad8ede1dac36f40a9977a05a452d4051815201442f887710ed619b41d68c6d08d63402372c22313a50eb605b8051015217c43b8876b0cde0e441bf8257063f1ef468740a189f212c2028c5f10ee21dac33782450cda112405485f30bd6178418f807900a2101c7f183ad15ca2f5c4b3838d106a1e2410c82f7129e25843068bce80a301e42f8876b0ee219b422485f30cde091418f805101422b945eb838d106a1e2410c89671299028602880790be21dac3b8866d089217cc3378245063e02a4050838d043e08543fb8967197620cc1f785451da63462050c5f10ee21dac33782450cda112405480a10dca180c499876b0be21dc433684490cde091405080a3195d1b963b585f10ee219b4224866f048a02841c383910146014411d876f0eda32bc64a8cb304461c945b840a18a920c0c4ab40518be21dac3b8866d089217cc3378245063e02a405186070c0a259c050821f00a21b947c68549195d1b960518303195d014605485f10ed61dc433684490be619bc122831f043e259c3b7876d00a225543728bf70c162fca372c0a90a9224ca10fc0a312d23482050c0790be21dac3b8866d089217cc3378245063e028c3b7876115ca2f5c050821b105620d4438878904320c4419f894d1a423034691821f11c616643a888b7130e1b945b18bde929b0bdc4a7894c92cf02a44b3494d8eda02845ed86f912992dd60b58a7e91c71dc43b688e296e32dc43058b7497c70b140a34975803e25d25b1c76f0eda2f8c3148b62989b151425143ad8152028c2f585e1075a10f2624c07707dd30ce00e83a498270f2c1d34bff896a0e9a5f2c079158334447b847b1880e02c2054c5f117de17cc05485f10ee21dac3378bff1a0e1dbc3b585e70bb21ec24b9c8690c610146020862700a11a8e560813c8153304c05483fb0be21a8c4b985f50be6179c2ec838706fe0c2c22e8be5050e142c08e84ac815317c46198c130d4617cc2f385d9080601fc258845d015231342854be58ee21dac3de8be49867312461985f1182611940548c4d8f7a2ffa624cc330d46176460983f10be6179c28584b0986f2aac54d813312a130ce2f88bee98571bdc55a4c2780de2bd2609c5f101292fd603e842b08011a8e2f889730ee21dac1c3837f06161a8c1628be597fe19ba5e2c23b0155277e03b89de96530e647d84b0b880e1e444b4438d81460e441c6838706fe34841118cd0932300bc1dd497d80460b4a4b4cd13081e33ea499c9331949256e26e84a49287076411d436d8db6349218fc76d0ed61c6438d853905ee3e32169c20103c9090e00e895a814718641b6838706fe028c18582f717ea25f4122876d0ed61a3c38c85390f7a264466e8c990892255a051c36d01461ef44b440a393220db430c82d3063e090c5fa897d0bd617641c8838d08de0954105894301460e5c3498be0863f1ef4674424397ea0c7c121436d978a2f94585861b09362fd44be82450eda1dac03c8d0706da26442f986010bfe17f4224871b0e320bdc29c821916521fda585cb0b1a492b9603c8ae497cb2c2c6928d150c361db43b586950e361c6417b853917c9) (ReplayFast.packedGroup 6 0x3eec36d8faf05de3f2c7e18719061216a47e486b30bf60e6c1ce855f03ea178c12680509f971d5416386930db61ac47e4c2c717bf1a4c3aa86db17be3eba7e1c2c71f7b1a4c1444fbb860e345419782829f6b0b8c1674bc5871e0e140e381cb17893e9e1e28f93079613746644fa387ca125424786569f3f08840e94c9d9f1232727cdc5130b3a17427c8c2ef0d6a1bca7c7c06f0f0d3e2e03a878693bb01dc4ee4f89878e12247c94f7f842e3dee7c081d69eef00040cc8136978f1a1c5e34f6d8d1e186c3904f678c361a2439a871e9eaf00941dc4ac180d6089420a8ac0934f08d43008d0f087219544d386589dbf20d41f74b638966049a4f7c02b13dd254e1a681e916c6254a57cc3d310012a4624386950ec21a5457c8a91095d3b663108404866f0e5c19b4daf803e3d72692c4a31f3e1bfa691c7ed0b56100a690c1cb038e00a40564d1d88ba327a68dc02100b9314e0e581c9003e01725f3c4b5198a2f9a594c06b18612a7626e8148951b000c6484a6d839607140704a5f8bd2072c2f681c900b6018c01283de9467072c0e28a2588be038250ac1f700b526c649481cb038a071c0328071136201d40358c35142a0e141c78a25047610c430e8cbb193d28960e581c5038e27fc0584a15805202b44ffc3f101c126c603a8c5c92e3009c05647ab838a07243d5492980f201d4651492780f201ac62247c3803a1f0a492c1c50392052463c40b9804e02e2481c9470cb523d61c2837d06151e6e190872e817f119407040bb8d1a0a1205cc1cb038a02e44818c3d12e22a744d88a3314da07ac546800901be30bc05f80bb005e30fc008838b070a0e3c1be802d1ffe071c0e48787000e20a450a41cf86760dd205cc9b1017204b459440b9936200bc61f8021182223d451281cf14662ca41be838f07160e140168fff0042304400881c7039202e453e87870fd220a44ff41cf92e2072c4938929039e09f449241cf804230440178c3f005a00440e381c90516048c25981cf0f360e9a0e7c37d071e0e2c1c28fff0396073c11c89129467072c0e481f70086018c60849b1987a25c40e489b1058e314a512c169186925c661e82af14be00b44b88021182102e605c8a25185d25c61c7838b039207141578147186226744b84a258012072c0e280e100f2310c22f8c4492e307140e48a6d025e25c250ac7e513ff0e9c0ea893f89660a2c09148f580720e2c0e581c7071e072447a893f0086285451289ff03d600b410449ff8392071c49f81c513fe051c519812f186128960e381c513fe072c47a800901be28940608c2e9a330f3c6104d158d2e0c1c38d4d1385d60b8c0f94d118be617dc195832f0cb1343e014823503d129a62bf85a914d109062a384a4847b08f41c182409a1b0e241c082e303ce40240f04d0980c2016c293849707291b1e006827904da038a286c2e10a46055c36380fe8a1314342ea85089a0f17b42f483de9a03149c2814ab985ca2ae267dc2e10dd133d60198d5c828b1a640a282891f9e0d440db84f519e9051634c8357028a06dc67ac5af096133be2a384a299d317dc0fa81f3050a0a241a7826d05d60a740284ce58a5a14941e34ce38aca158c2d58cdd89e23e4a66cc6e10db613b43794233846608b40284cd1845608c40284cc9894233167bf83a690930cbc4244cbb80fe117c2004cb79f2619c4339861f10212df661d8b7d0d0932ce1e28f93195f149c1f24cab8c42119420042cb859607d2654c60703cd329e17381f2994b0f147c985270a0d32761f283c69933160c3a34c958c0a1c72648c4b51609322e2d687150ebd31de35487210d121d222dbc5b706b21d7a639c66d18df19d4636c2710d0931961e28f93179716a45e54c5f88220e925d3c5b5174d316e2a18af298af2f743974c5183d20bac0f24c0d8a4a142a5fdc5b5036d2fe63e6883497ef03ac0244bf3804608042224bef84aa07d23cdc79b00911f0615487c0888b079419581e6888311142ef844094bb008c52e4be38db61b845efc5290de51e6e3cd882897b70bc40a34bc18a862f025e9c55b15f12f3e13d81f09797149c2f74bc187de2e3e7e184a496eb0ba45e486f30d962f1a15dc2bb00a12dc621383d307292d8e1728b38828b0d5c0a285b503712ce6139832500a12cde1e0846e966b31ec60b8b158396072458a4b29987a2c6c6184b1580462c5258dc1c503922f8a58ac20100b52c4e01681c703923db2582cb0507512c2e0388786960b3dfc2514b018396071406f4aff805e048257ec1c703920482565c6990959269e018832f0c8621244d34a918a4a16c41ca4a858eaa1b624f5c66f0cea27ac0f8496d8ab6100a4b5c697050d04a600e812892ab0ba4379494f8da22c524a4c5290de124de29284a70a0d24b61958ff891c713ec34884ac91870bcc37948af8afa1ff47d287310606063216dc2db0d3e1ba2408c5b3102122b607285b5028a0d5c0da481186b21b5c3af47ed88522f2a3e0c191004e047a0eec5b503b91dc629b86f28d5b1ab419785fb0c3e1d1a3b7c55b16251dae21c8afc8ec316042c384ae8e1717740c984c9024e04841768fdc8dbf00dc7c38a9701a2278c09e404180822e3a350c041160919a60208b1a8c4f010458045ef808222b22f5c0410f810d7e020835e8bcf010440845e1808224da2ecc0411fcd0e5602085ee80a3)) (q (ReplayFast.packedGroup 6 0x9a429182e106420d8c0d1c1a3033a0dd44ca815486c70c842be848504d2148c170881d0336059a054c4e302da07244e481c7039624ac0e28aad060217a452d836305ba0b5416c8b09173a2e447e986e9177207ec24285a7118607244e481c71482071455681bb0d361ad43588bb5015215dc28e8c5689c705b42f6838f0ed23ea21b1c16d176e296c1b181c91392071c52081cb1256071455683010bd20e2c0dd8375127626543fe8add1612010c4138bb509c61bca56ec16d176e296c1b181cb12560c047e98add090a2ee25dbc1c5155a071c1a5834303f61ba45ce4a5b838e05b452081c5155a0e142f1831906422e4452d80a895bb07244e481c71482071455685e903760dd449d89950ffa230c2718bb50aee147440e819d02a91a7e4ca85211351138e34d86af015215f43974363839624ac1348fd3177105b618081cb038a06ec0e3895d09c605a4189890702da16fc2e6851d0a2e148c56b8ad915ba0d8c39481fb120629d434f898694eb17a40e282dd05b229d454c86b51185240e45b87508e5317a41c586cd0de10d8e0e281c706720cfc54f86e903f505b60e284e302d2072c483831312ba06ec0e3816d14ea010c13282dd06c607ec4818adb0ed21ca419c8a9f0dd2184c56e472985ba1ca2481c1cb038a241c0dd865f0cc22b4c0728a8f08f224bc19d8c031fa10d8e4ae82dd039607140b48907062606ec3b1833f0e5105b60e284e302d2072c483895d060206ec0e383850bc6240c0b6836305aa0b8416c8a9f15ba2a647e98adb090a1ba40fd88a30da22b642cf8751116a21ac7ec8a5b8d621d22451c5e907161bc2374c5e907161b3c378416d89c605a40e288cf038e05b419d8339067e2a3c54f81fb0cc22b6c35d86670dd221662ed837d0ebe214e34b871e8dd30714367860b15b91aee0f5838b070a178c1c787470e921c14374416d89c605a40e581c5120e05b434fc269114505b627181691206071418983010bd206ec4c388ab10b22a640b68add11861a6c3588fd90e5e2b7a0b6c4e302d2071442c8a9912ba072c48381bb12060c4c32d894706ea26a47e98adb0f16261c42988ab02da0e142f1869f0e921a6c35d8ad70aee296242cc1bb09c605a448183130cb6251c4ae885902b129660ac8393097a00ec01e8af48d3f138c1898169060207140e38385071e3f6456f88090e5e1a7c3148a9912861db24d4c04502b1240e0e2876911473f4c56d4859838a138c0b485ed071e21643b4868515b5216627181c502d225740e58907008a2afc01c828b062617a40dd81c70bda0dd43c58393014615047eb8ad68a83071c0e484b30245138e0e383850bc607242718a5b0e9215043a6c6b10d5e048a394c04304ca240c0ac4541838e1502393c03907c51ba6451820a89c7071c271854194b2071c1c785ed0d0a182c52b44e3862a1d940e281c7140e0cf40e588fb12ba0c042f4838b037617b41c784e303f61a143798a570d3609a43a688b1116e1ff44c3872f05b215d451786b514a5138e39185e90bb60e2c1be84e30ebe1bbc30f86890e3d138e0e281c7140e257418081c90d9e1b3451a814d025e1d5464743018bb60df437a89a90ebe0c0436786cd09c60c0c0e281c90bc60e1437a8747039606ec0e385ed071e2ab44958bbd148227245db8b9d0eca15f419085170b420b541a18685177209a4242881c89c71bd42f183850e8e07140dd81c90a7a151c2a08367127a0e443b286e902d6254461b8aab0a2e218c42b84e28dd31d940e281c9029a072c0dd81c713fa23cc5188a3f025e0b541a1851709c6321c42c8f950e521de4409881901f2055a1b3c1c5038e1ba2180c9a90bc60e1437a8747038a071c18083670dd305dc0b886fb14190d9e0e581c7148a0d9c374895102d623cc24284791486197c51d46e9927a148c17085e3070a1bd43a383910eca150429e81cb0376071c2f6838f10d6223c34286e90e4e20747f3816b11e609a45214fe7839607144808269155d0d9e2f183850dea1d1c1c8893d1fce0d9a522c1c5038e2ac40b58a44872307140e383909fcf072c0e3895102d60d1c4798a23090a1984521495183960714480848508f22abc32f8aa6927b07140e381c9127a05ac4a8436786ca0d8c1b385410a7a07140dd81c70bda0e3c291886b111e21fc34286e90e4a19ec557816b14850c0637a85e3070a1d1c0e581c5037617b41c781c90d0a3fac1808aad12562ef44e48bbb17721d9419082e10a4609a42428fe70ef2261c0cd81548603072c0e281bb05f60c044ae816915ba2b7c4838fe915b53fae0e581bb038e07245208a5b14b223ec4a28a5705f60c047f4c76505c2148c1348485130e3f9e44888810dd21c9433d4fe594b205a456e4fd982d215f456f495d838a071c0e4895d02d225124d4c5e3070a1bd43a381cb038a071c2f6838f03f63f3c7e5892b135209a47d449a9838e29042f183850dea1d1c5de857d0642071455685a706961d8c0dd89a920193ea63428bb89353071455685a7069607244e481cb12561d8c2f4838b03760b5417082d9173a2eec5c88fd3177212143788f910da22ed47d48bb70a2226a27e9c5ed071e1a127e8c0ff0f1e1dca53bc12f05aa29dc0d74fcf838a071c37e86f907593f2e0e281c70dee0e461c88ab29f93328c61a841519593eee1638693050a1a4c163861f0eaa) (ReplayFast.packedGroup 6 0x1ec03e8c5d19463f8c05e80c303ca0fac41a836518320bfc01f8c79028e0b3465a42ff87160e3c10640858152071416d81cb0bda178c33380851946110c4b382ff18b9021605481c70e5e30640e5838f070a021411f85cb1936199c04e82db0e0a31745198c9e8e0b005c382472f81520e3c1c2808504760d9658a8c96810b071c05482db0e5e30d4035878506ca085c50d87f7010a1e6c62e80bd0f051f760228b508f0b1cbc61a87850f3701fc2328a6c8f0b071c50f808500d6317406080bd0eeb1e145e6472f839607140e3807d0156004464f8a2518ba1c160608071017a2e12373c3e101710d9616d859b067a0f9c0548cad186a01ac3738c5d035a1f7442e87050eea01fc0e581c506c91c162b786fb0a991b9e0548c3500d60b6c65680c1042a1fbc43886330df61b9c3118cb88dcf32e4391871f0d1e32d2333c0a9038e0b6c1c2838f0cce08fc50e8b6116a615c42cd833d06261b9c38286f50a9a217c3ec818a8e0b0e142f1874719721bec5b246e792ce06b4356c7dd1f4a062a333c1cb038e0e141c780b10476348403d807d18ba259c6514629879e306218dcb8f07d90bfe03d8a6d08920d9457242db86360bfc05482da8637201417f430186021bec37c8ae0860330ac55642ff838a02a465c8cad05fe1c94658831b0c52176c1c2838f06fa1ab43338aad119629ec54586f706022ad2333c5db038a0e141c7837d0df61be44678a83151e2b84180c75f0cce0c02356c1c5015232e465682ff0e4a32c418d86290bb6072c1c2838f06fa1c1437d86f9119e241c5418ae10d5a1d7c3738ad28e0b07140548cb9195a0bfc3928cb1063618a42ed81cb070a0e3c1be8aad1196240453d86f70d5a2ad4553875f0dcf1994180c6870bf6181411d42ff838a02a465c85e3070a1d1c18d8301180a2b7c55985710dfa0c4c57486e705fe07140e5890904d206ec1ba878b03151b9e0e481c512c60b541708aa10dd22b9a356c2450396071422486ac86370e3c2f681c50bc60e1418d8747015232e43428aaf15b61bec571431b8dce20142f6838f0d0a0714571870506351ab607286ac8637178c1c281c515c61d2446881c9038e0c6a373c7230d77187c4294365848a037a180c1c7038a0c041b28a0c8d5b031462e43658bc60e143a3861f0e92071c0e288c503920c6e35686ab02450c060e281c7140e27f405487230df632e435482db8eaa32d2054c5e90716072c0e281bb038e0e142f181c9060202a418d817702e224d44768fd314121da4242836505b607ec402833f0e8e1d4450688b11faa15bc18a87fd10321cbc291869b0de6282a16dc0a9063605dc0b886bb06ca071c0e581c511da3f4c504848504d21da40e48935060217a41c581bb070a178c1c786e70eaa1d1c68f8a0d0ade0c54314881b10c621ac3b687fd0f661cbc34d86f314160b8430982db06ea27d44fc833903b227ec163820a8dcf071c0e285e907161bc43058a0a8d77071c0e281c9126a145c2918a050e52282a356c6b90d590d9618d80a902ee05c40e281c70b3207ec2ca8a050e52282c7e9860b14110c6e2f6838f0d0a07141b280a9063629143058aae882f1de40ac4345838a0f043088aa286370d140e283650152071c3cd831b0d7616542cc8aab0e5207ea1a2c1c506ca17b41c787690dcd0c6e0e28365038e27f4054893d0bd20e2c28e85170a422aa45558aa30e5207ec7e98fe7082e1bc43798f910da21abc54a8a9b07220c6c16c834510a9105e0e281cb1202071c4fe85ed0bc6020c044841715491e6e0e281cb120217b41c784850dcd1aee05481c5038e0d944fe8571037621ac40d85d111523e9442787790d751b9e3428aae8d7702a40e281c706ca27f40b78571127a0c042f4838b0d761a6c37946bb838a072c48081c713fa0e142f1879b15661d2435786b115522a5416c8319135229621b2c1cb038e02a40b588f31fa6290c24281c50d7607ec3b183650b3624f418085e9071606ec1c285e30ea222d44028747072215bc4358523148a1b9c3794805870a178c30f8c768dcf1a6c45887fd116a06ec0e3856f0e5e21ac18d851d145a1ad451e46bb838e02a40b585ed071e1aec3428a428d770d940e380a902d624f418085e9071607140e486bb0dce29143748729146205340978c8f0eaa1bc2373c1cb038e05ac4798a230182121413487690b3624f40dd85230dce21ac40282488dcf071c1c285e30ade291c37387468d770d9435d80a88dcf1c1441346bb8396071c0b588f3090a1da42cd893d0376199c3358a3b0186209c35d8a450dd21ca45188a3f025e145c37346bb8a461aea413c1c7118e0e142f1856f0ad6291c51e86ab0e911aee0e581c711e612143b481bb103220fc22743658396071c054816b11e6231c49e8301038a0d941a5819f03360d1c1a181fb144628c433086e914862914242850d0086284c35d81eb19ce199c3aa885882db0d2c1a381fb0cc22dea054c16d0bda0e3c0548fa889c72ecc3318b7a843f169c10f40a9839205b44e480a91776148c17084e3038e29040e5892b038a2ab40dd8385071e09a42428827030a0c6418e818317222d543ca804312862c22413c1c91392072c49581c5155a067c0cd8347068614345bd8b9d034700e40218ab9161106160d1848504d220741ba81850f5e26543e8819902a9068e13481a286c7))) (q (q (ReplayFast.packedGroup 6 0x6c40d187311156261c16a82e1146a2dd440741a38cce07140e386f9030b197c0fd416d8cce05b40d182df05fa061216fc1cb038a199c0b68169120e00fc0e387690eca21cc56f86430c8a2b2405880891801068e0e581c50cce05b40b4890704b609a454788730cc2072c0e2866702da05a4483826910e600fc0e382610eda191c56486451fb20eb4189862506022024454878b072506160e2866702da05a4189895d0376071c1c285e3030a16fc28b851d0a462b6456b880f0e5229d40fd898712061bd47e786af0e8906160e2866702da05a44ae803f0c4a071c0c282d505c20b6454f880f15321ba40fd819f075a3f647e78809113e3f543a8859f15b21b44451419f807e17a41c285e3102a1ac47b68744830b072c0e2866702da05a4483831312ba17a40dd81c70bda1dcc4c3893b06ea21ec4558fa5132a1a7c55f8185033e068c40e857b0aee028c0ac892515ad068e333816d02d207140e58907062600fc31285bd0cf621cc0d183ad0e620c0432f8661125e2b4a0d1c1cb038a199c0b68169120e00fc0e3864505be1db20cfc1bb02da0c4c49d81850ee621ec3c781cb038a199c0b48907007e18940e380fd010e02243b680a30c8e110c439418583960714333816d02d2241c189803f0c4a071c23f8485014621cc3218647075a1db404388ae82db00fc46c816d030717f430c871682db07244e485cd101e148c3b384e30306072c49581c5155a199c0dd816d177209a42428185033e066c1a383430a1a2dec0d1880482db07145568667038e05b42e6880f0ece138c1b18183039624ac01f86250376071c18c8987064222ac5aa8087189e02c432183ad0afa1cca18cc1c91392173440785230ece0d8c0c181cb125607145568667007e18940dd81c704c2096c5aa8b7b0632191c33083ad175a07ec2be873308fe169c5ee45cd8bd20e2c379803f0bfa236442f44e386c6060c0e5892b039227240e28aad0cce00fc31281bb038e0dc416a82e105b220144078b910dd207ec2d384e30d621ad41d68bb50afa1474399878d1152021c044886b16aa028c24286471771138e0e489c905c2203c16a88050bd225521b1c1c9139217a434d836305aa0b844028955101d0d8e0e5892b06c62d5413081830392272433381bb09c617342e2852305be203c3c58bb706e9138e0e5892b06c62d5404382610392272433385e9038a071c2f688611756138c2e3857b0aee1e540518bb5124b00e47eb44e3839624ac0e489c906c62d5404382610d36060c0e28aad0cce17a40dd82df11be1f4c3c58043128e2c240aa88c30336203c3b3837486c71a6c0c181cb125607244e481c5155a199c01f85e907160c641d687650afa0c841b7826917721bcc323880f175a148c23f8089031e06243e9819d128e0552190c319075a072c49581c5155a00fc1908bb90c8e2eb423f808906c61e3c07e80c10186138a1b1c1cb125600fc18c83ad06422ee43238bad03061f541c943218eca072c49581c91392071455686670bd20e2c0dd83630de6203a18cc03f070a178c31c87450c96236476841838cce00fc1b4836b063a060c18c832116aa2e445de8645177224940e5892b090a07244e485e90f2a14742918bb51f22203a492cb551722072c49581c913920e2c1c7803900863fc458449158e6611fc5ee48ef838e072c47d8a410cce00fc1308269143e191443948d18bb60df442d875e919f190c7e5483788fe022440d872d906e1072395c6670e5a00fc7b3869b0c4a07140e381c9118e21640fd874d038a071c4fe834b0b360e447e5856f11a21caa396c03f1ece1a6c3338625038a071c0b88177118a21640fd86fd0b320cfc4678a0d062a1cb4468c36d113d233e0e481c70e990a3e0e281c70cce00fc7b388c910b207ec503833d12ba1a6c0dd82fb1f9e1ac451782d912762adc1474873838a071c52b816915b5217e451885b8d0e2f4242cc5db06fa1d7c42ac619178d203e333880f17750eb633381c5038e0eb2429c33f0ea1209e0b48a2e901f07140e38fe4900b199c0e281c7173a2a6c0b58a308f0b1d54390472f87be0172324c61b0c922842382c69109ee12c2333c66719691bee2328ed88ccf3f0c64b454b88ca1012221c2690cf50d96134848510e50c162918ac285ff0e742fd42db8c3a01f4218840281530e6c30e85fa807f02a4656803f04460b365898c92810b17b42f1839b072e10f201fc03f070a0e3c589823a807f0b34041803f0152071c16d85e90bb6072c0e488e71222246c477833d0b3602142b88313031a1bd43e7897f10b606ac2a5812b0262126c48c88050eaa141a166c03f015232b40e583850bda178c1c78c35047e089416684431f922452166c1c7015200fc1c78385047e32b461a82250396244448d80850dea23bc189857105b6166c19e83e70a9a217c05ec80f060902160e583850bc61d1c65c86fb124100fe05482db195a072c0e4803f010a328c166800900fa02f461a8c190832326c0768c9e859b101c3108402817b01f403f8c3501d63172042c407195a072c0e38385071e0f9c03c840f1f92326c058802b043608ec056860700f60eec62e80c1042a1fdc1b2807b18ba02f465a807b18ba17a42f68c1907c62c7463c8501124900fe0e281c7015232b416d81cb0bda178c0e480850436088c1128c93186a00a405880ab00ca) (ReplayFast.packedGroup 6 0xe4432381b100860994312827f0e62066c452894702ad0bee0e3856f0ada0e443218a38851f010c132817382e617440d280fe84ff072c0e388f30c4a06ec2e3847f1472191c32181b10722261c4558730834307140e589010cce00fc0e381a11fce098412d876d1516191c552847f0cc209fa0d0c0a3038a071c4fe8571039624040788667127a0b843b3803f0c4a06ec0d081fb043e09fc23f848508f22a945578aa70c8e190c331876d07222a2c18e873106922e7a13fc667014607140e381fb043e16644fe857101e224f42918767007e18940dd83850bc621ac454880907220bfc3a2421f870a178c37a87451f9506be02284830347105c2e841a1814607140e389fd0ae203c4333893d0a461d9c01f81a1038a072c48081bb03462abc32f89510cc22a9c40c8a8b107e031422741a38c4a06ec1b241a1838a199c051893d01e200fc31285c10b2e16545538aab0cbe2abc0e281cb12020b8429185e90bda0d14221887f11021a7c20b8727154503c605186670bd20e2c0e280f102d605c455886f301e2199c051817102d60714558803f0bfa0714465885e81e3028c33385e9071603c439586f2833f14041e3416d8dfa214a078c1c5038e29140bb8a0a8147199c01f85e90716072c0e3816d1192290447d80a304c209a450f88730c8203c440786f310b61bc2078c03f02da028c33381c71482072c47d826910e603c447783ad04c2287c3238a4d0af211fc320863706de0dcc0e28a070392251446486250376148c0cf8157025e067451a886b1152207c517827f0bf5067e0b680a311de0eb40e381cb11f6098450f803f0cce290413488730c8e29342bc847f06d60dcc0e28a070c4a06ec3dd89470ffa218c39885a5034629420b9c199034226040ab40f1838e072c47d8265142e096c5158261143e0e2c1c7803901ea03c4107820d046a095461740a3838a071c0b68a07039225140e588fb1482199c1c5838f014606bc0cc80c1018628ac528866b02e60da4188830f143e28bc0cf880f0a46087c0ab803900863fc450b421f838e05b40d781c5140e072c47d80c11456030c528866b1482199c0fd828f03420cf41b687b882e707140e3866702da028c0d78a07039623ec0608a2b0186294433581fb0ec60a3c0d0819914820cf40e489450376087c16f880f02e6270a16fc52305c2205a10fc28f038e05b40e28a07039623ec0d786670342028c520833d03922514464803f071606ec1c780390086285c10f880f0ece0b84409865b1faa1ecc16f861b0ea20c4c0fd428f838e05b40e28a070cce028c520833d03922514464803f03760e142f1828e835f028c0e3816d1482199c0e28a07067a07244a288c9007e06ec1c285e3035e0a3e37a82fb0e8a1a6c2fe88d103f61d8c147880f0a460b8432d87b319f506be0e3816d1482199c17c81c9038e05b44a280a3039623ec0d78043142e087c40782e10ece29040e28a0700720cf4464803f071606ec1c7865b0f660b7c30d830106271c0c5f0820e860300fc17fc61b0d2e1c8216fc1c9038e05b44a28a17043e203c29183850bc61d1434d8cfa843f07240e385e90e9a230a0d7c0a305be071c0b68a41038a281c19e81cb11f600fc2f4838b037603fc3d781af043e203c3778173102a3d9c5178c0f061e0dd210fc1c7039605b447d82df01fe1ebc0518a41038a281c19e81c9128a00fc2f485db03761d9c170850d06ea04ac097813106220c3c51a8a55143e28bc28386390c9609fc17f41af838e072c0b688fb05be03fc3d38fd50f5e29040e28a07067a07244a28667035e203c286812f0262067451a8a550ea21b5c0fd41af8146071c0b68a41038a281c19e88c9007e06ec0b981af06ea0c441878a1f145e18e4325819f0d9217ea0d7c1c702da29044648667007e07143b48763181e21cc0fd861b0e0618f42fd41738392071c0b6894505aa0b6451a8a2f0dd2067a051c2df038e05b45208667038a281c0b9833d039623ec1d683010b7a15e42ba80a314a60c4c0d781fb0d52087c19080ff06da1e9a190c1c9038e25140e588fb008a00f401d8a4b15ea0c661d58cf8843f05b40e381c5140e072c47d80c314a203045158667035e07ec18982df148200fc3128663043e22cc43941af838e07140b68a07039623ec18c8a51035e03043358a2a835f05b40e3831914a20eb4180857514a607143338579014616f452083150eca0b7c503833d039225140e588fb037629dc51a86e9101e0b843b983750f1e1f8407f81af007201140988a4b14aa0f040d34319838e05b41d683010aea294c0e286670af2028c2de8a41062a1d9416f8a07067a07244a281cb11f606ec0618a77146a1ba440782e10ee61e3c42080ff01fa01140418a4b133e0f9c2264313838e05b452083030ccd0c060e3816d14820eb418a876505be0714503833d039225140e588fb0cce06ec18086f903f6068c52880c30b4a29dc1828a350dd2203a0d1c6f50bb60df40e281c70cce0eb40b68a410df207ec3af88c9007e17a41c581a30cca2f1c3798fea8603071c0b68a41062a1d940e28a07067a07244a28667007e18940dd8731113e22ac7ea898705aa0b8451a880f0dd207ec2d3875085bf071c0b68a41038a281c19e81c9128a072c47d88c90cce00fc31285e90376173c2e3847f090a11e4051887314a2191c31a8643075a)) (q (ReplayFast.packedGroup 6 0x20841d383cb0acb277c6f7453f896a383a29ec82f170e0c52271ce0709c6382a29dc54500ee3dd228ecba3074d14361a08cee89c713dc2564479873e1822217c42f0729113e7ee8fdf088714ac1e1441f823e3b2c093436f8a720dba20ecc6300fa17c4703841788ba10041d6cc6508090e4622e8fa686df101c201436d8302086c059436b8682128a0e1c1c3106d0c160e0830485bf070416f436988ea3e6a1b3c60512a50d961e88b7086c7009c385434b805e1a821a4c06b1659059e3b38166868f1a2c57d40fd84d203f21a2c0191f3d0d0e1728d0c864310a4691431d803e25820d1c5ff034500fe179803e8633180c01784d910010c5634c84b0862716a449b43118c4625b2187c68f1f5d0c063478a8485ff1a643d1403d8c0200f217ec07f14650bee3008d0e856314cc461428f85ea1dc213fc529129d09862ff876a843f0d4c64541fb8d320a220f1c607175d076634c82868377164445d41b18a72137425841af802e0f3c1d341a5891a04320d1c4290f21068630282ab03c503f624280fd0fae110a0c2c5670ba615920bac24d03e905ce0ad879703ba051a0b7c69305920a1207cc68d0d8503c62c18744814709ac12b403f8a5e1bca01ec029046a079201dc1c5038e00fc3128667014600ec0b8817701f207ec0ba803d0b7a17042cb8a0301e2283418a8731114e21ec0e381cb038a23b432f8443141103c60e281c70cce03e40fd80a3007605dc0b8803f02ea00f429f85c10b7a03c40e4893505c2072c47688c50ece18940dd816f0c361c0c32485fb1402192c3b6808b083a20f417e817282df0e142f1816e82eb07140e3817102ee23141c285e30dea0d9c0b7c8590e8900f6333803b05fa07140e3866701e2028c01d8171039205dc49a8523039623b43b3803f0c4a05bc44081750eda0c44130803d0b8e15bc2b68a0d1402190c33d8a08807b22ac31281c50376071c2e88731007a28320bac1c70396071447681bb02ea174423f84851402191c5044175838a071c0ba416f81e2199c051803b02e207140e481c702ee24d417081cb11da1d9c01f81bb02e61db40b781758ade15b4506864f140105be33381c7038a028c01d8177037603c43b38171039623b40e4893505c205cc3b68523007e18940b78a0d0c8a0d945044173862209844c3416f81e2199c051803b02e207140e481c702ee24d41708523039623b43b3803f0c4a06ec18a8731130e22a4134826110d628243b6847f0c8e280207cc0f10cce028c01d8171038a07240e38177126a0b8429181cb11da1d9c01f862503761bf42cc833f01f228342b783150e6222a4455886b130e11fc242826114022824323876c81f300ec19f80a30b321bf4078866702e207140e481c702ee24d417081cb11da1d9c01f81bb01f215b450086430c9e28243b682690622270a07cc03f0cce028c01d817102ee00f419f85990dfa03c40e281c9038e24d4291876703761d3a01ec1c703960714476847f090a28043218a08807703c43b380a30cce00fc0e581c50376071c49e852305c206142fe8f6701f205ac2b88901119623440fd8599035e028c0e281c70cce00fc0c285fd1ece03e40b588cb11a207ec2cc81cb120215c434d80f1127a148c3b381bb007611fc435888f19f500ee051866701f205ac0e281c7007e06142fe8f67119623440fd8599039624040b785710d3603c449e82e10a461d9c552803b007a191c3b6831d010e237a01ec1c5039624040dd8aaf090a068a01dc1c5154a2a8c0e589010a4617a42f68039007a00ec57a81a107ca22241d5884f097a2aa207cc03f030a3d9c33380a3127a072c0e281c711e627f40ba8173008a00f401d8a3701f215b42b5853d14722bd418c8a3c81f3028c33381c5038e27f40e588f3127a00fc0c285fd1ece231c46881fb0696166c34d80f105c2148c3b381bb01f20684447889110d6261c23f84851472290c3238643036106862918cfa81f3071c0e588f30cce028c49e81730086284c0e289fd007e06142fe8f67118e23440fd834b0b3603c429187670376096c07c8a2310321ea40d24173838a071c333803f030a17f47b388c711a207ec05189fd0b36072c479869b01e224f417085230ece18940dd81a103b2290c0b9836b04c2286c3238645147224541c84173838e06ec49e81cb11e607144fe859b03b2290c1a5817308fe09fc4678a3883b309a424281728343199c01f81851ece028c29e853b04ce345a0c2c1c70146199c0d0816b030a290c30580f0834b028c33380f1127a0b8401c8ab9100a04bc15841858396071c0518667034205ac479859b01e224f417085230ece00fc31281c503760bec0c28a13043e1744432886b034a1de441c88a903b2286c13082ff1472190c147839103621bdc40e81fb068e198451141d985f6071c49e82e10a4618941c5838f0c8a0e4440f8a2d03b226740ac42ff8396071c47985e90bda09840458101083e00e4022839f07ca28da147c2fb0c4a071c323864303621cc41c8421f8146199c0d0816b038e072c47980f1127a0b843b3803f038a11fc23c8a391476191c50d865f04c207ec1a5821f04fd061601f8667014605ac17d81cb038e23cc2cd80f1127a0b842918767038a06ec147847f08f228e451d864307220bfc37b818485ff05ac0e381cb11e606ec49e859b05f60a3c23f8a390c86) (q (ReplayFast.packedGroup 6 0x216600d8858920f15241f649038c463b42135cbf317aa08044be81f303ce09ac1aa8d1300a12406689804091f700d46af48f388d6095465b8bee85df1b1435e82ef1291116e311845a882f188420b48ef9736085a46cc5011305234e2f985010db9234600d8db2919f005c1e7803515e922b61e584b3074d10ee03c88ac886b10d421d4827918a209a465c223042923264da8344918f13dc4c148c5881e1e52461c45d1f2522ee27e84691f2522ce01b8782915f0f2c4ef48ad9ee22fe40bf463589fa18d224fc49f07510aee2a2884d106a220c26e82ba915713f4454c4671f251cde2f985f10eaa19ec38c846708ae1cdc1ca48a7907a07d20e1c57b03851ae635c871a8ee7103c57b445b88b615642a98772914b00dc6134817930611ac12a8bef1396228c40b88ac9147260c235825517de272c45680570789227e3e4817e88b7101422d840291230d5412b436f86de0ea21d6c2fd0759223e42688290f190dbe1b784a2911300dc7c74195832a048a404c0371615117e26e880887b313b41ec43ad9976117c1d648818b52157a43fc0770a8a3daa31bc0770c6d219e207886690e70d440da486d880e25d2434cfad0f4e1a0461d486780ee15147e28865896a3132430c225042d217e00c806b04423d7a42dc5b90369216620c80691619214e0348786834b09e40d2484f80b6222c030484180d21e0a41ec2451eb51ece00a87b2906f03a402f482784461fa43fb881f936a3dba40ec7f7042d205e13c8804902b040c055470b80e21c2a09dc2af02a204ea409c28b03a9203e2f88c7290130abc09e480583e207d4172820e8ffb017402d83cb03ee090a1afc35f0c611f5e2a2807706d51eee03b85450af23b7a3dcc97310451ece01a87af9ec227b23d4c26f00a11e9e2f8875518de3eb2358c1af006a2992341c35b0369169e20284010a72101c582449f96f2208a23cc54512be127a217c2c71381107615981f482bb3eec71341198ba61774282410982ba10bc20e85a7004e0464689828b0536042423c41198d6a0a2c1cf85f3078e3e4c25684b11f1232741e584b3099204642d583950396318402d81f703b511e601381f503e607ec0fb826d041e1b0c0288c5318c22bf41e584b303b504262d384f708f2344c01386b105360afc13e87a7045e014427886b50be626fc1b18395086a0424341865701621d1408d86f9095d1e9e01d831315f910ee21d83948c8316ac5df45a78536169c68985f30f5e17cc25a87a91c69169e14d85a70f4e344c14585f30c821ebe71687a9858e33647dd82890eba0c2a320c7a91086128426e83c70796076c0fb81f3058e19023d4c01d0fca20840ea860f074d1e9e68985f31c060b1c0fa828919b23eec1ae832306151e8e3f487958efa20cc4e28c328f1b2cac1d3477380fa10941ca845108011dc62bc88288ed7101420085a910d9116e22d84248127009c29585270242024c02e442f82ba10bc703475b85de1bca3a6c22300ea3d7a399c2ed0a563f72217c42f1c4e1cc614d8fbb058e07ec0fa825306151cae1e781f903b51ca60e381cb01551c9e0c0817c8e170b1c11189c0885f10bc14585a71bfa38947108e1f0c72210c25185451be518e600e86388d6317cc162828903e607d40b986b083df0b1c0f747038e4a1bfa2b5c19302410d7e43487e682bb17d42f9841d06be12cc2a0847902ba009c2b5865b095a169c35a84af024e003c2788ce3013602641ca86f98be2115c33e866d0e0e195a2b5c56b0be6173c71a456b8be612d42b546f7832602ca15dc9e11891057623c8541096617cc01381270a7e064c0c8828f0b4e10bc25684af0b5205742958563072a0aec285442f9c4a12d47104425884a10ba374c45b19b91b0e1a686a08d6b17cc35a41778d8605dc4fc8171153105de0bb88268d8728b45c8816b15290f661ec83c68d6b139c67284ac82bb056c0ae814303e607d4358c26d041d0aee2f985f10cfa1d545c4866f0db6093415d46a785722f6c0f946a1869e07d234fc7550e3119ee2f985f10cda18f438c46678b5e403a330c5f30be219b431e871a8cbf17c433f824d0ce118d62fa85f30be217543ad83918dc22dd436c435f8722107431a802706be13c4273864908f2196c1ca85f303b20a141a682b30be2115c33e864f0cda0934408830700a1196e01384c90326049a327c4570cfa32da324c1c9038e047a1afc5f3095a3e4c7c484b1099233942d5835f072a072408f464590520ea2305c24503dd08de2c18740845f08dc11780508723107431a83910be615ae2e78e2c87230e44305801d0be6173c2e6856b07960e9c4128f7d0c83128c71485451bf115ae1e383c50b62141c292856a8723182c00e83908c731f94410886703aa0e9c30b86a68c6b10742f986348c6f15141f646358b9e389a305c5f31c06173e16382848b9b0b1414245c787ae0f122e0c8331891169e03e85f51181169617b81d88afb15e44268882883b1074708457980ee1e1a2bac545189115be0a8853e8ad714ac29fc027024914762fa88d289c7156c1888a91080910762f9841d08f237ec29f851d0966138a2b3c57f0729147629f801d1c12381c70584f70a3a208c41780791f2611241f78539062914fe29f801d1c12381c2b3851d104a3df42fa85f10946150c1e38e13061e0c042998b748acf007426e84a11086) (ReplayFast.packedGroup 6 0x17468c812903f23082534c21b071e0e1411c85c1047617f4004806500f61cbc4f385e9039607142f681c9029229a43d584fb07be017468c8add825207e46144a69838a07240a381490bd2176c1c581cb0bda0e3c58d82c90416140c02d83e519b6325c4ef8cde93cf332c6308a69198e12d44f38b1b197929a60e381c9024207140e484b30c92279c0a3814904fa129c01d49e78396072463d86b11012306c4148c1300b91cbe1c7863b001217041c581cb0392005c00e8c1b00b6082c7dd8ccc8c9b13dc66645c1814e0e3c1c282390436072c0e48cbf19da01e4326800900f618ec63381d100760bdc10b87ef0fca170400a8649183e0a2c4f3805a8b832b740eb41d199da01e465f85db0bc6157c34a81d113a6334c01b8b1b18fd074629c8c9b19da32fc2f481cb038e17b40e48015183e017402d864902420f7c0fb828b14d207447c987e908921702326c1cb038e25c231dc5db0bc6158c07e40a7871e0e1411c823b117e10e466988bf071e0e1411d8239087232fc31d864d014e15743978c1f002a2c6c570472f8bd2072c2f681c909761cba574c20b00b52b9e00a878314fa00cc62c4ae1917e086c2038385071e08ec11c843918fe33b401a80790f0e1e0c41a87f715c12b9601b8c7c80c700740e581c915ea001c1e587e517e2018a56ec28b0c911a7e347869e95b307e465e4ad78066307247ac39b0bb6178c5f089030d32158246ec01b15e922fe04288be91b7072c0e4805c917f0e3c1c28647962608e207ec8f50075027603a807118b9021607e809d046a021445f40fd813a029c07e8385071e08ec2188ad681fb0e7c10d84070bda178c1f3843d087e189411a863b0c9a191c053809d15b23eac07e8cc0919b072c0e288b881fb3eac04181cb038a2b743fe80fd1173095406f40fd8bda0e7c2f483e107ce176c0e581c508de346446688b911ba236c06180fc95c33dc410b8adf8a720bdc01d4add8bf60f9c2aec5db070a178c1be86970d32157456dc30b00752b662f185ed073e0f9c21f843d0c8e18ec11a840706fa2b640518671089232f410d801d17ae20ac3f2882103a6183c1d24ad98bc617b41cf83e7087e02740e581c501c2101c2f685e3073e0f9c21f809d04361124580824515c92b5e7d58cfe8ffb072c0e487fc929b212c419894c95a713444f78af90729134626884d507292b263498284958709cc1064abf86a60c2a55bc68d16ed2ad62ef83e286b705d40fa835b00a12ace208849e95630c5452c85250b62142a557c2c702e92ab63a187490aa2162452c46f18de22524555c52f09592aa612681f104f632da3a3c743193226343a34aa78cde119c3af4aa58a5614c42564aa38a521d6a2e7c6930b9d2a862938f52953f09e40884a9b8de621543424a998a4a16241ca4a9580fa158a548c3570296403a42ec30712d515361f4856d103621742a647a986aa1ea2547c1f1059d2a2e30381e494831a341508a40950b01f4079498d898e28fa37bc2e71319109603e8729072a109437b4a7b8e6a186c7b3871b0b5a15fc2af4a77856e0a5414242cb84a60b2a53ac11f024a162c0cb4a6d8d1a0a1a4c6c52b13192586037896094c700c46544a5b9e063ba420c8dbe926f24dc7888e950a923c0249bc9370a8e150c7494937926e3a7252cc699095d0fc62c083f10ac5295e2c0856294ab066472c414f89f60b240a74a538d260b1c3704a5183f63ed40ec49a193421582526c5090a0e149c1e24a4b83f60a2434b818490b7037c42d80e2948f1a641424a458be60a122c8c591032d290e0cc8e4894830d9c1434a3f8d1612ba51ec35504e20142507c467141d28ee32a8651066616243a24a3986022554187469f8c3e1a7a51bc57f0a4a16a41ca4a339466200251ac06d08220fb2519c3bf179612ba518c547113d28be03e8d9c86df12d41b745a788ca169a4f2c02913c9024e292809292070e6c48144e38c46138a516c6910b9d0c8630e832081db00940764a2b803e298a221c535088528965f68974944701fc2a549a987323d72479c8f3139626a450fc27b16f9286e0268804942f1a2430d85fd0975284e39a8718942311741e24a0d879e07e45fb408f808e023a504c2fd1411282e76085fd1d85282603f84168afb13742be4a0780fa105a502c39901e50e1e1cd838693fb008c0f3436f909a20a41b749fb9f2e3b624c9c39b13250eb603f83ac93f31cd480349f5803a33224e4c223139127960f381e903fe33424e6c2db1ba127262078be4938b188438e48538036214a077c07501dd270e3498386937f12d449949b584f2043a4d4c46b13062fbc12a88a3078a149c32783e4933f0a8417d499d848a24ba4cac03700e61e0a4c3c07117f9260601b807312a5203630d880c92fb1cd436249738bb617a42838c9c8dbf066436f496d80d6361a4b3c5e30ac1258e00b89cc92c306640bf495f8a8a2bc431b493392663e9a447c4b5111d25762088af692a7150c4a8c78706c220d44f2494f882208845f2478d896a1e32457c8af1275250e3c482ba927b00cc6b4493b896a331443249378a8a3c2249ac3cb181124ce2a1844915e50d7e1af81d2925f01d4499492580de00dc0cc89250efd209e03c882692571c8c37f489f80de00dc0cc889f0efd210600d8840924b1edc09e46658dc219947c94915802e1ac2135cb1504d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e746444ad7817e172c1108c30943b02fc1148c890c06221c641839b0e2d283605f8c8c8ffb02fc0198ae915ae305c3fe8c7e924f088410a48b9817e221c64181cb038a01fc45c80bf18f9172e05f88871906072c0e385cb00fa31fc57d8c7b003a24c460b8c8105fa31640198a0d124e2bd2506c0bf00de31e2498c01f15fe1eaa443c0bf045232240e581c707ce04a444389310162002c30f86890bda178c2fd89ad0bfa10f2005c00d00161ca2498c0bf18fa283444383e7025202fc1148c89038a17b42f1861f126226b421f8a7e92d3186c1cb8fcc926325a4506888707ce04a405f82291912072c0e281c70bda178c30f8255135a039421f8449143a31e40b4893092d3283444383e7025202fc1148c89039607142f685e318b2187c4d6843f12d1283605f8c31110e0f9c0948229191217b42f18221044a31ec64386050c361cd432c89ad087d221e1f3863a8a8317f45e84229817e221c6188541004e283403e863b0396071c09480b10bda178c63c8c83080e072409084b312be3214501843d0c3631fc2ae800d051617ec3008c7b045207dc0fc805b182d283605f81cb038e02143948ae518fd221e05f8ae11906283462c854105162c0403681cb038a006411081d70fd21f9c4198f59042e085417b82450076221c0724ae1817e28343cd8c58949f3d645e64a0d941a150414580bf149e31fc5708b01962631ea56bc0bf00662b5a570c0bf0396072442f8033182e008402d805d158b07dc1e581da949f150414580bf15d22c4c42f8c7a941b02fc2598a0d190a12d463f802f15f9283625980bf038e0724501812118fe00440168021017e305c0198c7b00ce001c18b8a0c921700647af45418a8200b4324454195c2150452780bf18fe2b146188419190e101c5808c590d3617a41c581cb038e0e142f1838f039231ec09184db160a192400480210622305c3a280eb041e3e8c493890a960b2b141c2838f0471293e20380bf18fe072c0e38c830822103c6188c8701620bec0534541817e2c0462c854115c231fc5628c310036019c32483a9004220a45278c16960315045708b01017e31fc0e581c50c9200240708449160a10442328c82960b006c05f83a9104620bc64082fd190601b41f54b01817e2b146184aff917e1ca257dc02901092bc617e8c8295d302fc0e581c90066305c0768c8095cb172c0944ae1805e192256bcb3515c92b160138648953b17a42f18ff493cf02fc64d8c67113e31fa493c0bf182e0f3c63f489580da2252491c0bf190229f45898cc091ef176c2f1839b073a157a47acae100911b9e04185e90bda00ac37348f1803a280c60f47ab8396071c00f80ac817f1eac05f81c5001200ec0e488f5028d1eae58d88f10f5604a447b8729187923de49188f7163623c461e85e90bda00ac1f08af10171248e58d88f10732003c0138c3c91ef2c6c47888f70732248a47bc1c9038a052447b8b1b11e217a42ed8503073a248e007801f187923c62f485db038a07244788149163623dc491892713ce140c1ce80f2924f2c6c49181c916260e2c0e5838f00122ba2491cc1d124609143d58083124e2c4c05f803b05ee32f41108219144f1fbc3f289e8924707140e488f1028e02fc01d81cb01be002447ac27d0c9123c658988f116361eac0418927017e00ec17b8cbd0442085c3f787e5183a08844f448f191e22c4c1c581cb071e0724012805b1636082a478c08316261eac09480bf00760bdc2f685e3071e0df421f8b1b04ae318c060844919a6336c2088cbd044224c23d5c0bf007607140e4814704fa1eac00486488f5702fc01d837d16360e141858623080a117466a40bf8396071457d80bf0f5607140e48a9d11e200844788b1b002226c429c8cdf18c62b5c1b048f195f60e6c45e838f15f60e144788239047e180430e88f491e30e3c1be8b1b04ae2bec1cd8c63187a23c41fd800e91e30e6c06083f7001d03060e581c5038e23c449180c11666021c51340c1818203145624afb8bb6178c2af87ab838a053c3d58d0495f300740ea40858396071c394808501592bce0e581c7016202b403e80a6817f01fc05f490b83f2242a56ec1290161280e0e381c9099a2bfa1dac3b5095d245e30d8bc6921b326c2a28cec91ef07140e48adc91e3072c0e288f7122e23c404688ff01962432478c1cb038a071c47880cb11d9245e0e281c70116030c04489f691ef23dc0448a0291ef072c0e38917011a23da578cd1919d52b863cc877695bb0b240a34a29880e2f92501c1c5038e28a40608a0282532c4c0944a698d2a08ea4b9c63b073225ca50ac61917c1279e0e581c508d603824b9c6970477186c5f04129870a0e3c11d80a7072e17fc4f340a7814e0e3c1c282390476072c0e3812912e602b400689e78c76186c2ae85fa92e70e3c1c28027047104a6053838f070a08e40e581c712e200240e381c902521cbe25981208c9700cc109cf6113d104a600481cb0392086c2e0838f070a08ec11c85fd00ca01ec39789e70252017431d864b0bb6178c5348ae1042625cc2af869e84270f1c0e581c900ba0e3c1c2863b0476192c2f985f10436084c27b8add079e3072094c5e9039617b40e483cb07ca2854094421383960e3c0e4805d078a201422482450cd61c6c38c82f70a72084c7c687f71906258c6114ae18bd2072c2f681c907be) (ReplayFast.packedGroup 6 0x3e1c00387e5033230041f3838b070a0e3c1be85390ab60b34443889f17161a5c17b82f912d60a2414582af0e9a07547af8925026e0b7410884df09c2029406681c316190b3661a807500c600dc3bb8a971f0e001c3f281990a72227c34b82f712d60a2414582af03aa3d7c09b82110086033205cc069014e188c03e80850f5610042f485ed07ca02e422e8d1880d3072c0e38069059a2b7461a42cd80d20b3403181290152204c358812d0f0e1dec41a8f5919463dc429c803b05ee085c58982211925204e034841119450b360368ca2815302a416646b1838e07244a081cb0392262404388e885a706640bc8adf110d02a60e581c5038e02a45008087120902a60e581c5038e023404588ec80d302a435880a7025201a440e896510a620d40e281c71026104451a85390a8a0b4c1338221198d204e0e381c91a16330c42c893f10bd01a605486b110a620d403481c70392228c091828b1626217c6618813199612d46638a59198614e451a48a381521ac403480a70bd2178c25984db10b20e7434a88a3119b08844e948a3961a1044661823b1a15204e2088b0c8d6302a403180a7017e17a42ed838b0396071c1c78813025224a4058877b188a3d6410c824516261ac40408c2f113e14e42a28c3d1f76311c18a81f10a16281410746b1925231143c3882913ee14e42a28c4714b212cc1d383cb00c6072c0e486b11a36304240ec5fd13f1204e05482f7007626c400387e50f0e20d405385db0bc6157c47b85390716072c0e38385071e0df409480b1188a3dc40ec840f0516312c61e8813182229a47ff81f903a9204e145838b03960e141c7837d03922c547ff81d503ee008402d40a9814e018c2ed838b0396071c1c285e3071e0df40e48035102604a4058881d01520bdc01d855f114630f46088b151ffe0764145802115fa016c02e84b31589228e17b81c5038e104418f8695007623dc03180350442089446688a3183608ec61248cd8d2a32f411d8ce091472c544518cc0903b072c0e381290162018c01a81c9188a308c66d8b1519860884166812d103902a60e581c7025202c400288cd187a335420880a90442089465e897319c1233640988cd1026018c01a8a95162a23cc6104a958396071c09480b100c600d40028a951822306c208822101512a5600488130396072402e88f31a0d204e0318037006a072c0e48c63182a31ac58a8c61152a002402d805d03ee0f2c56b8c2f082230cc41486490fd6204a56bc00915e52a560318037006a30545028c6894ff00d401b8c14949f00744b34a1d818230ba485c28b12151d162a4889e8b970e141be85ca818301fc65540a78396071c3a280c1187e02c405381288183030431d481d903a239a4fbc1cb038a1e1c5fe8835048a0fbc22480e4859b072c0e281c714fe27dc04488fe8197032c5fe40c180c61d14166879b18ce00dc506806b17fa0914060845d19d5283600c8971962632fa3a2c7450c7502a603181c50392085c4c48a7f01521fda491c06b04422c441a2481d838e072449c808913111d1640e801b00d60b340318745141a0b3440e879b0e8a25c422e892292e3287431085db0bc60ff44b88560943b01ac00d8063141b00dc5fe4745848a1e6c40e801b059a0e141be8745018225c42e5c30b0b9525c61c2837d061607ec63182c718e103060358063006e25c40604745859a2074035801b00c6188422e8923006e25c41cd83850bc61e0c3fb8217044208946608d030c02285432c868d0e89248e3cd8c68903b0b3450e8a0d103a30bc62182fd0c7523be22482451f19207603185db0396071c2f180b101fa2a5410d8129136224c440e82fd11de305240ec5db01fa178c54a893113623084491881c943b176c0e581c70bc6004400e896701fa2a540564a0d80c600dc03882cd0396071c31d87fd016225c610d8b988ffb01c403180370f061fdc10b87fd1896088c4b3cb1318711ff630e87fd08ba310a3fec06307fa14e444f8c348fcf008409042cd85ee00ec3fe85db0bc62a542b188b900fe0fec17b85cb03b20a2c03182cd0606315463a80371626217c4b342cd851630d462e82cd00360e141c781cd044208e40eb80c10fce091452747fd85ee172c0ec828b03f60e7401d85db0bc6158c0538b1312ce1ff407982c7196a018c1818971006a30b24b8c30310be31524b3cccf0606324a478c01511e122e664d830319f1221e01b819917291ff664b830319cd1b9e68c86e68b9700ec2ed896684531e1c1b740a9825a1e0a053c1cb038e01f44b84063815202fc1148c8900c6101c05386030252320c0e581c70b95029e05f80a91906018c20381cb038e31fc208840f1862321c0588235014d172e0588c31082a321c4fc863a815302a42e580bf0452322438bc603070d172e05f82290d1a3222054c0bf0452322434680bf045232242e58c3100c631fc20c8c870bfa02a22e5c5cb00c6101c05f81cb038e01f469087ab016231ec60b821b19020bf457387e913d1172e05f8c79190201bc03b8af118b1018e05f85cb165202fc4438c830c4202fc2e58c31110e320c1cd8229191217b42f188b918b2287463f8ad7137a305c50680630ffa3204004845d0802111c2fe8716941b02fc4438c83073608a46448c7b0c0a1c745064ad7817e2b5c63d80bf110e320c1cd85cb1862089464380bf0452)) (q (ReplayFast.packedGroup 6 0x82403180a7013a04d40998fbe814f2b6460e409d80c607140e48979025e29ca047c0690bb602fc2f480850a0e3e4c0e4800b039603b41c788050cd60f1c2e58697072e0e142f1861f097626b42ff83b10e92003c38c83fb0abd0216501800a80d3002c501808500160e5c05f85e90bb617b4047862314de1d544d685ff00d2203a047c0850bb6178c2af800b072e0e142f18a6f0d3e180c2ff8748811b150c1f64085870a0df456d800b0bb6178c501856080d328e422e85048017002c04782fd014e0f2c09488db01a2018c0468069080e0274467800b010a10c4608801b059a2c32094c063011a01a4203809d119e002c0428431011e0bf40e381c90022008460880d1161a12cc016812318360a2c42f40a782520084053412980c602340348407013a233c00580850862023c17e8c1101a22372053c1c9071e002c03480850862023c17e884f03ee02342038063014e000401b83a518c630bc4148b150fd60d1463040a7801601a40428431013a02342038af5003a006c0e18c38810b023400585e30bda01a422385e9117e176c042408f801601a404688bf0bda178c047844700fa24c43738728811f023c0348063013a023420380a7162a3352047c09d011e3302053c8cf1841023e031800b00d210c405381f7011a310c00d84070442297c6108035163e2bd43cf808e814f0234621806300d2101c0e581c9068a08843f4824312c60f2c68d8c20813b01d40058c9f05fa0272042c0270849002e2f185ed00d210fc04688bf0c761574053800b087a021400e80170476306a042c0a70bc617b4034843f011a009c042807b01a207240e381210966019407ec4071619034653f8062814f17b42f481cb0bc601a421f801f0392023402e83df00b607dc1e58407038e2c4c324812105160a8c2598a9d03b6330c1d1864d0a7a208a046c5e9039617b40e480a70a7203f409480d1002202344868cf1062a2c4c65f88f100ba0f7c27b8cf6811b03f409480d1011a283461f408d81fa04a404680d0825301d464d40fd80d2018c2f685e3006a00dc6698ceb183e319c58a82fd0b8210fc00f807b0e5103460688449014e14e401d82f700d217b42f18c9b0ef63d6407e843f19da10f4094890d0a92002c6788cf90d2a186c2fd863f107a19c207ec0d10892029c29c803b070a0df41858623080a002403e8c3f162632fc11080fc81a32c4c2f185ed00d2034421f84470c3a029c29c8a2318ce32fc068877b1f6e001c3f28c3f00c60e140e48c9b026e0664067808701d6307c01081d7051629d207ecc3f070a07244858a7481a30344676877b1eb2029c29c803b05ee2dfc03e80fc81a301a42038a48814f04b461f80a718ce01ec068812901fb009c39440d1825a30fc0538c6700f6034407e86230a9503f607e80d1814e319c0968c3f00f601a40e581c513fd029e06880a719e202dc0b58063006e0344034840719da01cc7ba40d1833a319c0688c9a833b00440968c3f00f61ca44c9812881a300440018001014e33c4034840700c617a40e581c70bda07240cc819d024233b431d8f71087620b417b8f870076129c5898cbf03a223c4108805d01a227841ef419d814e33c4008812d187e01f40cdc39d001d04b6506812c82d7279c17b88b90ab600ea096c12d014e33c42f185ed00d2020c21f84470c3a156c01d82f71446279a096c5e30bda01a4041843f11721e6c4f340a98d32133c15186c4814f029c054808309361cbc57e40a980d2029c20380a918ce00840168c1f197e08844de40a98bc617b403480a7010610fc17e8cea814f30fc013849b0bd2071c2f181c90c92048415184da811b01f4008806908622c4c5e2406980c6072c0e38069011a326c053821b0152319c0378037025a30fc03e80ad1a421eac0088cbf0426307a096c0a7070a0e3c04186468153030404640a780d2023464d8063015206640608c66811b01a403181cb038e072409480b1015230fc053812d0d6211f4044808d11cd029e0b5853900d2072c0e380a705a6319c09480b1187e28340318c9b0152066c0ce8ced00ee301c0e289f71f161e0c17b82f902d220d43fb8a4b08fa3dc41f78131082a102c209844919e6039440e8245042a0874045830511f209fc47e416b80d2072c0e382d318ce04a40588c3f141a02a46768c9b00ee018c01d82f7062205ac23e812d0f061fdc10b822112e111f60e581c703921ac449c808b11c90c4601d82f700c6072c0e381c913ee04b43588945011223aa169c0691936018c0cc8129015301a40e581c7016202a461f413780c600dc3bf87c905a502e61ce8a6880d301a400e801b002e02e409b8c391822070e58a8c3c826f072c0e38adc817301a400d80110396071c23e8a4e80d301a409b838f070a02e40418063038606640548239047e180448180a6838704dc05c80a700d2070c188876f001212cc0338063006e1e1c41481cb03920e9c1e5805d0c51070e05380690172020c31181c70392070c004874c8387347420041378172020c0538069038e072409b800900fe070c3a6c1210e5f17a41c285e30392136c1518a74859b071c0e4872e8387188c05f855b07fa070c2ad845d1f762ac20e1c45d1c0d04de03480a70c46100422e8069018231a205cc0a700d202e450e81c3026e259a0e1c03b05ee1ff209bcc3500ea018c01b8777152e) (ReplayFast.packedGroup 6 0x1f4c7ea897f128e04c453c85b51fb62d1c095851702ad04c62c9833306520cbc59e833d035604c43a68b46830f099409a832f0666235402a8383030e043a0bbc593167a16d42d48a7902ee069e19e81ac830f01ec2c98333065e0cd41c08123004e02cc0d388bb08d21bbc5a18f93169a061c2da8a7880ab0e0c02a8111021e0b660138f5c84cb0cd4199832f14320ca459e8381061a0e0c2ee858d0b121cfc2c18b4902e2062c3ea878f04ca048c02a88790221099650c8b410162243c044847f02462cf450c8b4902e22d141328fdf024e00bc1f08da905b213e4255426580720164080826515d511de199832f038a061c5a18329167a0cf419a8a1902d223541c185690b8a15dc2bd8571168a2d045a485ab06ce04d45a385310a5a261459f813105c206ac3ef89470cd200e4022890f0222027c3ff41c586660cbc19a8a190bae179423b857b0ae22d045a481c509222cfc3088b4a88ef0ccc194832f167a0cd450c8169061a1ab423885df167a0cf40b48767037e06b423b8fa51036147c28a8b3f168e070c24b8b430186243a23bc4e51679061e1998329065e2cf419e8335143205a43b381bf061a0e0c23b8b47030e185c3e78fa51faa25fc0d680b70186243c08780390e9a2d1428d86d51036261423a8055167d1d361998329065e2cf419e836707161cde5a485b3169e1ca637e8750830f0cbc1998477168e0cd450c8577030e14945a24617865e0ccc1948b3d066a2864272c169061a062a23bc33306520cbc59e833d066a28640b48767037e0e0c28a861712fe139440c847708e61ca237dc6fb168113961c1832f06660cd450c8329167a05a419e86170fbe215c28a8577168a061c2988985026213920c3c333065e0cd450c8571169215a40c381348c2f06b40d580b7018604c44878985021e014c02a8aeb0c2e2cfa0c3c33306520cbc59e833d066a28640b4830d070616b45a78753116222d47d287e1035a02dc061890f021a020c0c346ef8d5e1bba397c16902e229e45a485af036d1ca65a0871996961bee3218b828dcf11ec40d8fa5031a020c044810d121d097612e8d9d044a3a2a17ac2f50a6e3f72027c04f1fbd1b8e2c386b1891e04d2350c57f0cd7129c2b044858d9a252207fc48501fd19a609881568ca71a4427984b08c9b0c8c1a780508c9307a40f382810d420822323c69317a119061aa83a286b7344c162829b06b6051a31dc3bf0ff6203a314c4bf0269189e2468a9e8bdf005c00d8d288bdb1c0410c874b048a1eb22f5c5b30cd917a624c866c8bcf129c36245e39cc20f3c69d45db8b6216cc33a45098b6a051c28445d98a5a12b22e5c4570269170611080190ee9168654881b684ef09dc33845678fee1f2c0be454d84e6194a1b8c2211b850b666d084b51b49097611082231b4d073e2cb84730a99070612e81ce8367143c2f2856705b200e40d98b6b0b961da40878111010606242d0859d1506036c5b441b38072143c2f281c10b2a0dc40d985d101061f6408883c90fba24421b8c1510ed22dbc297812285b3143c0e085c10b2a0b642e8876906e22d5c0b8811685b31f643bc83c902b20b6459e45c18a1e17540e08b5516922d6c5b582d90ed2045c0ac81690f7e1de43b6878f06d206dc5b480b701b6246c07fc26901fd159e28781c10ece0b842b38159128e218c2ca8b5b0c222daa2b3c7670dc6137428785d50bca00e42b38083031206cc2d0859d1506172c5b480db021d159e0e080390222159c2e085cb0ae216542ec876710363e940b3812b0262062c0da876c8bb32d7c022891e8b972d6c022891a8b8317045ae84851225170602284811239159e5ac80451231157601784cd0761152e41487eb10463d640328221119114f62a1894e8a0701e40358dbe89c716bc2da831489a3056c0a4447d86061fe222dc203040a014221ec68f0c3e1e1221ac4ad0c8212c2218c68b09960ec2212c7f3042d0876016821c882f0e041758a748827149428143b1876212b2205c489092a3eb2202c289050a1b0c191805087f717cc05084f90251002e0058a408763002c51943a3801624021cac00b0f510e3e00584d08717002c54c4385801628f21bec00b15a50d9e0058a3686b7002c1ad4365801627921a5c00b08690c4e00587368623002c22d43058016138a17ec00b140d0b4e0058416845f002c11742cd80163192146c00b19a108ce00582328487002c684422d80162f2a10ec00b06cd084e0058ce88413002c59c41d180160d92020c00b0081072e005834a8393002c33441c78016189a0e2c00b0bdd070e00585ea833b002c146416b8016179a09bc00b0bb104d6005839480a3002c028412f951a12d424f412d951a12d47e3412980163e4c2d58f89095a1ad42b340d1801610a43fd8009082d032e2a1831a817f0b247de40a780fe1bea04ec22d04f62a2a047c607107502163c3883501960fba034c8091069018e2ff8800807700944c9400b801601a4682400b80160e5c2ed85e300c6181c04785fb010a00ec05388e107ea0272053c0690016018c042803b017e181c1cb808f0bf6176c2f183131f260fe404ecb250ac50216031800b0c0e0df41c28084811f1a5c34c85ca810b2c9418540638bb602fc2f48069010a141c0e4800b039603b41c5838f06fa023c1678209013a029c03181c503921ef204ec38f0716))) (q (q (ReplayFast.packedGroup 6 0x121c5a18597091e2cfc19a8a190ae21da423881bf06522cf41c087cf1f4a3f5440d851f169a121406e404586660ca41978b3d066a286402a8b4902e215c40218471061a0ddc5a080bd0b2a165c2cd8b47168629e42468489121e2cfc0448269031a256c3ea80b70f1e22840808045130902f6199832f06522cf419a8a1900aa2d243b480430bae11c41bb80bd169a071453c8571037e0f247d2881b0a2a148c5a38985028206d202ac76900860ccc19780bd169a030c37a8707169e036c5a080f50b462d0c244805481eb0ccc194832f167a0cfc021833514320c343a8857b08e206fc45888b51f4a21ac1c9851f121e125c59f40c386660cbc05e8b4d0086030c06dc48f00a9030e199832f017a010c2eb85df066a28645a0857b01861adc3358333065e2d3402185d70bbe23541bb8b4701b62d3c3af871d0c42158a06dc5150ed2010c238833506660cbc50c81bf065203d459e40c3866a0ccc1978a19168202f45a687690cee010c2eb85df06522cf41c0830d07060ddc3a080db0ebe2d3c3098aeb018628642bd85e508e2177c30085ff041e136c01084a7023e2d1c02985150b3e243c044818881b718945a0857b169a19dc2f285d708e2177c30c8a3b0be618042ff84db094e1b7406d818b0e5e03045df40db8faa21ec309879315d63d5459840bd808617941c080bc8187186432a40a5890e2d0a021c32f06660cd450c8381008615dc5a280a5169a14bc05e40a586660cbc19a8a19008615c45a48577168a15ec5a085bd0ad20e0c23b8a790b5e04d4296871900ab184459f404386660cbc1c08043167e01540618b4b014a04d439f86f302090296199832f01b62d3c0218b3f01862d2c2408055066a28641948b3d11aa0e04186838306ee177428780f70a5214dc5a3898503661c1c3af86c90d9e1bac59d874105aa28540528bef0416185457540f786660cbc0218b3f018604145a540db80aa036c09a8333065e010c59f80c31696120407b833514320ca459e830d07060ddc07f81058c222d3207fc50f037e14a429b8b47130a167c43185d10312251c3ec8083031605a453c81b50256054c01c80450222243a06dc0f706660cbc0218b3f066a28641948b3d061a0e0c2c685890b062d045a28b490a32036a07ac33f0b3e263a06cc7d90791030e02a8333065e0e0c0618b4f0cba1a14199832f11aa0ddc39c863d1f321d7a061c333065e0e0c06180d91681030e02a80f5026a0ccc19783350186167c5a3838b0a56048a061c333065e010c59f847b06522cf419f80c3169a147c07b8335143206fc4c740db88f606fc0b886fd039e16643738b430ba202dc3ec8291034e063453c808901b6243a07ac33306520cbc59e833f00862cfc0618b4d0a3e03dc19a8a19037e16342c18b41169211ec37e85990e9d030e07b8333065e010c59f8335143206fc46a83810706030c34280f50e7a190c5a786f3051e1bb45a0850f0a5226145e886cb08f62d1c59d859f05aa04cc08240f7865e0ccc46a87690ec61d9c5a58b4f169a03d61c180c307021a1430c873d0bf61b2437640c38c7a1a1205ec6af0de50156197833306522cf419a8a19026217542c985d300862cfc0df830d00aa243c05e8a79067a030c45b80f501ee174423a80fe81ef0cbc1998329167a0cd450c81310baa174c3b18b4f033a16cc1e18ca081eb164c1998329065e2cf42898b470b521cda061c30d07061f64148818d034e020c05b810c817b04c40df85af0b7616e42da8b49169e2d0c5a386fd0ec60cfc05e836880ab0c3419a8333065e28641948b3d0262010c59f818b09062cf450c85d50b26174c0df87cf0fb203dc7ea80f514f2030c5a1819d0b622d3c5a387630a261742021c33506660cbc50c8329167a0c341328055121e010c09a8131021e062a08bc9850d5e0a3a087cb3d026a164c3e78fd501ee03d453c833d018603fe5a1819d0b562d3c3948b4881eb164c07a40f78f9e25fc7ea8b3d143204c42c981a714f203d62d785bb169203760b68b4e80870cbc1998055121e0cd450c8329167a0c341c183770baa143c29985270a6a2d345a3898505c2029405b804311be056404487bf16821e3c07f8b4b01b3190c34240a58e5e062c3e9894702aa0ef409581b914f1010e19783330a6a26142998b4d05c21d9c2938b47066a286428785d5037e0ca459e830d06ee02dc021808901ea03dc5a080a503160f240b48b4914f206d409581670b3a167c5a18b4f0e0e0fc2052c7d30f163e944a3837510360ef419d859d14f22cc406e8b42808714d44c2804315d600e42998b4d05c2149c5a3850f031e1f3c3e98803128e05540998b3b15722cc419d825b0491015619a8333065e28640df8329167a2354186838306ee01544c280a50baa143c2998527169a2d1c3b382e1022e00e4088810f0106063c3e9878b0fb2251c1de8a7901b2036c5988b43038216745a585d108e61bea08bc2e10ece045c46f816901061cbc53c811101b206d402b8b3102562bac19d825905bd0296197833311aa01544c28265066a0ca41868383026a02944458111016e00e402b8aeb05ba2cf450c8131022e062c28b87cf168e25fc0bb413182d205c453c85af169102961328135065e0ccc46a8055130a020c0c3803900ae040c57582dd06660cbc1868335143202945a28329167a0ddc397818d0f9e) (ReplayFast.packedGroup 6 0x163458b80f5133505360db814c8a4307d4105451f8ac20ff228dc00900b914662308c728a2f09ec10545159d8607e46b245139702395a288c70f1931120e34c82c509060a12287c62307f913962108134897b1a242fe897c896f2ec414f81ab129509fe1ce830110aa2f4413f830e89571cf435e8d110d811266344861b14250d9e1fe83671f251216523848387fe07ea240c4cb147d11fe2288abc84ff17d42f985f104fe2aac5ba43ff86461b0c0ba83fe88ef0a6c42e447580fe0c12239c4b1095e11c627884c5026911a62078c0b07d911360178607053e06ac14243ff9a2601421f9c68b0e1e179a1f8c67d038d091e2f984ad09e212bc35a82470a9e0f4409a43e1855e24921e4c5f30dba1acc14243b58c06132c34583b7076a2002082c02f0f2e056c11b81050a12340440043bd932e0b1414f86488743119c2e54169961e05a41e2439380120b4a1bac787111d0dce151816e86d3162c26d435d952e04e21adc2a3017509c630f8fad0cea09c4448433f853e1a4c19e800f050a17d40d5433d853e2e4a16ec29f02dd08ae16e831104550cce28088c284570b74008833d172e0a7c11585f3066607a432481fd057e0b141198ba9083d0cf616e8011172e0a7c11585f306ca0afc324433b853e0bea19cc191083d0cd6188822a866717cc0f981e703e219040f2422b972e0a7c1868287050a107c1a681ab064e1784300826503c207c4115896e85bb0cd426e8017003a0ccc6a882dd0bde350403e8d4f1a9a15144ef8f93089215d44188f7d10ca128c6aa84b305461a3414285cd0a7e0acc7ef4335803a005c16e85ef00fa353c6a083331aa2151400189dd13b6220c224840f108e354c7ac8897066a356418185ec866b3eec6ab4333803a005c1cf8d4d1aae1a4427b83c70bb23272196c199203d0b7600e82dd002e00447d58d4c85bb005c16e8d6f06230a7c2e7430d853e1732170c5a90ac50b7e12989eb06b207d216ec3991f090b5e51082d593e20142148c39b117909a634a839d1f61099616781fd00a1096e5cb835d04b60934028864d064a09940f5802d03c1099612d835d172e093402883250c9a00b452281e884b70d745cb824d00a20a64143835d172e093402882990be6096c0f5828084b72e5c1268051053200b40f342598bca4052124c2b5052a0a02123c00907720fcc1e242378d2629dc2e782c7155e0a2432681f4839f13dc0e2c4b1038312b47c98f890b5615fc6728134837f17dc33241b980fa0c420d9c5ab090e04d20d6c07d060906ae1a681e903ce0b9410441a78c0e09aa0cec3770706095a0c7c39b150905a62d88168831b1a4425784ad0a9e13a409a418b824e0ca42c8418784da095c1bc820c82ef1d5430f8fad18e61a045c1416d8852398a0b4c02f07762004243838e82cf163c09041599d4601f46d140e781be189c073415780c2016c24b83de82ab19c40a9c0d30cd9050629c8b208267106411387c2826309340284129865a048208bc7330241043e2f98129096104160ad85f306b61732080c5f30be209f435c40ff828a053a07bc27b05ca014207ac335024d03763aa861f0cdd036e184872106b20a2206cc3d50789034e1ae875e81870dec3af40bd898a2962052c3b7011317cc257405587fa0ffc2f88009077d011e22e8abd098a12fc3748134808b0ca4028400b80162ada021c68b099e12b201fc333065e010c023890f092e2cfc01f8b4509262d041d0849916961da42468377061a0e041948b3d066a286402285770bae11c42ef81bf00aa174443187d910a2062c1e484b702d21cbc5a4849b14f2034c2af85610e1a100202ac333065e010c023890f091a2d0c24b8b3f09322d2c1c085a30b3a2d3c5a384850209011e01f8043065e0ccc19a8a1906522cf41c0830d06ee011c2e18055167e123c244849516822d0c5a580890726168c2ce859704d21f545a78b4716921e3c38384850fa220445a680b716760b5c39783390b910156197833300aa18345a54055861a0cd4199832f143200fc5a285770652010c1bb8b3d00aa1cbc0c587d510721f4c4288381008e0114245849116862d042d1859701120e845a78b490ae612f438386250d3608da02ac377061a0e0419a832f06660ca459e8043007e011c2eb85df143202dc02a8b430b4616742cb8b4f168e2d243838485169a18445a584910182158a02ac48709162d045a5808912ae0e4a023ca19008a2d142bb85d708e2177c0df88d50246011c5a58769031220642e88089107e1f645a0818b079205a43978b4914f202dc0da8141048e0f9c22680a4808f03a450c8b450aee11c424a8491167e2d0405883a10112062455d8c40808b2d142df85190a36144459f8b4d168e123c24b84851682243c5a7833f07261e943e7403f80860ccc19780451696125459f803f0a3e148408b8b4c807f0cd4199832f1432010c0228b4b09222d042bd848b168612644878495167e175c23881bf061a0e4c3ea87d90f1e00fc2e883690b46165c5a38b4f16921c1c350403f866a0ccc1978a19008601145a58491168212644878089092a2cfc238876706e62d3408086af007e011c575404580860cd4199832f143206fc1948b3d0ed201545a48571008a123c2438b3f168602f45a380d906d102f61998329065e2cf419a8a1900aa2d241e48333065e01545a48043008a)) (q (ReplayFast.packedGroup 6 0x1adc6dd41a58de20ba402781a50d6e1b5c6e041a5803a1adc2fe85f50be212d40ed851b07b20d045ba83ad0796271c1e383c51b06137422e8037094206946df43ad896a00741d389f5104a0eb426e8f7d05a60c046df82d11b91146e25a8d2b0a36245433c84dd1306360c03988c31b7d146e4218821035e34aa1d6c0650be220a441287871efa00dc5d08d8310ca0eb46df4341896a17cc142828b0eb618e436e884317d1076e6ca82c90ddd06960398340809f0ba42fe8ddd009e07e40fb81a50dfa0ba437881db1a6114462888a6a83b717fc5028dcd003a01946e386d10de607c44e580611b1a059401b8aed0f0e0f2c4148bfe809f069437e82e90bfe17f4378804f0a36373425a801d0be600840ed8d990aee1fa457c828b050a0a1c1b4834d015a05941678aed079601645ff89cb0e1a20a20edc02102b60da414581db0796035e06b8a708a370ba42fe8ddc82472cac1d3404f85d217f46ee82e90bfe373402786d11b8d013e0d284b505d217fc37885f50be6366469883cf122a1cac6e389f500ca0a2c20284dd001e0a1c15983c7193a013c2ee8ce51786048a0d2c6fd1bad035e1e28a050a36035c0d2470f82b61f9a246c7cd02fd0f5e1eb83c5091a008402f46fd8de21bf417484dd0bfe07346e6801d07f636646d58dc7080a0abc49288171b191c364048d8c887f121c21f46fd821e1bc2314c5550a9e18a456542e985d2370a0cac29b0992065237dc7391a291bce36886b71b311bc66de86b71ba11bbe2fe8dc71b2a05346de46e3896a1b8a09dc1f103e604ec0304369824a047c67283688a23059457642e98d6e376a137c5f3095e17f4143851105d1035614b84c080c30024030805b01aa09bc44546ed86ee0e0c183861f065d1bae21e869f060e2ab22dbc8110b6d1ba62f88051155209340f880f7154d16de2db8f928dcf0b240a646e38946210c49a89ce8dbf0c0c44f46d789ee043a1f8c27f0eaa3eb427483f10cf51a963b287670d491b5607480b08b7f104403c86d50f2a07dc3fb81f1048a16fa36ac07908221e8c1a246d1858a1012174c699095a291c36082e90da21bc22e7c5f50be605bc16485ce8d9f00ac21983b88bd717ac1424045869e0112029c2f100a63f72356c37b0d591b2e22d81f0815b17cc17382ed050902ae05580ad043628a22e0c5c113660d12364c4cd099e182235fc5f30be2275235cc6030f4e179451c46b7858e10160ba85f3080a344c14245cf8eaa0c3c53785cf0db5130642e894b05660142197c69705121c7c143832f05c60142231c463026912a626084e909511ace1e984e7078d1abe3928a88807f00fc3a1446188c204d2356c27910b51a861ea89c68d0722cc3f4466b8cd63794340c0370d010a3e1788ca6829b17cc28088ab11a62364370828f0eba0532340c0331a7119ae01b80351a6510de21b83b88cd300dc6fb466592c21f3415d465d8be219d42ed86d7149919064a1892e8c7b271c235886883ab075453e87e88c4f250c077435186a2037a311c40712bd185e01b8986822f045c09346138a9e04d2308c6bf0d8a14bc5e445ef855e2b222f5c3ff051116062c087db0ac517a61c08383153626922f3c5b1166d17666c482211bfd174614381ab159107560fc801503a9173e3598aa28b8301ac2e045cb80de221a2e4ca7b0979090e2eb82428acf01d42b3426585ca099223ec07508f90df6013837c895717f4255433f805a0cfa0b4c3d502d1171603b89068b8701e446540db8d2e036a2dfc06d124d16f61cd89c48ae30e6c2b841a7804a069a10ec2ad04390276018809c8b770e6c4e143a7803a0e9a2dac61f141d15ce2448aa084d7008c1354511865214420d9c5810365125e29686e280af125c02b89b4877b0b140a5430d877a17cc1864263872e098a086c5730442088c6c540e188b217a4070405d821a0172245c48b0ce916ae01b885e8a0b149c24b813488db16c42f540e181c211b42d544ed89da04d2121c5e502b60f5c282410d826a14ac086810b04f2090a2d5c4590269168e13680dc8b3f0d3c02044bd854612f22cec5810b5204d22cdc5fd10190ec601784cd0d320ec22ccc699106a1e2441587e5044627422cbc731145916563aa8abe8b2716a428585dd0ac506fe1cc82c90d2606fc2fd4117822e12b214bc297053a01422c8c01f135114fe1518a6d099e099c091853f0b0a2f0a2c5c6230ab60ff22b9cd81044a3802190c5ff08521fb419085728af701bc36f45778efa212c3c6456781de0c0c2b3457392ee2644244838e8ae301f4014800e8ad30144146820703c1144e00e8e4900363654289833b1cb1144e00e8e49053e144a29bc40f0259144e00e8e4900060e7c29b86050ae2395c28985691caa103c57b8e528ad3006c6ca80170ad234e22b8ce53021e13dc72e4537803a392400d8d95002e34e400881e903ce14dc72b865b1ca6281404c8f79023e339402c83c7078a13c42e545378036365400e8e49002207a400b8d390a6e39542b4c07d140a394a29bc01d1c92006c6ca80171a72000c2078e53140a2bdc04c84b31ef114ce1cc8e52825f10440974531855a3de228cc5d70c421462294c07b0206216a1dec02d0779146e0ad851a8a47038434180e288630e743488bd0863300240dbc603086103d63ce882101220ea40c08b6280c70c6401783b900c6) (q (ReplayFast.packedGroup 6 0x16543ad86da859b0adc1c2865c8217059c1698087118616a42b0845d078a149c2c183f70c42282408586590be608e44088675033a1adc368850684730a2419182848217021c0b388c30b5211741e285270c422824195832507060ddc5c982810a0e0b14085421f82ce0b4c04388c30b5215842c1857f0bbe11741e2852707ee01f4310839b043e17f432886590cfe08e42f484aa843f021c0b388c30b5215842ef845d0c4231cc408868d01760a2414e8595043d09de00e88d084af3b6c20c8db2848f1ee41d2416d9c9637fc4528e8881a7059c22e86210ce219b413b80d282171d7c12b8674808f011c043c08708ba042c1e285d702ce1174310848f092a1004338866d1f2e13dc069410b821629620aac5550c25042e22e85550a9e04d42738f92808f011c0b3839308ba188408583fd078a230c29385a90a3e177c2c2857f02aa03441f289ab1cc5055622e862102160ff40b38401118616a428f857f0b0a177c29c807d00ca0e4c0aa833302da3c9c7968dcb1d3e089418182170fea22643818f290546049a0b6c45d0c420ff446185a9078a059c1c9863b01a61d7c338837b1875055622e862102160ff40b38401118616a428f857f00fa01940238e791cc639d46cb8e4301b2238411283031a7a392c51382168217230c0aa804708ba042c73181d10789042e0aa840702ce117431083c505a60ccc27f82fd091e07440328f271e5a372c74f82250606042a0aac04708ba1894216816d1f2613bc1d5404788ba3e4c0238155048e10a4166822d09fa3caa166c5271421091e023815502ce11743108a0908020ff40328539118616a428f857f01a23a7c70c8f2d03320c0c0bf87c90f961fd444d85ec82ab059c22e8621078a230c29384f709e208b41fe854f02aa04d2116c42d084604d2043c45d0c420f1446184f1094e125c1fe4047810e08b4023839308ba0f1416988c3048e07441df422d82ce1174310822d08020ff403e85550a9e0f14461852709ee06e40aac49502a908b611688c284bb0974639422d88ba0f14278822d092e2962085c2170fde21c463980d31125021e0b3839308ba28241d1808702163b64032807d078a230c24784dd03a23a7c70c8f2d088e372c0cc80370606163c2c38225042e1fc454b813902a204820e8c1d10b66146212ec0d30ebe19c41bd8b828217117416680878746059c22e8621141210041fe806500fa14e40438e9f1c323cb46e58199060608947dc408788ba18841fe81670802230c2d4851f0b0615fc2c285df02562934504866700fa01941c980d9134218ec470810b0c061b3411e80871af634d46a38d2f1aee066411286ae810f021c7178df51b1204346ff8303002607e42124087847a021c0cc8eb11b4a3ab412e80eb0e4a2482043c553089e24145638a01159e2b34043869d1ba9154e5408a87151223fc34e80eb1ba9113e315862d15aa242457180c518da2a4a1d1c16708ba18845048f4b1e4e38ac5fa8dd307460ff406c85391aea3aac00986de874711743108f2708fe31cc1e288c30b6607420b6c16d1ce906e609a84470b520ff20b3c45d0c4228241cd81b902ce0ff42ac8553078a230c2938135092a0f44338866d0eb21c1c38885fb0746195c14f89d687470e8c051416787260a440b3444380e201d46fa424385da113a0b3c633088606e422e83931186090c3998167025118ce221845d078a3e4c27f84ef091e07441f2458b8f86088c1108dd2888706e422e83930c420bf41e288c3059a149c24783d504861dbc2218135085a163c0bb84998242056c28344438ba616d42ed85b30252111c33f86430d520bb432641b990ba06e21d5c3c51f2613fc3584243878a0eac24c41b98726110c22e8621078a06e423f83ab06cd06e61c9844308ba2e940dc88c3078a29d431084990b160d9c12186f7129512661e28ba5091e0b3424b858709e216cc223849909b5110e22e8621024a049c22181b9032e07b42c783fc84ef1174310846d0b5a27ea10acf391e2209dc73c801900d608540fb83450d0628247174215941208840f8824500d6006410a87f7116638ba13bc221003201ac16289c0847f25bc13b823e83ff01e400a87ae83fb07f40ff8050855707f40ff860506ca0aac02845c180d63d842e04617844201ac3f58789103d084e16282128a37103c31943ad9cda12d4734439187521f14411828b1eb227cc0ec43599f061f143f484b310662e1c52c43418be21a5c18481fb03b20d640808b8c866b17d42f985f1072107ae2718872827f04fc06f41b18be624940d8889e826309940f0406180c2101415f86cb05361014163885d009e18942f88dd10b6e27aa030c04f0c4a0ba420282c7066a018400e8db680c3101415f813100c207ac12684c083d710141638de080c30cd400185f302620a1c17b824504321b442028335057e17cc0988287058e07ac2fa8011001e1fc454b86f51b321fdc425806102a20abc1858327024e0d046d584b31eee33bc6c284cd1b110d060f589ca866b10140f589cb080a0b1c6c686d1080a0b1c0988d990be60a1c17b82450c2d04c620282b3057e0a6c09842e98be62f5414f8a5d13460a1a0edc02d0669013e02782e8834b17cc14482850e2a2a8c36d404f8bea17cc2f88be1009e36b402786b71b6d013e174804f034a17f435b8dc4834b069417485ff009e) (ReplayFast.packedGroup 6 0xd9c06889ab07c9011e17e804702ce1174310808701b20ff41e288c30a4e1374099813d045a13f4798816d1d4104f6023862108ba059c04380d9118604cc1fe83c5091e126c504839b088e174c2c68587149a04f41238a4c827b188426e81d1073632543438c730e96204436686c10516223409e821f1b9e38742d58ece843f151c44e413d9b4204f442f8e8683a3399c0b68e3e8267117446183c50c420ff421481d081b314e404380470936059c22e86211412230c26e876b0b52087c032856102a216142bf823d01b204cc6d0813d06c2006474382431ef104ce09984a51c3a399c4228199006e0d72121c28b1b4204f442f829f1d0d08f60b380470936230c2d485610afe16141c9845d0275087e023849b02ce0e4c2d485610b0a15fc090413d9c7e00dc6f8413b824e090c09040878276059c310845d008e126c461876b00ca021c1e283cb09ba28241cd821f17ce0d8409e84a507fa21342d48a4d047a32543348e44847b095c6f18ded1afe185c11e4257806e364471d86171c79087e22e86210a720ff409ec45d02ce1884023849b11861dac1e284070276021c1e58a09027a019457a83a5043e38f411ec0371bdd087e10f80371bda152c6bf421f9c76152c6c8413d808e230c26e840702760e340b3862108ba126c3b58065010e0f141e58a09043e04f4722860504d638f210fc45d073e230c1e2848f195d04f61c68af5006e37dc6f7860504d504ee04381670c421174023849b11861dac26e83930002007400d8017145e3644693813b0cf212942508da90a7212cc4b282ad07fa106c093413b88ba011c0b386210936230c3b584dd108a2a5c6cf82010275021e22e81670c42011c46184dd07262824043813d02db151c099413d803600740008db91b36363c0cc800b053e377c33c8845152e04f42f78de0810f011c22e81670c42230c1e283cb09ba0e4c504808702da14e42a383fd080e0e3410f823d0726002a0b6c08700ea11740b38621008e230c1e283cb09ba0e4c504813302da2f9c10fc00b1c6d05b6023839f0936059c22e8621073605b41fe8407078a230c1e5848f0a4e2f9c10f84470ba6293464a823d914a3a0210fc04702ce18041f2826b06c2085601b8e5e82db011c24d816702da15842d488c282db011c24d816708ba18841cd85d3078a230c1e58a4d17ce32547408925055e043614f8ac8810f011c24d816708ba1884504839b010e0ff429c8667078a230c1e584dd0b5229345f385610266043442a8e811c6e249415786930429043631083fd0a7213740998585094a08f44268f8b02da0bdc10f8e331b1e043420c831e843f00dc7278d9b0c2e397a0b6c84d1f16211c7ac87c700ea05fc03a8f5b042e031c08641338606090444e88470e963d644ce8674810f011c24d816708ba282420380870ba6177c216858d0b0e0f1446183cb149a13741cf8621073631cc1c288110d9a16f4360828b074a20947be8241026622942028e128267393c73e81331b35021e22e8087078a149c4614087880e0e7c023816708ba1884504839b078a230c1e5848f09ba06e409a85db08da091431f85fb010e0e92085c3031461021e4118829104a3d647be892f0cf2021c444868d1c6d021e497868d1d01011e22e86210736011c1cf808702163b641fe807d078a230c247852702da161c0dc818309b505b622e810b1db201f40238087043e05b400d8dc082db05b412b845d0c42042c1fe8ed9078a123c461807d008e021c1cf8167073609dc2238c730ba6204412e8c950da6085213bc45d0c42042c1fe83c5008e230c2938257043e0f2c2038087141208b427e8eaf1cae2294708416d84ae087c22e810b1db20f1446185270c420ff424783cb080e01f4023808702ce0e4c504839b04ee05b4216822d0bb606740cb812705163afc61987c310520884166416d84ee101c1cf844718e605b42e9858d0b16097414583850d9a1b0210fc45d02160f1446185270c420ff42478167043e11740858ed9078a230c293862107fa123c1e5840700fa011c043839f02ce28241f282d3040209ac0f986011022203a169c277074a208c4148f59059a0b4c195854b1d110cae4448e2f0bb203ba169c54b1c950b366c48da51112365a12bc45d02160f1446185270c420ff42478167043f0ccc27f822d04b9042e0238087073e059c1c9845d078a230c2d485270ac2177c2c2857f07ca1264085821f0c0216ea10fc10b08ba0b4c03e83930c420e6c10f8c950c0a034c50f82cc843f042c0b382d3010e230c2d485610bbe117403e83930c42087c12b8a1f059a203c0618b7c859b0794222823e84af059c04388c30b5215842ef845d0c420e6c1998247865617cc40788110429087e0b38087118616a422e8621073619b406988110da60ccc10ac2390599042e0b382d3008e021c46185a90ac215fc2c2845d078a0f2c03e83930c42087c08582150cee19b406988110da61d7414482390615085613b82470746085411083ab1d5603bc3f787e5024e0a2c7c1424784ee3b6c6d98257044a091a1d5c419048d0e8e6ec8dd51ba6369439282230c5e03ba1c2c609065731cc36985fa8217087c023808702ce230c2d485610afe16142ef845d078a149c1cf83e50216230c0b3839308ba18841cd89ab059b0f142938a4d1f320cac40882cd0cd90cae3498289050a))))) (q (q (q (ReplayFast.packedGroup 6 0x1186013829088bb0ecc26282d2814b0294058439180f2007411084110721114601281b685c302a413384b905c20ca464c42e18152099c021873b05c11096147820e863f17fc0b44249887225d20e9c1f703dd03663f487f703a626cc2e140638d1e13342568ed309e613a42a881c701b21b3a01fc4251d4e100c2288063007e3adc03c83b51d5e09241ea831f161d092675b854300f23a346a480150492391c22dc03512a10c7e18f83c484930b140f98175041e0de41c0830b049111561be84ff115111467538063007e114424d84031d1a01e41b38e470d2e25a475984771fee1ecc6a483d508b61442228cea700c63abc227c6b3059a2c6423881c881431a54050406380c6109611b803e80c73a3475380631d410616019807312a1018e01f840300c606142128403003a0e6403c8eb7030626fc75a4425830a00fc2018063142e186c00e83670d2e12ec75a8e4700f212d457b84111b56205c0848809111d06160c284251d3e00fc2018ea51d12209c75583990d6e191a212c1850b2e00fa0c2c1851d5d0d9e34b82c506ce26e20c2c1851d4e100c746803f00c63a8401f8403090a0afc15982cd09ce13c424186991d1a0e740b38dab17a21ba413ac0270536064432d838d083d061601f8e8d1d42100c0c284231d65061675384030d2a0e7430d85fb1d42106c0b381851b5509be2a88b0684bf0e8455441cf8546133c137418585663fdc34a81c509e21ad4117834b030a0934260805104fa1ce435d86f9038d061634a81c509e20d2c1598ff7045e07c432781c9038e0e2c37680f70cad059e03c801d082208845818217084a0d62031cea1104e3aca01fc4031d363a1403181cf02ce126c0c2809b00f23a4474e8543089e3a7474c8e970e4a088c1e482f70d260f9453b8b93051238f4145829b05861ecc01f80511a862db4139827504bd113e2ff83970c8d0f2610b8beb0e05059e7488e9b039e018c0b38e94839f100c0318e9d1d0a3a6c747801d039e0f2474c8e9107af01e44df43c99d221a1c74783990a86007403c85411d2e103c11184690c1e18341af41cf9d220eac74a40639d22100c74d8e85039e2bbc03c868f12d23a5c1f28e3d0f66350c58783d5078a29dc031820b0a2e168a0e7c1cf1d0a3a6c2018e8f1d220074347839907923a5c48b861b0bf60f5c0a68e3c87af0e6448b8e99096a1a3c30d85fb00f21b8c48a85391a860f6418943c980f2103c11188c50fee21d42e18631048a19dc06e41cf9d2a3a6c34781cf1d2106ce1cb86030e3904f621c897a80c70f641ea83d7027a13547ab806303661a7a1c2c6910bba17542b184a882cf059c27b86910e0a12b425f8bbf0b5a0bba180c693070a2b2a15ec63d164906fe28082c9079206fa0a6c501033e053418082bd1331111601389a887e3289451543e38d1e0fc20a7c4fb029d074636b826883530ed41f14089813e13340b48b0f03a206a435a84f10b3a022409a43e38d3200bc2668ed31596164c27584f50ac6177c3b08585077226ac1f143b58d32027c2668ed30ec22b2c2788562868f132c1da8347076e16a452b442d872e17fc5e8425789960d1c240825705c1059e0b38346885310440368794884f13745ec4423844601e4207801d0845109614585a4884716641c883ed096614e452c441b880a3b421edc147174e052a179c619134d096e0fa869304b63362141c2c70d260e5c35b81f3155e05a47cc820f0702344c17983db0505100e2018ea881ab3fdc06a4403846e3a4a1ffc39917a10fde349844d06790f9628086e7037d026e01783970c060a8c25c84d9024e0c9c4bb809b001d0c3e011800a85fb00b414f83d2829f0c5456582c9029e0c3c17e43dd8b5e13421edc6db0e262afa0b3c4f709e2139c30184cb04ae059c09a41c18d32028627c81c101410f4e52381ab03b10eae34881ce874717fc35c43938aa226321c6c1350742171a06cc3dd01b10e163aa83010a5e0bba1b3c3ff05090d7603c801112a1026e2c7809b032d0cce34a84ac8407041c101805a829316840a4432b882a089403c89af00321fa421287a1106602440b883ec863f13742248bc0843301e410c42fd89c62efa177c6d912aa1b820c6c691031a155425742d38c420ff42298460838700bc16984cd03860ee209dc45508c5027e01784cd05a60ee41ea802f013e133427884f907720efc1e883c10be611cc09a858502750b4e01784cd077e17cc25642cd8d320712156c52d0a4e2b2a05ec54f0179044631084010806114c0aa40d387a633947ab409f897e0f4c35a83b6809b09e4249809f009a0442052c48f07bd015602a84f109ce034c22883c108e205540524055957a13c427380d308e2055402a427780560a4212bc6030d160bbc2c18480835300941ea81d115a20ee40d485f30ec10226262808904ad078e21981e284bb00ac262843684af13144f742478d0a31b45e7424388ae0d0411e81fb03b2294455482e300a22c645108608847b115c30f87150cda12541e2421f844610920b3c3d102ce0eda0e8c3d11eae059e2438abc827b13f427641338e4e049a06cc3db0269034e21384e481a31e044b040c38b5216c41fe40878d221572023c62108ba059c02383c506663e4c27f80d3092a021c5be80c318e5021e0238333072611747c984ef09fe0f140698495026a188421683fd0b0a) (ReplayFast.packedGroup 6 0xdc4048995000e20d43fb879d018904e650586050c023c4a02ec52b0bba0172097c1431f25045e00d8c5e815b0004775409f8f9a2582044c01b025d00060e0800080ab007400d8dac800300044638001015a06f402a86990762022404f8ed30bfe045c2c040ad815a04e4000844511e63b146e38167008e3c1a09cc1951de102b6000839916ce04e401680ac83c715241818ac083931044259835914b20a2c29c81d905ee253a050c01b0141045e01781c9022d074603c80750805071600d8ab2832b23cc000415180d62452050c4111ed228d2000c047000101160378402800300040a880a1008a00041cc869503a2187c11d8f0705be0652050c045090a0afc0504195972e0b5a022c045032a015623f80550c520c520cac045089e0ed4022c047000201141d58ed6808b01140008e090002165c7144045800201140a8c3ab1e0d011600081c10d32165c16685eb09ba0abc7398f25003a1402000c045002200041f38081033504e634c82fd032a0ba40ed413185d209aa056ca210d320bf414f860106820a14098834304ca25bc54740a387a2078a000c00107ce07241da400182721a64022801103820d8c0a883ab038a0bf414f82ff047a17c414282f7061211dc1678131015a028c092811f098606041d086750e2a0c5426e8e11050a0abc001800107860ccc0cc86a302f107160a880450272097a0a8c13903820d8c34c83e7059a17ac1a484e709e20afc15984ef04ea2aa4028414583960b8209cc25d07561a642558139032a0bfc050834d0bd504e6022801107ce12ac0a283a30d3200fc1bf81c509ce13c41c68b070992161432d853902420a540a881390785082e732801d1c9904e602283fb0d32071427384f1071a177c26e83ab0002066409c87b51f6e1f1c4b082f7051229442db837b06aa00440018001041611cc22483c1106e033a239ccb70f5a1a121bfc14507461a641f382cd0bd6139c27882bf05660dfc1214115822a02c2199ce8f002e350a08bc69504de13347698333022e04a427381ed07023f72238ceb9003236ea20ac4491f410a7614e8d5b002636ea12fca6704bd0fee6fd801d1c090f0e2898e50872735a40098dc8853b005c00d822b1a55097e5918eb884bb0f5435983c504ba0e82098c29f005a04c414241e783ce2b0c0f441958d320bf414f82ff07f6065211ec699053e0bfc0cac285069a0b3c1c0830a821f1c9428d40a18d32076c14f82ff14ba0c94185404581420b3427386990bd6011408780d50726097a087c39903060eac34c85eb059a139c5e482b3057e16dc0878383053a2df40ec83290c221b042f884c709e9043e1d5874700a21ba435e8aa9098e0e82022c0a10d3217ac15982bf073201147d9844f05ae18241cc8fb30d3217ac15982bf059a139c23b826f00a20e8432f404581421a642f582b3057e0eac1f3810f07fe1ba40e08699059a13c42f584e7125a0e0c1cc8a15085a0acc1bf829b0dee20140ec8195008a3e8c1a4410f8d3202842f582b3057e043c4f88051053224b452e81da821f02841f386990bd60eac01f823d078601e42db82cd038213dc0878e6501121362087c4e70d32043c3c38b19106a11cc23885390b3a3dcc1f68449082a18ec01586e51b2513de0508699059a139c1d583e709ee386c0448b1908e611c429c859d09fe1e1c7b9883508920fb431d8415005636321e1c699014217ac15982bf078627c40288299125a297434c80a103b60f0a27fc0351a6d0f0e1f380a103820eac01f823d078613dc4138e4c8787209c701437f940a09d4040424380a20934365423d83820eac71884f71cf5043e79786e51d9902861d5837f01420dfc0878699047a25a4778423d9cba38441bf810f00f200dc34c84ff1e2a1b94762410f83820dfc137810f0cd601e40e583991f661e1c41483c309ce13c41d081350a0e2964121823d14a21d643304507896606bc6b343c395960f0c26183a087872b2c45683c286ff07041d58e111e3a3a6c26a8e5c842b08547094349878e0f1427383a0818b225420a837f018a0d22280c925007d13fe778860704d113f6014800a89f311244ac44f7859a12141f0c4dd07c1036611180d889eb0e84336425b858e096a275cb9709d5117625f845c85c3073c17043478c060d1a197c3990835036e06d832e89e709b435644178d261742178c2f1082d0ba630082e888e312fc2384203803e080a277c4890bcd02a60e780a889db1a4c53b40f5803603d2070c5e501c10416162810489d71014324408580e6021213fc69104fd139626a803e89b334fc0198dea89ab0c0c3a240dd80a2093c33f80dc89331a5c24c43e387c610c2268c0191199131600a83be886715d401f43e58a8a00fa0dfc1bf07c903f630d84bd0e6a12cc07e865087e7170c1118f7a8397099c02181cf09720a8c1f941c9899a072c21981c8898317fc2ae448b8c3e1d5424580dc895709bc08744a988221912087c10f16490e8e27c84d0821f1ad408784f1071909be34a826e8367187c1cb8a6f036628e412c83a2887b1d54347861f087a129638d85830e91128634b86e4892b1e4424a8ad0877f1f5c25983bf093b101c29d4499971a0a1a24ac4b30c45123e3478968890f1a242e4446d882a14ea1b6c40706d904ce259849d0265118e34b82c306120a220b9c2c902e602fa138c75504e1)) (q (ReplayFast.packedGroup 6 0xc0c2a38cef1fc2211c063826483eb39c46b882c503ea056c1ed420f808e08dc105ce6f1e7a0b141e1410b80e2007401b820b03ba007408580471d4d082e02382371e7d03b604b8fbb008e389c1b3804701da082c01980db1a75082e1b3804701da0074038869707360e7c58586e5105239ac0c183ad074e036c2f140ed803a011c7dd8809105200dc03886970dca0e6c79d81831e7a12d40d780ec83bb1a4c08ac2c70229074e71a8109096a363430b812283a312d418183b119dd045608a8ac881b30a2c17b80d882f30b1420e41158512041614580d281b3088c7bf40d385ee05e204bc09701a6036411b8f2081b308dc79b8015000603640768d6f1e66389c79f8543020a00fc04d8e6f06063cf40cc8961065a3f043e487cb08921c943fa889b0bda3cea076c0db1add036600c80d9031e374206cc0151add034e11b80d3047a034c795809701a6011c06c800301b63c9479881670a8600fc3fb82bb06061f344538961058a082a06dc6971fee17ac15984770485036600a8d6c80c3063c03040d3812e0054141805d1a6e0a0c02e8097002a034c06c8d7881a70a0c02e801501a635e202ec1690da2017206cc0470506005406c8d3f13760b1412681f3041e0a3c68986a7077a077414040d9802a000c06c8d7d0a8600fc1818199091a0aea06cc0151ae5034e58c828307321a5c30f80db12d20d9c20d8247056616d46528b19008e005400c80111ae634c41c7803f13be3f7c2b58136812f045404b8e151c4e1a4c2168e230446034c70f8079085d034e16384050b75025e08a8047012e386470b80d31f7638742a184131be1034e08a823d012f0a0c716804703a2011c06c8283012e034c4dd82c50da209340f980ed02d2083a076c0d313760b1421540d3850637aa04bc12b03a6017602e83d502d22c3c28e8aed01a614ac04b80ec83a738e471483a31a6d036658c8283008e0e6434b836712d2091c2da8ca50892036c06c81d300ca003c015847881b31a5c4b483671bce03646f441d383a638c206dcb190d2e25a412385b50bd60acc7fb861f06ce011c1ea824315da0e0c18385dd0abe036a0e9c7b31a6d045612e81151e3e3cdc349842d0e163cd208ac237022905e65fe8f63048a074a08ac25d02f23c841ac82c503ea07cc03889c1043608841118f3b1ba200ac13084390ff60f6c02b8114894335bc3d98f3a86b30d6401f8f3f021639ba1acc2771cde00dc79f810b0b82368a12ec23704ba05e4795835909423d3402384e51ced12860238f4088670bdc140425d84ba10cc4c084a1008e39944dd82450c8200fa250c04706b2260401f85430606277c04283d509b110ce12e80471e4a011c1b1804706b239ca1b1c10b007d09760bc83631e620974741835993760b14368824d03e605a41ac442b851e0f6a12ec04700e600dc12e4363808e3d1a0bcc42b02f23eec1b18f2082f33eec2198f2b06ce3eec7328fbb101205e4792443386ce3eec34b842d1632091c2da8ca5089201c42198e77006e12847a4443386ce13bc7398e7b01b30364419843289df01c434b80370dca13bc7a1442b808e3eec790804706c70d9c7dd8697085a01c434b8f3b1cde00dc37241c388562fd41b181c2898f1d5434a84c7095d13be3dd803e89cf07dc30544c78d3e162435f44ab8a920c0c1e444a98606151c1e4447f94ca2ffa0bfc68b0e2d0216037877f0f9202140bf4123909a20a4091447d80de143223cc07912d903ae01980ea848304cc12040eb80ce03aa113c01500ce089c32540c580e2004c06241198232220435f4473896615ba1b7cb0b06dd1076017841c88bb09a42ad845d0edd03ae07588f4889f06440284425803a00546b5441d83e605d4178820e87d301dc2a483e8876b0004799435f90ca00fa0b1c81702c5081600c80151a59058e1028fbb1e6e058c102835f1fee09544e5844f0d2e10b41b3804d046e39bc7998f211e7a01e425a8915084a35bc2948dd086bf081411b804d139607dc12a861f02c63cec799835f083a0ed222dc61f0cde1bec07b444f8c3e03542fe87350cfe15321afc01d044626dc207898b06bd109600e861709511076195803e875b0eb47304413858e3b24497847d0fee1d2c425842714a510064368f7087d313e42f64205902e013411b825517de272c20e803f058a0afc76a82051e7e07dc18189231ba1081603d80270a5213cc028829b0671058e11b8ed482af00841478d13040a29ac0b1852d02ad0f463dd89e308f10f0e34685ea876b37440de8f208763211c7ac88a680b7040c00f805a809b01344c9434987360d220cac06b03290eae03588cc809b01fc23282550182038c02681f08467180411986548747150c22d437f806a39221acc42507b5050e1ad8043028614fa14bca59181a0c5205dc29701750d2630e8bc6868313ec4054105858a08dc0ad81050f2e1424209432180fa0c82199c06b10c10b866d78d58823b0e6c07f88e302de01fc08e42d79b6236bc6a642cd9dca0c0c74642958986063213ac2b7159109967ac892e8277187403f813b045a100212ec78702f108f64798e1a84770f9c0bcc2bb007d033e20380770ef61f1c7db8199113e05e41f481810daa033a0e0ca171e85017601283d500022c3c1e285b115da179402e41958442085a050c06d0a8610440508b270195059e2a1894c818b) (q (ReplayFast.packedGroup 6 0x13a40e38459081605dc1dc409d8c0e10e411a803d18a2400404e820c80af046c02b80b08253176c285412385ee04ca08ec3c508d6020208aca0501270f540178b19078a2c3c2338093071e10dc1c6410b853e042a088c0471c0d042e2268286820b005432540fd80da0712076cb9704b503ae00980ea81d3000414b40e180b20fea02ac05508e103560008ab081a304740a740cf9d7e03360b18058818f177c0704085810a01646fd4085810a031c02c8ebe818f033c02c8ebb018e035475d80cd1d720f9c75d8a1709723b0417b840f007e3b142a281bf148610ea066c3990c0629bc76240c780b23aec06a80591d76033c7618071018e3ae425a80cd1d7225746d640cd896a0f9c02c8ebb007e219443388431d82208476281af019a352a063c059019e0f9c75d8071007e031c76240cf80b23aec06880d51d8e150c1cc868d09720bdc2a08ec1158236b401380ce81a3016475d80d101ab011c75e40d180b23b1c2a183e71d8601c40688eb9096a04b41688c5b081e211c2248ec11eb2225c2f68303007d034602c8ebb1d8e150c1f38ec301a239247628693085a3b04392803f01a70c0c02e40d1837e3b12067c4b906b60a8c1a6830b07020c9c093811f09a6135c1d080cf025e0b3a067c1bf083e22ac1c640cd88ee2c9423184ed0c6a0f64028822f071a0d2c08381930161031e3aa848f0d1e151430f802f09da126466c82f704fa09c4224845708ce15d41c78831024e1f2439340c5873a188434885fb018a06342f284210221031625f83b3022102ee1ce868b0e1102d62618128810b000402c8eba80c30e74537861f0ab61dbc26386ab0d3d01760cc8fc1113d016602c80b5010a017202cc0b500b208dc0308edc816b08dc02c80011da9018611b8060810b0b1c349823905123eec185837906f6094c29081ee80c3016470180591d9a3b541cc80471dae00fc0308e4d010a187c20d82af016a036c11540b5806e24944f187ba810b1514062406185960d9c16281750176018202ec0591c06016476a80591dba017402c80b51c9a02140bc40b580b2011c76b803f0a8a02d4062c2cd0cc902d60958059008e3b5c2a2805d1aae00cc58c8697164a25a42f58ee1048e0acc06285b513be0d747ef8db7194a04dc1d7856a810b2c64368845480c33b347728e8d03a23b8a02cc0590b2e016403080011c4d018602c859700b2018424180011cdd018602c803700c200740388085003a1a64000839d016a0f9c2118f3b0c3217ec063803e816b01c401b869900023ccc05a8ea70606227c37288cd0a72273479d406180b2165c02c806107ce01c434c80011e4210b479d80cd00021a6421680db094101860388037046e120c34c80011e423ccc21683870c423cec03086e4816b000479980b51e7d033601f822307ce03342a480ef06060342066c00103523c8a030c01900c2000421281c30409031e03780370d321b943c188cd13a61fdc02780c7055e291c0fd828b05ee3d8c2738218818f086c03780370ef63edc4448835033224940d884dd04220c54066853901d2172c1f681810f6102d630f8269090600042ad876f035a2f4c22e8297156214942e985d70eae19ec0dc4097872208840e44085945a0b1c14580d303f5016611b808500b238b2039c01d0dc90166042810b016a02140638097019e01cc06a8237003a0e7c73b82c50da226ec0f985eb048a07dc2fb8827138205647a4821b0f2a101c32a867d0cc60f147c98cb3174e01640a340d5846e033c00e84e51e99033e11b8f40816b021405a8fbb1e6d02d604280c7019e3eec05a8f40819f0d9c11b8e76816b187c34b80c7012e209c2df84bb065e013c157803f00e600dc00e89d30eee02d410d857b0422033a042c085012e031c00e80d5046e03b403c8e271c720e6441389bf1c62060c71a40ed846e38a206ac085012e3eec06a8e27104e2c9471885fd03a503567dd8085018e38a2042c237012e031c08a808501aa01cc0768e6f1e7e082c162820e81db209c1cc801d01da26fc0b38105058a26ec0f9824501f9041673d81831cfd03b600e8e83058a26ec07681f3048a15dc07ec1f702b10356039801d006e077400e80d506c63cfa06ac01d101220a44268399104e26043c68f4f03063d42042c237012e031c08a808500e60d9c73788271cf6285c73f8097096a0d9c737812301b61362042c69700e6007401b88090dca213408280851e76070406a85fd0cfe03f20e0c35f1e79021600e80370d2e01cc30f89d3065e0abc01f803700e61ddc2a2857b04220212082c01d058e041208ac097018e070408a82371e8e39cc16285eb0d1a07d4107c1d1007d04560e0820f0d2600dc0e08071003a0454107c01d06c63d1a0e0c1c106ce08dc73941c18d2e01c400e803710121b944268829110a083c0e081f4841f007437284b517fe19e435283a90946048c27084df08f615b467e881b119a1cb20e0c23703823cca0fac2371e8905663f487f715f208f410c4123803a1e1c09140c7808e031c085c2371e6d04166da8105129503b61628237059605d405d8f50818f031c02382371c4d031e0768097021601c43108047003a031c10781590066390416289c1044207d211ec28b086507d66a2818f1b4505661f3801d06de17040ac40c78216011c00e8237041e12d4063847d1e7d031e038803303ea) (ReplayFast.packedGroup 6 0x126024804581be100a00fc49b00563ba425a81031d7a00b414f8081008a0a1414382f7035602cc3008e551e0624546af8a05020e36fc03d8057006e007a083c02d01e9040e0158ee90806037c6af869b01163c1a022c503088a0112045cef5037e395478284b5079e24544fa84dd130601c402b404991f6357c00e810314fa1ddc3c387e90f3220a4151810709660f3c0fc83a513d20124045804b0ade36fa083c1af1abd040e77a850300e2111402b406f80de3c02022c04500ad037e78380df140a01940df8e550d1a0e640818855006e01cc78140df81be39540df8f0681bf037c782410387320e7c02d8dbf03161df44e381830796296c61940df81023bd40158ee9003a223c2bb888900ae11140c58dbe81031a4c783402b9e0e0fdc0158ef5140a0f544e3809301010366281807100520362015cef5037e395447d8d5f1d7a005434980df005626a421680571e0601c437240df802a0eac6df40d99352015a059cf07037e3bd2057c1df04ea0a3200fcf01140a019420181991e0e007c784893706063f8200fc69708ee281403284ed08c6007c75e801d06ea1b947828a171e05007e00f829f0ad102ae0b780d9017d01be0008ef480b700346d7404183e63c02006c39d021202ac006833f07360e7408483991dea0e6c01f804100b602141ce810900ae037c0a3839707323b9c088806f05ee0e740848399003a02cc203840f1df217e4006801f02b60b0405740b38a8a0fb424f883109661f240be81810e1d02be11780af0166041c22740df80ae0e741cc8ef707360e641cb82f70a663bd42a2889f003a3b9a02dc04102b20dec02d827d027e0e241bd8103001a007c279826d04121b1c0ad80df12ea16e418e84970249016e020815906f60e5c2fc800d050a016c0b584f30d8e07443cb85730639016e1c483970732016c51581d10a6a167c7b2848907bd07ce2078f0a83a3007c08981d0827f016c1278103001a04fc29441598bf2056414281f305ce0b9402d41f3869a007c2f08051064a07420acc103001a0c8c0ac864d06a201420acc2ed05d6016a020c04102230e7408483991ded01062fc828705160a241cd803f073a04241cb8399001a007c0ac80770a8a07cc29982051dce00740208057006e172c29d836d1ebd01061718103022201042944111801a0442102c39d02120e6475d41f3817e0e7408480ab87323bf2020c397073a04241cc8ee7003a01dc145839b048a01044ba80ab07e6101c77f8ef9090e08120acc39d02120e6c1cc8ef482230d541ab80de821317d413580cc806f00dc02b40e184022e5c10881f314ba0ba415f828c80af056470281111c12038402b81090432384a084c1591c0a04247034219846e381a070ce0702b238140888e0909720bdc07081091c25056670381110432382c704807902b20f542b241599a6608ac33581590bfe181c70681ff0109056610c8e0b1a6608ac33582331c26056434b8969010a383400a86e48467254c708801507ee0212115c1bf1c210426115839f0432382c34b8def073215141198847105e21fc51a8e0d1b06186c50b820d021217ea119c2191c161bd4432823300ad08de10c8e0b0a8612d429b81751c1a360c11b833b010908de00e821907ae382a070c35b043a02141a682a3073e038470382191c1601e449984b30432382c2a186f5039e253c6c142338432382c70984b906b60bdc10e8def010a15147038a1713923832115c0471c110386008800b01c103b600082190b2e389a02bc22b0466383c71280ed1c6900f617d803d04c210e411a8057027908ce0668e0e84570004712415d843200040ae42198002381a108c20113f9083e0268058841b18040ac420b890603320b0c9f10596014415c8160840b3bdc6488efa83f70e2c34f4161859607f40f9414b99ea381a099c0290c0a0a9c1558132828f0de415a816102962fec0a341a98eaa2c941ec8334828700740a1418d808e394a0a4c15b035213ec1a08557029104260848e0482ab00dc7294135831a0a54264813502aa194a050cf051e3602846e241f79df612f477f41f5927a384a0f7c429031502ae081801f00f6152418180aa839f009c0e78126832712d403f8192839f06441854143810a005c00d82d680870d6c0a1853f0086008437b418b8fee1fa4110819510fa3e0a0a1c4b9054602a4267818a81bb11dc276846301b903e604282e11b7102ae055818102fa159c3e4821b10621002079c39d099e0a8c0e7853f028603cc17a80f883db0e7416c41e5896a01b44ae40898a8602220eec235049202720e9c5f516cd074603d88148393014433f8232838b0a4c1a1828482571a5c0954133805204ca095c3090c3e04aa0e1c3031eb220bc44b83e883831a641ce8a1483430d34185838307020c9410681a0813b00a404e82f2816326d405841b985861d745f141b7806206da0d8c55b068103d6199806b044a106407a41a9831e06a205ac1650bba02d20d4c34111c613ec1ee8bbe82c72594133804302c60cc42d481ed0b0a15c42b141938c42169a0bcc02d0552400a0bbc3030a922f920bac54301f903d607a87ee82cf151456041418efa20cc0a04163899e14c2095c7590255050600d8411028228d20acc02d096d04de016829f082d04ce14681e4825f1d54347848b0cea096423785b105dd04ae25287208237)))) (q (q (ReplayFast.packedGroup 6 0x2a206fc94d0fd102be7738e8f0c363ae41cc8ef101be2f1c0038d5b07b206a44ef8313034a0f0413840a9808e007a03ec625002202bc00580a900fa3baa057c0d91dd601f474780d91dd601a40578ef3053e0412057c0d91dd60a7c4b582f7015e36ec0258167003d02be14f8ef1129600444b581ab0612288415b80af00a2078407b85a2820b004400187250606151c3818d2511361f2c425824080fb3ae403e8e8e820301f477580d980023b9a054c1cb099e02a415181bb024d01f603e8ee68193011c06c409180ea12a203ec047003e088c3138ef300fa3bc2025c0471dcd001e04881bf002a07341cc807907ce001c0258e590c8e060c2ff80691ca20f3c49d803e8097005401a80790f0e073411d400783f200540008e571e161a4c53e803503aa10b43f48787000e0a2c775834510520c5c1e781af1b8211cc0254091800201e40df80910f66395a048c1bf0446189403c89ed020a1ecc3f4805710960af44c184271cbd01f61f381cd00f201f41f2894c80fb088c0e6868f0c4a01e43fb821705ee2c943aa896b05120404304406d80da04dc77e406d8a92181c3028ee700d2103c39285c510623bf444c86ff05ee0cf2013c175001b01b4208801b1dfe0034013882b0fca208408b83a9096607dc25a8ef701723aec3078344804f3a441f5863708923bdc1f18efc801b3bfc036841100363be400683ed044a009c43a88770f421e24048833302e23a42013c06d08220fb429c88d70e461a7c77e400d9df21044415882110e2045c112860d0c61001600f8e910a8a003425c800506763aea002c0051d2100367488027003e0114773861900fa0034034812d000a101c75d8601046a31440bc81c880fb01147488ee706a60d341a787ad089215d44188f7d10ca0d6c77d400d9dfa3a4442a800d1aba267c75d807d006a0dcc729400580fa0114773801d00d212d408d801f12be101c0228ee7003a01f4034811b003e151400284b5189a211c41783ef108620843f287c712760f2c4af840d0812020c66b81af1aba0fc4703844b01923f840bd82f9079a062208dc18f0326052a022c04502363bda022c5ff0089046e08d8e90807b077401e411b827a12cc190801f0a8a128c42385ff072e3ecc0e18efe80fb01bc00f807d1dce0e5c2ff86191f323bf203ec54500ee00743c3884d10ca3bec00e877f0f920dac1b0802709720a8c091406f8ae23aec0378ef706423b9c00e807c80df0b6c29c85711d76156c0378eff1dce007418181ed1c0e227c72980ff1df901f603a861d00fa08a477d83491df903c642480f114b10446067810980023aea083c55b0ede114c0fd408b8592022a081c06b1b3d03be02381e5003d037e1cc8f9881af103c18d8b2708d102f6253811a817705fc2658a59159616a422880bb0dea000412b83470ac60e1455a40bb8d16132c0008aef01ae037c05d8481095a165c2c940bb817602f406f80d706321a2c30184cb090212b40db83f50aaa0fe402c83b70a0a148a06fc0d7042602ea06bcaef0197000477f40a18d2606e204ec6c505ee24aa047c0011e1601e404e8dc30032023a04ec09d003a005477681151ac502760008f0b00f2023e4a880011e16151474b408d844201b44a1821681171a4c00c822115920a2414582f703ae3e040ca4081873e0a7403f83050d3200041cd8dbd1aba3bfc31080c1014e101c29c8e910606020477c83cf074a1df45f0818b1d7502060358225079101a677d8f190732020478680d7011e3c6c2a1807901163bbc0348ec30d2606fc50a8e5b1e26103c065808d09ba20c419e89830f920bdc02b89611d31023e06b808b1dde020478680691d861a5c5108efb07322c9450a8139081e3c640a682bd087a396c02b8e9905ee06642a2843a81173a6406b807501163c4c0348ec30c0e0e5c0408f0d0a8a29843fb889b1f663c6c18180ef0e021bfc10d874b0c5a023c4af80cb0966137419b8f1905621f8a045cefb0c3201a4761860700020c7c1ff8f0d1aca022c019805708d6260c26e8e9902da1a5c78d408b863e35940348ec3013a37140098047003e181c0008f0d00620efc74c40699e3201a477780a11aca0054045801f1df601e40e68515079e037c3c387771ec62bd44148799051610441d3804b08e6371206fc033006a015c46c8e5a80d3035c034842d0142359400a80791df6000478686971e36254c019803500ae396c46c8f188143028400e8eef01be3bea050c0a101af022c00f40a18142020478640a180f20f9c03481031e36150c77d8951063e3bbc0508591006e035a081cefb00d21a5c2168eef03de37142c88e9900ae0aec44480d79cb606fc78c40699df6011c00f8f1300d23bbc20780011e1a01e411188c50fd221d474c8f6f0c62151430a846880d33bec023801f00f20e64789822301be01a46b280d71b8a0b64082805681af3c4c77d80df00d2011c00f81cd0a2a0cac74c4069808e007c1ea8263138e0f1404980570892371406b889500d2396a06fc0150032359408a8dc481b30aec00f40b3802a0612045c0471df502060008efa80df17fc024c001008b10c477e402b84460dc200fc06f003e00ac774401f808a3af400f84b51e0a00b4005401f9dea011475e8049061e007c7824049808a3af40598e551dea357c06c8914808b3bd478381bf1caa012404580451abd) (ReplayFast.packedGroup 6 0x43c034800901fe0bfc086834d05fa17c4008801f007214e4375800f0a9201ea008c2f7009a002402b803900c204d403d800f0616114c1c1819d002219c429c8b8307f900260268039016a013401180011d76013404180bb00d207b401c802b0012007c08b80a700fe14e4062806f07920c0c74d4009807201340f6802b010602ec034802307ce01e401f80090956003a004c02307ce00fc01c804d03da020c05d861f024e00940438557012e053c02980590eaa06d400480c7038d025e6e38d6703f20caa043c04d007200043758efc804b020c0268001004a014c77e4083810608940358023009a03bc00f8117014e01fc29c807b06060f240798068810707b4043407b809a00047484023853e013403d802313260514034801f03da00e40008083088202e404b8699038a049c510861f00a2081c07d81e1055a08fc22c83de8173013401c80b580023be204bc04d001e1c9459781d9148e0d341858329064a2d941128087800201346de40838c0e0f4a03dc07b01030134091407b80f6181c043407b809a0364026807b003e030401c81ed014e153c22384930922155423a846500fe1884040815301c50206026807b003e07b4310839d192a0204034407b809a00e40008ef903da01ec02683e7028a01a434c804d000236f4112814101be003203dc04d01b1016627484bf1595014e05d80390dd602f4180404d890a0afc24185970d3200e407c8083041e01644e58255009a014c072827900f61a1433988110ebe16b425840538d32014a026c08300b209544e58485057e120c07c82b30d3200e41ce8fb301b60b641378477009a039c0cb80090d920482041c6990106121415f82b305320b5203dc5df0bae158c074406f80ea040a029c0d5086901365528fdc809306f402c4039809200e434c839d142a082c02c807b01d500e602485970d3200e4000804d07ce01bc0ec8a470b9a07ac15f830b07060c9c0e080590c32272c12a80eb100a002405a811f0252014c21a80e480df0a6c024804d07ce051404b8ffb038201ba04bc04d07ce1a641ce8a1500b200e40788699090617ac689806f057e046c07b805101f2130432b827901ca1d8421f406f80b207c4689811a809b01342cb83b4809b041c02681c10109012634c80010936048c02481110982034406c806f1b7a025c0c5801f026a3a442ef85d70bca210409d810480df01241ce80010d32130406c81430246034472980391dfe07b403780ed003e1354748406f800207b409180ff020a01bc74840498c02012201cc69512d2186c34a839d17c2042405c812301fa04b401c80b90d2a030c2ad8bd30ca613a4137822d05a5030e00c803f003e10440618539095e12cc1d4812b0ee1030e00f8019146a030c41a40fd825a00e405c813911c60d040d884b30a7203f400f41398172048a096c0b901b100e605c80d90072042605c8108807302e401c8122818704ac2bc40398172030c01c839d10a9030e01f81ad1b3d00e634a812d0362156c3298039045a030a096c01d09da053c05c801f000203bc729815d04fe0f845ef412b800203bc08240b980b2036c7fb89cb04aa2fbc22d826901721d5c3aa81230416083c02c80e901d6272c12a85510e0e01ec402865f04e609ec21f86568247000477e411b849609440284107839a083a061c76f17a614942ad861d0002143c06181070a15015602a801d0109045e00f8475001d043e302826902c504160aa80568203040477640d58002164c06a40f989c606d2077c001093604440f68ee7012e36f2075cbef139609540cd82bf09e6286c42d40df90ea043a065c2bf0511024e15f84ea811b045c1b4408381c2076a02ac25f00b60152032c953001d009e25a802680bb3a4400f8867000a3be201cc4c3095d0046392805d0319003e065800381d6007c788800300223b1c0188607024635a477f8e9d001e0e4c1df803500ca397a008ceff0006024c075800300223c42001cef31dfe000478880031d39004600f8079093606f46e48221126e271c1ea8d6901be27a2001c0031b92004403480391d8e12e417b808d015100e6001801100d200e41508ab70d1a06841434039804600e40058068807300440018efe8023126c077400380023c44008811b000635a400b8047020a007a001c11b002200047888399010600e40c78e9d003e3c740df800307a201a400e84fd01f1046e08d8065837e3c72008c0011e2212d403484b3054612e41ad834d039d000e08d808307323c7403280030022005c00e829101f2007c09b86010ee63c5a032c39906ea01944604029805215a208bc1171fb9049e1bb812a816b008405a40a186f20282092c1610415010e25c835b043a03341ce804305b20162077ceff1e2203bc6e4412382d23bfa082c7d71d3903ae0238efe81273a740008f11005e024c00c80151b9235a40c78122812700bc02b809301d635a2049c02f07aa024c10a819f1e39024e1ea80011e22041478b81a30126201a082c0011e2204940828dc881d703ac6e4812580023c4413b8123801e007a075c1f900660004788822701d63c5c1e585ff008e0eec049c49d003d003e0078ec707ee3c72007c9a9001e12546b481f50989003e03b85f30bfe3c5c00786e5002a04546b4400f93520e5c0fa8093001d046e72f8215006a016c6b441179fbe14ac1e3410588da)) (q (ReplayFast.packedGroup 6 0x1c00683650be6076a006c0010006033415282d48017000400180cd053e000400180cd05f6002c2f882de8017000400180cd005a0de4003841f001607a404c8f848017000c2fc86c30195001e000800500060334016800904022f5404a815706aa001c1468a5d055201441ca820300be059408980a4800f000400181310199001600180050002033414f80e0800b000c0048001019a00b45cb8043061a0a7c0464003800a002c0088003010a11146d64003800e007c03c8003001200340058055000a004c34b868d001e26fc0344013800a00340058003000e005c008801f00f2002402a801501ae253444d80190026003c49989bf096601a415184b90bfa027200cc0051b86111401b8e59037e3c5200bc3e5003d005600f8009001a01544a880048027007c1cc859b007e22bc0344011800e007c001800d00160014008801303de0212009c00d0006001c00f80110822002c00281ef130613744ed8e8480231a5c346800f011201a2003c0470009000e0008e950002002c067800d000a001c6e08221008e007c208817700061a5c0f74007800a11140038461003d001e000805700ea002c0678009001a015400283991e1e06fc34984ed1cae00dc26a8199000e01cc047877f000635840c187b70352117c5ef400b80020034002829f002200540df84ed026e0cf4086860105ee0b0c0058dc11cae111402384431d2a015c00f80410332233c21d8d61126e11dc014400b802a0cf417b81370c0200140df8011005a002c034800d096a004c03a8017088a015c2b8801f0a8a219c52a8fe0802f013c43380a8802700b40058069001a12d4008829f1b3e003400284450026015c02380710ee6007a00ac001002200b40058069053e00340028dc71e1e0bec023801f1e2a219c74d40139b3e0bec74b4011800a02a4000802d001601a414f800d002218041068417001e022478740118002003400d802d001601a414f800500222ec417b80f51e1622bc74b4011800200b40058069053e003400780891e1603d417b833d1e1d00360048e8f00120014023801f015a0e642a2800d00ae3bc40df86931ca2004419e8a1505ee3bb403e889e802306fc7288057008e007c2a28eb9020202bc00780c90606027a006c001001200140568047003e1514222898309ba27644418b2f108e3bb40e1800301ba3bc2002c0010012004400f801306b612e410e82f71dce3bdc75d80051b7a14f4006400580023bdc00f80051d223be42a289c88027002400880690002007c7738ef7004e01746de40119dfa004c75d80111aba002477386930b7600540c682c9017e0dcc2e7823901420c2a00ac017006a0eac2308dbc8027002477380111aba005c012802d05ba002c0c68e9100d20f3c01a807508fd0046008818f1b790046010899300120044042829f00963bf45c985bb05ee180407a8ef8802300844c98efd0032022c34981050755002600a81cd0012004c008801d1dfa36f4015803b0046007c0008ef70a8a026c349842d1df2078c560800305ee1d5430f849880570024009801d002236f40358efd002a022c0828030803b002400883d5140a011c08e40158012004c00a8ebb0d42021200ac0090026181c0b4802a802700040d380cc8013002400980470065004e019801f002a0074008802f1b5a02146a58ec511b2260c009802306fe15f2017c011005e181c14f8a6305e2079a019c01500573bf41fb8eba802b073400e8011002a3bf46e380470442007c6b389e90fd60aec0114015803a00440158d2b1b7a00cc023801f0a06005401c81ff1b8500ce019803500ae23646ca4039891e0192015c1cd003a0044349842d0056022c01c806b00ae098c03f8023003e00f477c8e530f66357201ec693085a0af4313800e8073022c05b80670cd600c634984d0803b00046b080011e1e009400e83f7019d00760238007003d004600080110092008c13b801f006200e42228085003a3c3c0038d60803b00440248031003a359c0088049004609dc00f8545006200e422280850166015a00ec0010022012413b801f004615140188039088a021402b8007008a00f404d8069037e1a4c2768d39085a06646b1801d0006187c3aa8bdf093209c417b8414808b0044024802304ee007c0188039088a015c0df8680807b01dc01783bf0be617fc3728d62807301dc0248efd00923aec6ae804503f2005477c821f0f660bdc05f8e5280630044024805b022a3bf40b98011009204540128efd00b6021413b8023003e011477c822300622bbc437800f080e05da018c001072e01a400e800314de06cc3aa8118804b000477b4023807e011c748401d84460242008c3f7001200f43038efd088a05a4051837d08ce0a7c0858a630bee2dcc0c386708013000406686070062069c5cb830d053e298c0f4841f0662024c0fe40018022008c00a8019003a01340008ee71b7a357477e84cd0002013401c8ef9017601a47488a590a72002402b814900c6394c007872501a5008e04080b900220004026800900ae01c434880ab020a1b9200ec04d00023bf4026800900ae000403880391df2004400e8691015604140394011801202140008011009a3bf2008c04d007202d4026810f00d2002400080ff05fe0bf408682f7069a17c4008801f004601ec012800f025e23bc1384025809a00040364023809a) (q (ReplayFast.packedGroup 2 0x1e000800500060334188830d1cde3cdc0008003019a0c4402180051e7a12d4003800b1ba205446b7400b8002001c00180cd005a0024005800d06ee1f041548179032208c4099815f03a63de40f084db0bbe161c058400d824a000a005c001000e000c066800b005a0e0415483388017000400180cd0016) (ReplayFast.packedGroup 0 0x1c00080050006033400483111e41)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34856 : (runProg 6 (evenMask 217) (s34856,get4 s34856 0) p34856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5064,Z1018,Z1018⟩,⟨Z1920,Z5879,Z1920,Z1920⟩,⟨(R u113 Z2555 113),Z7090,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3832,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5215,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),(R Z6258 u35 35),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2876 119),Z7396,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z379,Z4773,Z379,Z379⟩,⟨Z1482,Z5358,Z1482,Z1482⟩,⟨Z2235,(R Z6572 u35 35),Z2235,Z2235⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7605 u19 19),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4951,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5544,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z6887,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3324⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3632,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1101 21),Z5100,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1951,(R Z5994 u35 35),Z1951,Z1951⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7138 u35 35),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R u89 Z1342 89),Z5256,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6315 u35 35) u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R (R Z7451 u59 59) u77 77),Z2962,Z2962⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4811,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1535 32),Z5394,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6688,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3157,(R (R Z7739 u35 35) u59 59),Z3157,Z3157⟩⟩,⟨⟨Z739,Z4976,Z739,Z739⟩,⟨Z1723,Z5669,Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R Z6936 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3378⟩⟩,⟨⟨⟨Z154,Z3684,Z154,Z154⟩,⟨(R Z1146 u85 85),Z5143,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1973,Z6063,Z1973,Z1973⟩,⟨Z2773,(R (R Z7298 u35 35) u77 77),Z2773,Z2773⟩⟩,⟨⟨Z308,Z4092,Z308,Z308⟩,⟨(R u89 Z1398 89),Z5274,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2165,(R Z6366 u35 35),Z2165,Z2165⟩,⟨Z2995,(R Z7496 u19 19),Z2995,Z2995⟩⟩,⟨⟨Z545,Z4912,Z545,Z545⟩,⟨(R u32 Z1577 32),Z5434,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,(R Z6779 u77 77),Z2311,Z2311⟩,⟨Z3205,(R Z7801 u59 59),Z3205,Z3205⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5001,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5748,Z1796,Z1796⟩,⟨(R u48 Z2458 48),(R Z6964 u19 19),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3437⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3756,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1215 32),Z5192,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2017 119),Z6114,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2822 119),(R Z7353 u35 35),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4720,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5306,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2202,(R Z6430 u19 19),Z2202,Z2202⟩,⟨(R Z3051 u115 115),(R Z7559 u59 59),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z599,Z4934,Z599,Z599⟩,⟨Z1624,Z5476,Z1624,Z1624⟩,⟨(R Z2344 u77 77),(R Z6811 u19 19),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3264⟩,⟨⟨(R Z930 u81 81),Z5034,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1866,Z5813,Z1866,Z1866⟩,⟨(R u112 Z2479 112),(R Z7036 u59 59),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,Z5069,Z1036,Z1036⟩,⟨Z1925,Z5934,Z1925,Z1925⟩,⟨(R Z2574 u116 116),(R Z7099 u19 19),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z262,Z3859,Z262,Z262⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5220,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6282,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R Z7404 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z395,Z4782,Z395,Z395⟩,⟨(R u89 Z1505 89),Z5368,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2239,Z6604,Z2239,Z2239⟩,⟨Z3135,(R Z7611 u19 19),Z3135,Z3135⟩⟩,⟨⟨(R Z693 u10 10),Z4957,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1652 96),Z5582,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z6894,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5107,Z1121,Z1121⟩,⟨Z1956,(R Z6022 u59 59),Z1956,Z1956⟩,⟨Z2749,(R Z7150 u59 59),Z2749,Z2749⟩⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨(R u74 Z1350 74),Z5261,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2130,(R Z6323 u77 77),Z2130,Z2130⟩,⟨Z2976,(R (R Z7466 u59 59) u77 77),Z2976,Z2976⟩⟩,⟨⟨(R u74 Z511 74),Z4849,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1549 96),Z5410,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6717,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3167,Z7751,Z3167,Z3167⟩⟩,⟨⟨Z744,Z4981,Z744,Z744⟩,⟨(R (R Z1737 u33 33) u50 50),Z5711,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6943 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3393⟩⟩,⟨⟨⟨Z164,Z3703,Z164,Z164⟩,⟨(R (R Z1173 u19 19) u55 55),Z5147,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1977,Z6076,Z1977,Z1977⟩,⟨Z2777,(R Z7307 u19 19),Z2777,Z2777⟩⟩,⟨⟨Z318,Z4172,Z318,Z318⟩,⟨(R u89 Z1402 89),Z5280,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u74 Z2169 74),Z6384,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3026,Z7523,Z3026,Z3026⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4922,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),Z5438,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R (R Z6791 u59 59) u77 77),Z2315,Z2315⟩,⟨Z3210,(R Z7825 u59 59),Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5007,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5760,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2463 48),(R Z6970 u19 19),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3761,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z5196,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,(R Z6134 u35 35),Z2021,Z2021⟩,⟨(R u119 Z2829 119),(R Z7363 u35 35),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z353,Z4742,Z353,Z353⟩,⟨(R u96 Z1446 96),Z5312,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,(R Z6448 u19 19),Z2218,Z2218⟩,⟨(R Z3075 u59 59),(R Z7589 u19 19),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z621,Z4938,Z621,Z621⟩,⟨(R u32 Z1632 32),Z5483,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R Z6817 u19 19),Z2348,Z2348⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z934 u81 81),Z5044,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1873,Z5834,Z1873,Z1873⟩,⟨(R u112 Z2483 112),Z7063,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u21 Z1044 21),Z5074,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1931,Z5954,Z1931,Z1931⟩,⟨(R u52 Z2645 52),(R (R Z7105 u19 19) u59 59),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z272,Z3864,Z272,Z272⟩,⟨(R Z1333 u10 10),Z5231,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z6292,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z7414 u19 19) u35 35) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z405,Z4802,Z405,Z405⟩,⟨(R u32 Z1521 32),Z5374,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6626,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3143,(R Z7617 u19 19),Z3143,Z3143⟩⟩,⟨⟨(R u74 Z714 74),Z4967,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1656 96),Z5603,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),(R Z6917 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5127,Z1138,Z1138⟩,⟨Z1960,Z6038,Z1960,Z1960⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7165 u59 59),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z297,Z3882,Z297,Z297⟩,⟨(R (R Z1381 u19 19) u25 25),Z5265,(R (R Z1381 u19 19) u25 25),(R (R Z1381 u19 19) u25 25)⟩,⟨(R Z2135 u73 73),(R Z6338 u77 77),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2985,(R Z7473 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z519,Z4900,Z519,Z519⟩,⟨(R u96 Z1559 96),Z5418,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R Z6729 u59 59),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,(R Z7768 u59 59),Z3182,Z3182⟩⟩,⟨⟨(R Z771 u77 77),Z4992,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1754,Z5724,Z1754,Z1754⟩,⟨(R u112 Z2432 112),(R Z6950 u35 35),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3399⟩⟩,⟨⟨⟨Z183,Z3710,Z183,Z183⟩,⟨Z1191,Z5167,Z1191,Z1191⟩,⟨Z2004,Z6092,Z2004,Z2004⟩,⟨Z2781,(R Z7322 u19 19),Z2781,Z2781⟩⟩,⟨⟨Z326,Z4240,Z326,Z326⟩,⟨Z1413,Z5284,Z1413,Z1413⟩,⟨(R u74 Z2177 74),Z6400,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3035,(R Z7531 u35 35),Z3035,Z3035⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5454,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z6799,Z2327,Z2327⟩,⟨(R Z3235 u55 55),(R Z7852 u59 59),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5019,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1845,Z5782,Z1845,Z1845⟩,⟨(R u48 Z2471 48),(R (R Z7007 u35 35) u59 59),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3452⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3810,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1236 96),Z5201,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z6162 u59 59),Z2030,Z2030⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7369 u35 35),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z359,Z4754,Z359,Z359⟩,⟨(R u96 Z1456 96),Z5340,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,Z6542,Z2226,Z2226⟩,⟨(R Z3103 u116 116),(R (R Z7595 u19 19) u59 59),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z628,Z4942,Z628,Z628⟩,⟨(R u32 Z1638 32),Z5504,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),(R Z6855 u35 35),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5055,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z5862,Z1899,Z1899⟩,⟨(R u113 Z2507 113),(R Z7072 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5089,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1943,(R Z5970 u77 77),Z1943,Z1943⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7130,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z281,Z3870,Z281,Z281⟩,⟨(R u89 Z1338 89),Z5242,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2076 112),(R (R Z6300 u19 19) u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7420 u19 19) u77 77),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4807,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1531 32),Z5379,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6652,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3152,(R (R Z7630 u19 19) u59 59),Z3152,Z3152⟩⟩,⟨⟨Z735,Z4971,Z735,Z735⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5649,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6930 u59 59),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨(R Z1142 u85 85),Z5139,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨Z2769,(R Z7172 u59 59),Z2769,Z2769⟩⟩,⟨⟨Z302,Z4012,Z302,Z302⟩,⟨Z1394,Z5269,Z1394,Z1394⟩,⟨(R Z2159 u10 10),(R Z6346 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2990,(R Z7491 u19 19),Z2990,Z2990⟩⟩,⟨⟨(R Z534 u9 9),Z4906,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1573 32),Z5430,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,(R Z6766 u19 19),Z2295,Z2295⟩,⟨Z3193,(R Z7781 u35 35),Z3193,Z3193⟩⟩,⟨⟨Z775,Z4996,Z775,Z775⟩,⟨Z1760,Z5743,Z1760,Z1760⟩,⟨(R u112 Z2436 112),Z6958,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3432⟩⟩,⟨⟨⟨Z187,Z3724,Z187,Z187⟩,⟨(R u32 Z1206 32),Z5184,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2013 119),Z6106,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2785,(R Z7327 u19 19),Z2785,Z2785⟩⟩,⟨⟨Z334,Z4536,Z334,Z334⟩,⟨(R u32 Z1425 32),Z5298,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2182 74),(R (R Z6416 u19 19) u35 35),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3046 u115 115),Z7545,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z591 u10 10),Z4930,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),Z5467,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z6805,Z2335,Z2335⟩,(R u119 Z3252 119)⟩,⟨⟨Z920,Z5029,Z920,Z920⟩,⟨Z1853,Z5807,Z1853,Z1853⟩,⟨(R u112 Z2475 112),Z7021,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3823,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1244 96),Z5209,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R Z6234 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u52 Z2853 52),Z7382,(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨Z372,Z4762,Z372,Z372⟩,⟨(R u21 Z1474 21),Z5353,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2230,Z6566,Z2230,Z2230⟩,⟨Z3109,(R (R Z7600 u19 19) u35 35),Z3109,Z3109⟩⟩,⟨⟨(R Z639 u9 9),Z4946,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1644 96),Z5511,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R Z6867 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3320⟩,⟨⟨(R u52 Z1005 52),Z5060,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1911,Z5867,Z1911,Z1911⟩,⟨(R u113 Z2518 113),(R (R Z7080 u59 59) u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1021,Z5065,Z1021,Z1021⟩,⟨Z1922,Z5883,Z1922,Z1922⟩,⟨(R u113 Z2556 113),(R Z7093 u59 59),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5217,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2048 48),Z6262,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2882,(R Z7397 u59 59),Z2882,Z2882⟩⟩,⟨⟨Z380,Z4774,Z380,Z380⟩,⟨(R u21 Z1486 21),Z5360,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2236,(R Z6582 u35 35),Z2236,Z2236⟩,⟨Z3132,(R Z7607 u19 19),Z3132,Z3132⟩⟩,⟨⟨Z679,Z4952,Z679,Z679⟩,⟨(R u96 Z1649 96),Z5545,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R Z6888 u19 19),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1102 21),Z5104,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1953,Z5998,Z1953,Z1953⟩,⟨(R u113 Z2724 113),(R Z7140 u35 35),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5258,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6318 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2965,(R (R Z7453 u35 35) u77 77),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4817,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1546 96),Z5397,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6708,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z7740 u35 35),Z3158,Z3158⟩⟩,⟨⟨Z740,Z4977,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z5704,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6937 u35 35) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3384⟩⟩,⟨⟨⟨Z158,Z3697,Z158,Z158⟩,⟨Z1147,Z5144,Z1147,Z1147⟩,⟨Z1974,(R Z6066 u35 35),Z1974,Z1974⟩,⟨Z2774,(R Z7300 u77 77),Z2774,Z2774⟩⟩,⟨⟨Z309,Z4100,Z309,Z309⟩,⟨(R u89 Z1399 89),Z5275,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2166 74),Z6370,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2996,(R Z7498 u19 19),Z2996,Z2996⟩⟩,⟨⟨Z548,Z4913,Z548,Z548⟩,⟨(R u32 Z1578 32),Z5435,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R (R Z6780 u19 19) u77 77),Z2312,Z2312⟩,⟨Z3206,(R Z7810 u59 59),Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5002,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u115 115),Z5749,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2459 48),(R Z6966 u19 19),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3439⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3758,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1216 32),Z5193,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,(R Z6118 u19 19),Z2018,Z2018⟩,⟨(R u119 Z2823 119),Z7355,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z349 u67 67),Z4732,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5308,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2212 u59 59),(R Z6432 u19 19),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3052,(R Z7564 u59 59),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z605 74),Z4935,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1628 32),Z5478,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2345 u77 77),(R Z6813 u19 19),(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z931 u81 81),Z5035,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1869 u116 116),Z5814,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2480 112),(R Z7053 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u116 116),Z5070,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1928,Z5942,Z1928,Z1928⟩,⟨(R u52 (R u51 Z2633 51) 52),(R Z7100 u19 19),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨Z1307,Z5224,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6284,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R Z7406 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z401,Z4789,Z401,Z401⟩,⟨(R (R Z1516 u77 77) u85 85),Z5371,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2240,Z6610,Z2240,Z2240⟩,⟨Z3138,(R Z7613 u19 19),Z3138,Z3138⟩⟩,⟨⟨(R Z694 u10 10),Z4958,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1653 96),Z5583,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),Z6896,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,Z5110,Z1133,Z1133⟩,⟨Z1957,(R Z6024 u59 59),Z1957,Z1957⟩,⟨Z2750,Z7153,Z2750,Z2750⟩⟩,⟨⟨Z294,Z3879,Z294,Z294⟩,⟨Z1351,Z5262,Z1351,Z1351⟩,⟨(R Z2131 u73 73),(R Z6324 u77 77),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2978,(R Z7469 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R u96 Z1556 96),Z5411,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R Z6718 u19 19),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,(R Z7752 u59 59),Z3179,Z3179⟩⟩,⟨⟨Z747,Z4983,Z747,Z747⟩,⟨Z1749,Z5712,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R (R Z6944 u59 59) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3394⟩⟩,⟨⟨⟨Z165,Z3704,Z165,Z165⟩,⟨Z1180,Z5152,Z1180,Z1180⟩,⟨Z1992,Z6082,Z1992,Z1992⟩,⟨Z2778,Z7313,Z2778,Z2778⟩⟩,⟨⟨Z320,Z4212,Z320,Z320⟩,⟨Z1403,Z5281,Z1403,Z1403⟩,⟨Z2170,Z6390,Z2170,Z2170⟩,⟨Z3029,Z7524,Z3029,Z3029⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4923,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),Z5439,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,(R Z6793 u19 19),Z2318,Z2318⟩,⟨Z3211,Z7826,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5013,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5771,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z6994,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3447⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3762,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1229 96),Z5197,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2022 119),Z6138,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2833 119),(R Z7365 u35 35),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z354,Z4746,Z354,Z354⟩,⟨(R u96 Z1450 96),Z5314,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,(R Z6534 u35 35),Z2219,Z2219⟩,⟨Z3081,(R Z7590 u19 19),Z3081,Z3081⟩⟩,⟨⟨Z622,Z4939,Z622,Z622⟩,⟨(R u32 Z1633 32),Z5499,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R Z6839 u35 35),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z967,Z5045,Z967,Z967⟩,⟨(R (R Z1894 u33 33) u53 53),Z5837,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2484 112),(R Z7066 u59 59),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5077,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1933,Z5956,Z1933,Z1933⟩,⟨(R u52 Z2646 52),(R Z7106 u19 19),(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨(R u89 Z1335 89),Z5233,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2071 112),(R Z6294 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7415 u19 19) u77 77),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u74 Z497 74),Z4803,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),Z5375,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6628,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3146,(R Z7624 u19 19),Z3146,Z3146⟩⟩,⟨⟨(R u74 Z715 74),Z4968,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1657 96),Z5610,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,Z6918,Z2401,Z2401⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,Z5128,Z1139,Z1139⟩,⟨Z1963,Z6040,Z1963,Z1963⟩,⟨(R (R Z2759 u50 50) u53 53),Z7166,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z298,Z3884,Z298,Z298⟩,⟨(R u89 Z1388 89),Z5266,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2136,(R Z6340 u77 77),Z2136,Z2136⟩,⟨Z2987,(R (R Z7481 u59 59) u77 77),Z2987,Z2987⟩⟩,⟨⟨Z522,Z4903,Z522,Z522⟩,⟨(R u96 Z1560 96),Z5422,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R Z6735 u19 19),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R (R Z7774 u35 35) u59 59),Z3184,Z3184⟩⟩,⟨⟨(R Z772 u77 77),Z4993,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1755,Z5727,Z1755,Z1755⟩,⟨(R u112 Z2433 112),Z6952,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3424⟩⟩,⟨⟨⟨Z184,Z3715,Z184,Z184⟩,⟨(R u119 Z1192 119),Z5173,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2006 119),(R Z6094 u59 59),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2782,(R (R Z7323 u19 19) u35 35),Z2782,Z2782⟩⟩,⟨⟨Z328,Z4276,Z328,Z328⟩,⟨(R u32 Z1414 32),Z5287,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2178 74),(R Z6410 u19 19),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3037,(R Z7532 u35 35),Z3037,Z3037⟩⟩,⟨⟨(R Z587 u10 10),Z4927,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1602 96),Z5455,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5020,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1846,Z5785,Z1846,Z1846⟩,⟨(R u112 Z2472 112),Z7017,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3813,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1238 96),Z5202,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R Z6164 u59 59),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7375 u59 59),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z360,Z4757,Z360,Z360⟩,⟨(R u96 Z1457 96),Z5342,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,Z6550,Z2227,Z2227⟩,⟨(R Z3104 u116 116),(R Z7596 u19 19),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z632,Z4943,Z632,Z632⟩,⟨(R u32 Z1640 32),Z5505,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2359 48),(R Z6861 u59 59),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3317⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5056,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1901,Z5864,Z1901,Z1901⟩,⟨(R u113 Z2508 113),(R (R Z7073 u35 35) u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z1946,Z5974,Z1946,Z1946⟩,⟨(R u113 Z2712 113),(R Z7135 u59 59),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z282,Z3871,Z282,Z282⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5247,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2083,(R Z6310 u77 77),Z2083,Z2083⟩,⟨Z2946,(R (R (R Z7421 u19 19) u59 59) u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z504 74),Z4808,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1532 32),Z5380,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6680,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3153,(R Z7631 u19 19),Z3153,Z3153⟩⟩,⟨⟨Z736,Z4972,Z736,Z736⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5653,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),Z6931,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3359⟩⟩,⟨⟨⟨Z146,Z3677,Z146,Z146⟩,⟨(R Z1143 u85 85),Z5140,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1970,Z6048,Z1970,Z1970⟩,⟨Z2770,(R Z7293 u77 77),Z2770,Z2770⟩⟩,⟨⟨Z303,Z4056,Z303,Z303⟩,⟨Z1395,Z5270,Z1395,Z1395⟩,⟨(R Z2161 u10 10),(R Z6348 u77 77),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2991,(R (R Z7492 u19 19) u35 35),Z2991,Z2991⟩⟩,⟨⟨(R Z536 u9 9),Z4907,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1574 32),Z5431,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2302,(R Z6770 u35 35),Z2302,Z2302⟩,⟨Z3201,(R (R Z7789 u35 35) u59 59),Z3201,Z3201⟩⟩,⟨⟨Z777,Z4997,Z777,Z777⟩,⟨Z1761,Z5744,Z1761,Z1761⟩,⟨(R u112 Z2437 112),(R Z6961 u19 19),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3433⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3733,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1209 32),Z5185,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6108,Z2014,Z2014⟩,⟨Z2786,(R Z7329 u19 19),Z2786,Z2786⟩⟩,⟨⟨Z335,Z4560,Z335,Z335⟩,⟨(R u32 Z1426 32),Z5303,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R Z6418 u19 19),Z2183,Z2183⟩,⟨(R Z3047 u115 115),Z7547,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 Z593 74),Z4931,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1606 96),Z5468,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R Z6808 u19 19),Z2338,Z2338⟩,(R u119 Z3254 119)⟩,⟨⟨Z923,Z5030,Z923,Z923⟩,⟨Z1857,Z5809,Z1857,Z1857⟩,⟨(R u112 Z2476 112),(R Z7029 u59 59),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z5211,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z6238,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2864 u55 55),(R Z7390 u59 59),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z375,Z4763,Z375,Z375⟩,⟨Z1476,Z5355,Z1476,Z1476⟩,⟨Z2231,Z6568,Z2231,Z2231⟩,⟨Z3115,(R (R Z7602 u19 19) u35 35),Z3115,Z3115⟩⟩,⟨⟨(R Z640 u9 9),Z4947,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1645 96),Z5537,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z6868,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3321⟩,⟨⟨(R Z1010 u19 19),Z5061,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1912,Z5870,Z1912,Z1912⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7082 u19 19),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨Z1923,(R Z5895 u77 77),Z1923,Z1923⟩,⟨(R u113 Z2557 113),(R Z7097 u19 19),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z258,Z3849,Z258,Z258⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5218,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2050 48),Z6266,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u116 116),(R (R Z7398 u19 19) u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z385,Z4775,Z385,Z385⟩,⟨(R Z1489 u25 25),Z5363,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2237,(R (R Z6594 u35 35) u59 59),Z2237,Z2237⟩,⟨Z3133,(R Z7609 u19 19),Z3133,Z3133⟩⟩,⟨⟨Z680,Z4953,Z680,Z680⟩,⟨(R u96 Z1650 96),Z5546,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z6891,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1105 21),Z5105,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1954,Z6010,Z1954,Z1954⟩,⟨Z2734,(R Z7142 u35 35),Z2734,Z2734⟩⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨(R u74 Z1347 74),Z5259,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6320 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7454 u35 35) u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4828,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1547 96),Z5403,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),(R Z6712 u59 59),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3163,(R Z7746 u59 59),Z3163,Z3163⟩⟩,⟨⟨Z741,Z4978,Z741,Z741⟩,⟨(R (R Z1735 u33 33) u50 50),Z5706,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6939 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3385⟩⟩,⟨⟨⟨Z159,Z3699,Z159,Z159⟩,⟨Z1148,Z5145,Z1148,Z1148⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨Z2775,(R Z7304 u77 77),Z2775,Z2775⟩⟩,⟨⟨Z310,Z4124,Z310,Z310⟩,⟨(R u89 Z1400 89),Z5277,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2167,Z6372,Z2167,Z2167⟩,⟨Z2997,(R (R Z7499 u19 19) u59 59),Z2997,Z2997⟩⟩,⟨⟨Z557,Z4916,Z557,Z557⟩,⟨(R u32 Z1579 32),Z5436,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,(R (R Z6784 u35 35) u77 77),Z2313,Z2313⟩,⟨Z3207,(R Z7815 u59 59),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5004,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5750,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),(R Z6968 u19 19),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3443⟩⟩,⟨⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u32 Z1218 32),Z5194,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2019 119),(R Z6120 u19 19),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2827 119),(R Z7360 u59 59),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4733,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z5309,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2214 u35 35) u59 59),(R Z6440 u19 19),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨(R u52 Z3067 52),(R Z7566 u59 59),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u74 Z606 74),Z4936,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1629 32),Z5479,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2346 u77 77),(R Z6815 u19 19),(R Z2346 u77 77),(R Z2346 u77 77)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z932 u81 81),Z5036,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1870 u116 116),Z5815,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2481 112),(R Z7055 u19 19),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1040 u116 116),Z5071,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1929,Z5950,Z1929,Z1929⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z7102 u19 19),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R (R Z1328 u10 10) u25 25),Z5225,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2065 112),(R Z6286 u59 59),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7409 u59 59) u77 77),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z403,Z4799,Z403,Z403⟩,⟨Z1519,Z5372,Z1519,Z1519⟩,⟨Z2241,Z6620,Z2241,Z2241⟩,⟨Z3139,(R Z7615 u19 19),Z3139,Z3139⟩⟩,⟨⟨Z695,Z4960,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5586,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),(R Z6899 u59 59),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3333⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3663,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1134,Z5116,Z1134,Z1134⟩,⟨Z1958,Z6026,Z1958,Z1958⟩,⟨Z2754,(R Z7156 u59 59),Z2754,Z2754⟩⟩,⟨⟨Z295,Z3880,Z295,Z295⟩,⟨(R u74 Z1353 74),Z5263,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2133 u73 73),(R Z6330 u77 77),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2979,(R Z7471 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z517,Z4868,Z517,Z517⟩,⟨(R u96 Z1557 96),Z5414,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R Z6722 u35 35),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,Z7753,Z3180,Z3180⟩⟩,⟨⟨Z748,Z4985,Z748,Z748⟩,⟨Z1750,Z5720,Z1750,Z1750⟩,⟨(R u112 Z2430 112),(R Z6946 u19 19),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3395⟩⟩,⟨⟨⟨Z179,Z3706,Z179,Z179⟩,⟨(R u119 Z1181 119),Z5160,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1999 u35 35),Z6084,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2779,(R Z7318 u59 59),Z2779,Z2779⟩⟩,⟨⟨Z321,Z4216,Z321,Z321⟩,⟨Z1406,Z5282,Z1406,Z1406⟩,⟨(R u74 Z2171 74),(R Z6394 u59 59),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3031,(R Z7529 u59 59),Z3031,Z3031⟩⟩,⟨⟨(R Z563 u67 67),Z4924,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1599 96),Z5440,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,(R Z6797 u35 35),Z2319,Z2319⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z7832 u59 59),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨Z883,Z5016,Z883,Z883⟩,⟨(R u52 Z1832 52),Z5776,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u48 Z2466 48),(R Z6999 u59 59),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3763,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1232 96),Z5198,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2023 119),Z6140,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7367 u35 35),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z356,Z4751,Z356,Z356⟩,⟨(R u96 Z1451 96),Z5327,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z6538,Z2223,Z2223⟩,⟨(R Z3100 u116 116),(R Z7592 u19 19),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z626,Z4940,Z626,Z626⟩,⟨(R u32 Z1635 32),Z5501,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2350 48),(R Z6846 u59 59),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5046,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5849,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R Z7068 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5078,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1934,Z5958,Z1934,Z1934⟩,⟨(R u52 Z2647 52),(R Z7128 u35 35),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5236,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2073 112),(R Z6296 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R (R Z7416 u19 19) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z498 74),Z4804,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1523 32),Z5376,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),(R Z6648 u59 59),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,(R (R Z7625 u19 19) u59 59),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z716 74),Z4969,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1658 96),Z5611,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z6919 u19 19),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨Z1966,(R Z6042 u77 77),Z1966,Z1966⟩,⟨Z2763,(R Z7170 u59 59),Z2763,Z2763⟩⟩,⟨⟨Z299,Z3885,Z299,Z299⟩,⟨(R u89 Z1389 89),Z5267,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2144,(R (R Z6342 u59 59) u77 77),Z2144,Z2144⟩,⟨Z2988,(R (R Z7486 u59 59) u77 77),Z2988,Z2988⟩⟩,⟨⟨Z531,Z4904,Z531,Z531⟩,⟨(R u96 Z1561 96),Z5427,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6741,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3189,(R Z7777 u35 35),Z3189,Z3189⟩⟩,⟨⟨(R Z773 u77 77),Z4994,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1756,Z5733,Z1756,Z1756⟩,⟨(R u112 Z2434 112),Z6954,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3425⟩⟩,⟨⟨⟨Z185,Z3716,Z185,Z185⟩,⟨(R u119 Z1193 119),Z5178,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2007,Z6098,Z2007,Z2007⟩,⟨Z2783,(R Z7324 u19 19),Z2783,Z2783⟩⟩,⟨⟨Z329,Z4320,Z329,Z329⟩,⟨(R u32 Z1419 32),Z5290,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2180 74),(R (R Z6414 u19 19) u35 35),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3041,(R (R Z7537 u35 35) u59 59),Z3041,Z3041⟩⟩,⟨⟨(R Z588 u10 10),Z4928,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1603 96),Z5459,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z6803,Z2332,Z2332⟩,(R u119 Z3248 119)⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5021,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1848,Z5788,Z1848,Z1848⟩,⟨(R u112 Z2473 112),Z7019,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3816,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1241 96),Z5203,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z6166,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7378,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z365,Z4758,Z365,Z365⟩,⟨(R u96 Z1458 96),Z5344,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,Z6560,Z2228,Z2228⟩,⟨Z3105,(R (R Z7597 u19 19) u35 35),Z3105,Z3105⟩⟩,⟨⟨Z633,Z4944,Z633,Z633⟩,⟨(R u32 Z1642 32),Z5506,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z6864,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3318⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5057,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1905,Z5865,Z1905,Z1905⟩,⟨(R u113 Z2509 113),(R Z7075 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1098 21),Z5093,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1948,(R Z5978 u19 19),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z7136,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3872,Z283,Z283⟩,⟨(R u89 Z1340 89),Z5248,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2084,(R Z6312 u77 77),Z2084,Z2084⟩,⟨Z2958,(R (R Z7422 u19 19) u77 77),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z505 74),Z4809,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1533 32),Z5381,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),(R Z6684 u59 59),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3155,(R (R Z7632 u19 19) u59 59),Z3155,Z3155⟩⟩,⟨⟨Z737,Z4973,Z737,Z737⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),(R Z6932 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3372⟩⟩,⟨⟨⟨Z152,Z3679,Z152,Z152⟩,⟨(R Z1144 u85 85),Z5141,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1971,(R Z6050 u19 19),Z1971,Z1971⟩,⟨Z2771,(R (R Z7294 u19 19) u77 77),Z2771,Z2771⟩⟩,⟨⟨Z305,Z4060,Z305,Z305⟩,⟨Z1396,Z5271,Z1396,Z1396⟩,⟨(R Z2162 u10 10),(R Z6350 u19 19),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2993,(R Z7493 u19 19),Z2993,Z2993⟩⟩,⟨⟨(R Z538 u9 9),Z4910,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1575 32),Z5432,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,Z6772,Z2305,Z2305⟩,⟨Z3202,(R (R Z7794 u35 35) u59 59),Z3202,Z3202⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4999,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1762,Z5745,Z1762,Z1762⟩,⟨(R u48 Z2456 48),(R (R Z6962 u19 19) u35 35),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3434⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3735,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1210 32),Z5186,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2015 119),(R Z6110 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2815 119),(R (R Z7330 u19 19) u59 59),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z346,Z4576,Z346,Z346⟩,⟨(R u32 Z1430 32),Z5304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,(R Z6420 u19 19),Z2189,Z2189⟩,⟨(R Z3049 u115 115),(R Z7550 u59 59),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z594 74),Z4932,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1607 96),Z5469,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,(R (R Z6809 u19 19) u35 35),Z2342,Z2342⟩,(R u119 Z3255 119)⟩,⟨⟨Z924,Z5031,Z924,Z924⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨(R u112 Z2477 112),(R Z7034 u59 59),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1281 89),Z5212,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2044 48),(R Z6242 u19 19),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2869 119),Z7391,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z377,Z4765,Z377,Z377⟩,⟨(R u21 Z1480 21),Z5356,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2232,(R Z6569 u35 35),Z2232,Z2232⟩,⟨Z3121,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3121,Z3121⟩⟩,⟨⟨(R Z643 u9 9),Z4949,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1646 96),Z5542,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z6883 u59 59),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3322⟩,⟨⟨Z1016,Z5062,Z1016,Z1016⟩,⟨Z1918,Z5871,Z1918,Z1918⟩,⟨(R u113 Z2553 113),(R Z7086 u35 35),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3564,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1027,Z5068,Z1027,Z1027⟩,⟨Z1924,Z5915,Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R (R Z7098 u19 19) u35 35),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5219,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),Z6274,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R Z7401 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z391,Z4779,Z391,Z391⟩,⟨(R u89 Z1499 89),Z5365,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2238,(R (R Z6596 u35 35) u59 59),Z2238,Z2238⟩,⟨Z3134,(R (R Z7610 u19 19) u59 59),Z3134,Z3134⟩⟩,⟨⟨(R Z692 u10 10),Z4956,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1651 96),Z5548,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z6893,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3327⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3639,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨Z1955,Z6020,Z1955,Z1955⟩,⟨Z2748,(R (R Z7143 u35 35) u59 59),Z2748,Z2748⟩⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,⟨Z1348,Z5260,Z1348,Z1348⟩,⟨Z2110,(R Z6322 u77 77),Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7459 u35 35) u59 59) u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4839,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z5405,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),(R Z6716 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7749,Z3165,Z3165⟩⟩,⟨⟨Z742,Z4979,Z742,Z742⟩,⟨(R (R Z1736 u33 33) u50 50),Z5707,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6941 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3392⟩⟩,⟨⟨⟨Z160,Z3701,Z160,Z160⟩,⟨(R u21 Z1162 21),Z5146,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1976,Z6074,Z1976,Z1976⟩,⟨Z2776,(R (R Z7305 u59 59) u77 77),Z2776,Z2776⟩⟩,⟨⟨Z317,Z4148,Z317,Z317⟩,⟨(R u89 Z1401 89),Z5278,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2168,Z6374,Z2168,Z2168⟩,⟨Z2998,(R Z7500 u19 19),Z2998,Z2998⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4921,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z5437,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R Z6786 u77 77),Z2314,Z2314⟩,⟨Z3208,(R Z7817 u59 59),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5006,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5751,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),(R (R Z6969 u19 19) u59 59),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z5195,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2020 119),Z6130,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2828 119),Z7361,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4736,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z5310,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R Z6446 u19 19),Z2217,Z2217⟩,⟨Z3068,(R (R Z7588 u19 19) u35 35),Z3068,Z3068⟩⟩,⟨⟨Z616,Z4937,Z616,Z616⟩,⟨(R u32 Z1631 32),Z5480,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2347 u77 77),(R (R Z6816 u19 19) u59 59),(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z933 u81 81),Z5042,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨(R u112 Z2482 112),Z7060,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3596,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z1041 u116 116),Z5072,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1930,Z5951,Z1930,Z1930⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z7104 u19 19),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨(R (R Z1330 u10 10) u25 25),Z5230,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2067 112),Z6290,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),(R (R Z7413 u19 19) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z404,Z4800,Z404,Z404⟩,⟨(R u32 Z1520 32),Z5373,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,(R Z6624 u59 59),Z2242,Z2242⟩,⟨Z3141,(R (R Z7616 u19 19) u59 59),Z3141,Z3141⟩⟩,⟨⟨(R Z697 u10 10),Z4966,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1655 96),Z5588,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z6900,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3335⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3665,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1137,Z5122,Z1137,Z1137⟩,⟨Z1959,Z6030,Z1959,Z1959⟩,⟨(R (R Z2756 u50 50) u53 53),Z7157,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1360,Z5264,Z1360,Z1360⟩,⟨(R Z2134 u73 73),(R Z6332 u77 77),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2984,(R (R Z7472 u59 59) u77 77),Z2984,Z2984⟩⟩,⟨⟨Z518,Z4875,Z518,Z518⟩,⟨(R u96 Z1558 96),Z5417,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6724,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R Z7761 u59 59),Z3181,Z3181⟩⟩,⟨⟨Z749,Z4991,Z749,Z749⟩,⟨Z1752,Z5723,Z1752,Z1752⟩,⟨(R u112 Z2431 112),Z6949,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3397⟩⟩,⟨⟨⟨Z182,Z3708,Z182,Z182⟩,⟨(R u119 Z1184 119),Z5164,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6090,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2780,Z7319,Z2780,Z2780⟩⟩,⟨⟨Z322,Z4236,Z322,Z322⟩,⟨Z1411,Z5283,Z1411,Z1411⟩,⟨(R u74 Z2172 74),Z6398,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3032,Z7530,Z3032,Z3032⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4925,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1600 96),Z5442,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z6798,Z2326,Z2326⟩,⟨(R Z3234 u59 59),(R Z7848 u59 59),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z894,Z5018,Z894,Z894⟩,⟨(R u52 Z1834 52),Z5781,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u48 Z2468 48),Z7000,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3764,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1235 96),Z5199,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,Z6160,Z2025,Z2025⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7368 u35 35) u59 59),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z357,Z4753,Z357,Z357⟩,⟨(R u96 Z1452 96),Z5337,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,Z6540,Z2224,Z2224⟩,⟨Z3101,(R Z7594 u19 19),Z3101,Z3101⟩⟩,⟨⟨Z627,Z4941,Z627,Z627⟩,⟨(R u32 Z1636 32),Z5503,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),(R (R Z6854 u35 35) u59 59),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5053,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5859,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R (R Z7069 u19 19) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5083,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨(R u52 Z2648 52),Z7129,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z277,Z3869,Z277,Z277⟩,⟨(R u89 Z1337 89),Z5237,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2074 112),(R (R Z6298 u19 19) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7418 u19 19) u77 77),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u74 Z500 74),Z4805,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1530 32),Z5377,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z6650,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,(R Z7626 u19 19),Z3150,Z3150⟩⟩,⟨⟨(R Z721 u77 77),Z4970,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5624,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),Z6925,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,Z5138,Z1141,Z1141⟩,⟨Z1968,(R Z6044 u77 77),Z1968,Z1968⟩,⟨Z2764,Z7171,Z2764,Z2764⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u89 Z1390 89),Z5268,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2158 u10 10),(R (R Z6344 u59 59) u77 77),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2989,(R (R Z7488 u59 59) u77 77),Z2989,Z2989⟩⟩,⟨⟨(R Z533 u9 9),Z4905,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1572,Z5429,Z1572,Z1572⟩,⟨(R u112 Z2287 112),(R Z6746 u59 59),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3192,(R (R Z7780 u35 35) u59 59),Z3192,Z3192⟩⟩,⟨⟨(R Z774 u77 77),Z4995,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1759,Z5738,Z1759,Z1759⟩,⟨(R u112 Z2435 112),(R Z6957 u59 59),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3427⟩⟩,⟨⟨⟨Z186,Z3719,Z186,Z186⟩,⟨(R Z1195 u85 85),Z5183,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2009 119),Z6100,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2784,(R Z7325 u19 19),Z2784,Z2784⟩⟩,⟨⟨Z330,Z4384,Z330,Z330⟩,⟨(R u32 Z1420 32),Z5293,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2181 74),(R (R Z6415 u19 19) u35 35),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3044,(R Z7544 u59 59),Z3044,Z3044⟩⟩,⟨⟨Z590,Z4929,Z590,Z590⟩,⟨(R u96 Z1604 96),Z5460,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R Z6804 u59 59),Z2333,Z2333⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5028,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1851,Z5801,Z1851,Z1851⟩,⟨(R u112 Z2474 112),(R Z7020 u59 59),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3817,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1242 96),Z5205,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z6168,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R Z7381 u59 59),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4760,Z366,Z366⟩,⟨Z1466,Z5346,Z1466,Z1466⟩,⟨Z2229,(R Z6562 u59 59),Z2229,Z2229⟩,⟨Z3108,(R (R Z7598 u19 19) u35 35),Z3108,Z3108⟩⟩,⟨⟨Z634,Z4945,Z634,Z634⟩,⟨(R u96 Z1643 96),Z5508,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6866,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3319⟩,⟨⟨Z989,Z5058,Z989,Z989⟩,⟨Z1906,Z5866,Z1906,Z1906⟩,⟨(R u113 Z2515 113),(R Z7079 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1099 21),Z5097,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1950,Z5990,Z1950,Z1950⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7137 u35 35),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5253,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6314 u35 35) u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2959,(R Z7446 u77 77),Z2959,Z2959⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4810,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5389,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6686,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3156,(R Z7734 u35 35),Z3156,Z3156⟩⟩,⟨⟨Z738,Z4974,Z738,Z738⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R (R Z6933 u19 19) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3375⟩⟩,⟨⟨⟨Z153,Z3680,Z153,Z153⟩,⟨(R Z1145 u85 85),Z5142,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1972,Z6062,Z1972,Z1972⟩,⟨Z2772,(R Z7297 u77 77),Z2772,Z2772⟩⟩,⟨⟨Z306,Z4068,Z306,Z306⟩,⟨(R u89 Z1397 89),Z5272,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2164,Z6362,Z2164,Z2164⟩,⟨Z2994,(R Z7494 u19 19),Z2994,Z2994⟩⟩,⟨⟨Z544,Z4911,Z544,Z544⟩,⟨(R u32 Z1576 32),Z5433,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,(R Z6777 u59 59),Z2310,Z2310⟩,⟨Z3203,(R (R Z7796 u35 35) u59 59),Z3203,Z3203⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5000,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1763,Z5746,Z1763,Z1763⟩,⟨(R u48 Z2457 48),(R Z6963 u19 19),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3436⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3741,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1212 32),Z5189,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,(R Z6112 u77 77),Z2016,Z2016⟩,⟨(R u119 Z2821 119),(R Z7331 u19 19),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4620,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z5305,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2193,(R Z6422 u19 19),Z2193,Z2193⟩,⟨(R Z3050 u115 115),Z7551,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z595 74),Z4933,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1608 96),Z5470,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u77 77),(R Z6810 u19 19),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3260⟩,⟨⟨Z927,Z5033,Z927,Z927⟩,⟨(R Z1865 u116 116),Z5811,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2478 112),Z7035,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1284 89),Z5213,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2045 48),Z6254,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2870 119),(R Z7395 u59 59),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z378,Z4769,Z378,Z378⟩,⟨(R u21 Z1481 21),Z5357,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2233,(R Z6570 u35 35),Z2233,Z2233⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7604 u19 19) u35 35),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4950,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1647 96),Z5543,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z6886 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3323⟩,⟨⟨Z1017,Z5063,Z1017,Z1017⟩,⟨Z1919,Z5872,Z1919,Z1919⟩,⟨(R u113 Z2554 113),Z7088,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34856 ok34856)
