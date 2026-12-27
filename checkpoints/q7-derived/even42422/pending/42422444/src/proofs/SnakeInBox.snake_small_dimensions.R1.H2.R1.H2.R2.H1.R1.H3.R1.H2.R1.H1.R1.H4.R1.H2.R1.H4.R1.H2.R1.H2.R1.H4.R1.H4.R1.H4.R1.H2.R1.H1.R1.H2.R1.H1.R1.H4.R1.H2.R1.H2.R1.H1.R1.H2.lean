import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s26498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848738104918074) (lf 57349) (lf 57349)) (node (lf 33538661834789) (lf 7748524301755060109326) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369941) (lf 9002902928456405270596) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 81605370723245044522893318) (lf 6420151563962208682000) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094124085) (lf 9076680872263355498518) (lf 4094124085) (lf 4094124085)) (lf 1639371844329504812) (lf 3342709)) (node (node (lf 120409073901723) (lf 1126034055919255668) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459212463857246212) (lf 9224434971037418749978) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1144050661371822262) (lf 1080953530968047640)) (node (node (lf 12416524453) (lf 945830694042025992) (lf 12416524453) (lf 12416524453)) (node (lf 185823505596499) (lf 1126007667169984550) (lf 185823505596499) (lf 185823505596499)) (lf 3285391) (lf 1134999476013858856))) (node (node (node (lf 2617434119) (lf 1144024267454660680) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 9224317870850037137422) (lf 65424633258007) (lf 65424633258007)) (node (lf 761945) (lf 9224480030123436720196) (lf 761945) (lf 761945)) (lf 3342663)) (node (node (lf 11879456905) (lf 6862999529118679597084) (lf 11879456905) (lf 11879456905)) (node (lf 16980091061) (lf 9076861016248450646038) (lf 16980091061) (lf 16980091061)) (lf 8523735119) (lf 3473789)) (node (node (lf 10551681742394114621454) (lf 675614714251886600) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 117661570228418) (lf 882795691481907236) (lf 117661570228418) (lf 117661570228418)) (lf 13946306041455445753914) (lf 963859940924637212)) (node (node (lf 11879686309) (lf 5682272792713718054926) (lf 11879686309) (lf 11879686309)) (node (lf 16443416773) (lf 1098993765584617510) (lf 16443416773) (lf 16443416773)) (lf 3211543) (lf 819750800632234030))) (node (node (node (lf 109962438312073) (lf 1117005968225271886) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825639449) (lf 693636813369327638) (lf 3825639449) (lf 3825639449)) (node (lf 1876165) (lf 1098987168515080262) (lf 1876165) (lf 1876165)) (lf 3277139)) (node (node (lf 47832446984199) (lf 8043618185729653817398) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819325103) (lf 84667361706010) (lf 12819325103) (lf 12819325103)) (lf 2007157) (lf 810737552788455440)) (node (node (lf 270361) (lf 7748371176069194350600) (lf 270361) (lf 270361)) (node (lf 44535388921925) (lf 9076689887159191650340) (lf 44535388921925) (lf 44535388921925)) (lf 2072701) (lf 900827138461597726)) (node (node (lf 91277957943850287122137102) (lf 693632415322816526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16577650887) (lf 107759522054194) (lf 16577650887) (lf 16577650887)) (lf 3408159) (lf 819754099167117364))) (node (node (node (lf 11611119761) (lf 1117010366271782998) (lf 11611119761) (lf 11611119761)) (node (lf 1531963) (lf 82470754369558) (lf 1531963) (lf 1531963)) (node (lf 16712081609) (lf 1126034055449444426) (lf 16712081609) (lf 16712081609)) (lf 3514795)) (node (node (lf 12416393353) (lf 1107975676205760545) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 9076680874462378754074) (lf 1564849) (lf 1564849)) (lf 9150688575524852891828) (lf 878296495538143256)) (node (node (lf 30239724216359) (lf 74771757154312) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920481182758518798) (lf 107756703334438) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 14093889002893308969022) (lf 783718705078321192)) (node (node (lf 11879702701) (lf 1107963581577871374) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 115456103563314) (lf 51133398212635) (lf 51133398212635)) (lf 3195179) (lf 918834390481076278)))) (node (node (node (node (lf 1597579) (lf 981891933633462330) (lf 1597579) (lf 1597579)) (node (lf 11363716799950966136868) (lf 9076689875064563744782) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8389369885) (lf 107759522103364) (lf 8389369885) (lf 8389369885)) (lf 3408193)) (node (node (lf 927828394321764490) (lf 6420178589958019465240) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094074925) (lf 8707754997987748134934) (lf 4094074925) (lf 4094074925)) (lf 139104396091565) (lf 3506553)) (node (node (lf 981886983818403978) (lf 639585917232857096) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1026937276964839618) (lf 9224470999834437779482) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13872528070710259515448) (lf 878288799225069596)) (node (node (lf 828759099802157192) (lf 1107960283043282952) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1089990970954113218) (lf 108859033698342) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3350935) (lf 819749701120606252))) (node (node (node (lf 22541666230281) (lf 963882483530252364) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802102669463) (lf 9224434964440348983310) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925349) (lf 1098987168514785350) (lf 1925349) (lf 1925349)) (lf 3244363)) (node (node (lf 14295670937) (lf 9298113862040845713436) (lf 14295670937) (lf 14295670937)) (node (lf 1564735) (lf 9076897045045469675542) (lf 1564735) (lf 1564735)) (lf 1974385) (lf 3383707)) (node (node (lf 87421577519247) (lf 9076473698983914684424) (lf 87421577519247) (lf 87421577519247)) (node (lf 48933166948361) (lf 1125990074983792676) (lf 48933166948361) (lf 48933166948361)) (lf 140204713140443) (lf 1080971123422527516)) (node (node (lf 130304812884133) (lf 7231799294908138962958) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426781003847) (lf 1099008059235991590) (lf 65426781003847) (lf 65426781003847)) (lf 3424537) (lf 900827139535339566))) (node (node (node (lf 122891) (lf 1144027568137027662) (lf 122891) (lf 122891)) (node (lf 8120639513) (lf 738672805616582678) (lf 8120639513) (lf 8120639513)) (node (lf 15906676901) (lf 9224471024023693590598) (lf 15906676901) (lf 15906676901)) (lf 3424597)) (node (node (lf 118208171548823) (lf 9298113888429124780108) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 1098962979258679322) (lf 12819292319) (lf 12819292319)) (lf 68727329169461) (lf 927831143100301328)) (node (node (lf 29140078370853) (lf 74770146443272) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947140) (lf 1107975676206071844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 114852675792889672658288700) (lf 927848736225869854)) (node (node (lf 104465417232526) (lf 738668407570071566) (lf 104465417232526) (lf 104465417232526)) (node (lf 1108003719927611542) (lf 108856617779250) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522847) (lf 927848737702264884))) (node (node (node (lf 94568470151306) (lf 1080983770423492698) (lf 94568470151306) (lf 94568470151306)) (node (lf 3959840795) (lf 882787994900512790) (lf 3959840795) (lf 3959840795)) (node (lf 136355549839560) (lf 1098993765584846930) (lf 136355549839560) (lf 136355549839560)) (lf 3244397)) (node (node (lf 50029859676187) (lf 7382286369) (lf 50029859676187) (lf 50029859676187)) (node (lf 104466222612656) (lf 891797395997245466) (lf 104466222612656) (lf 104466222612656)) (lf 69827109511255) (lf 819744752580083736)) (node (node (lf 3691372583) (lf 1107960283043086344) (lf 3691372583) (lf 3691372583)) (node (lf 5436465225) (lf 129749620244518) (lf 5436465225) (lf 5436465225)) (lf 17114783935) (lf 900812295390167080)) (node (node (lf 11879686313) (lf 78070292037646) (lf 11879686313) (lf 11879686313)) (node (lf 67626072629275) (lf 129749754937394) (lf 67626072629275) (lf 67626072629275)) (lf 3326251) (lf 954863187500105782)))) (node (node (node (node (lf 4630814725) (lf 1144016570873266234) (lf 4630814725) (lf 4630814725)) (node (lf 16443220149) (lf 78072708153358) (lf 16443220149) (lf 16443220149)) (node (lf 1794207) (lf 9224317900536851087428) (lf 1794207) (lf 1794207)) (lf 3522881)) (node (node (lf 1187857) (lf 7895981166252251250712) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 82470754664470) (lf 8389107757) (lf 8389107757)) (lf 9298240007368016167084) (lf 3244411)) (node (node (lf 10478164998020239958042) (lf 7748272096877392019464) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4899528711) (lf 891802890870767652) (lf 4899528711) (lf 4899528711)) (lf 16712130745) (lf 878301993364799516)) (node (node (lf 163831125213194) (lf 1062924286232985608) (lf 163831125213194) (lf 163831125213194)) (node (lf 64327135158341) (lf 115454224449574) (lf 64327135158341) (lf 64327135158341)) (lf 3547567) (lf 927848737165393964))) (node (node (node (lf 79791760605869319544422404) (lf 1144026466477916236) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135252279746710) (lf 9224470993237368012814) (lf 135252279746710) (lf 135252279746710)) (node (lf 1990891) (lf 945864780781600838) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 14228553880) (lf 8043591150937750011934) (lf 14228553880) (lf 14228553880)) (node (lf 8523341883) (lf 738675006250450970) (lf 8523341883) (lf 8523341883)) (lf 16175177905) (lf 3506559)) (node (node (lf 12819095707) (lf 7748326140072920563720) (lf 12819095707) (lf 12819095707)) (node (lf 13490512009) (lf 882795694300626980) (lf 13490512009) (lf 13490512009)) (lf 140204578660539) (lf 756694358199435294)) (node (node (lf 1433647) (lf 675618016813301774) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 135247849963558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244315) (lf 927848737299611694))) (node (node (node (lf 614411) (lf 1080980469741125716) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 9076536757075279380502) (lf 16711622839) (lf 16711622839)) (node (lf 974959) (lf 1108000964973576266) (lf 974959) (lf 974959)) (lf 3359067)) (node (node (lf 117659959279767) (lf 1107967979624341526) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325151) (lf 891797393312727066) (lf 17114325151) (lf 17114325151)) (lf 1675407238955171892) (lf 1080953530431176720)) (node (node (lf 1315075283132653572) (lf 945830694041731080) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1695823) (lf 9224317882944665042980) (lf 1695823) (lf 1695823)) (lf 139105000128700) (lf 963877533244899358)) (node (node (lf 3288719401) (lf 78068681326606) (lf 3288719401) (lf 3288719401)) (node (lf 5973401625) (lf 1098987168514752562) (lf 5973401625) (lf 5973401625)) (lf 3309861) (lf 981891933230809140))) (node (node (node (lf 1171471) (lf 1135039060579942512) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 1062931982679687190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846266603) (lf 1099008059236008044) (lf 16846266603) (lf 16846266603)) (lf 3441009)) (node (node (lf 50031738740763) (lf 1107993268392067105) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 84669777920026) (lf 1613893) (lf 1613893)) (lf 8523800663) (lf 918823944382414872)) (node (node (lf 1384489) (lf 9002893888271801679880) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 137447141163046) (lf 7583965261) (lf 7583965261)) (lf 1056889) (lf 927833893154439208)) (node (node (lf 16174686377) (lf 1107963581577969678) (lf 16174686377) (lf 16174686377)) (node (lf 14698569883) (lf 134148204118066) (lf 14698569883) (lf 14698569883)) (lf 3162419) (lf 981884785264377910)))) (node (node (node (node (lf 4764803079) (lf 963880282359513160) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796967) (lf 8707809036785230168078) (lf 31339772796967) (lf 31339772796967)) (node (lf 2089167) (lf 1098986069003452484) (lf 2089167) (lf 2089167)) (lf 3260741)) (node (node (lf 10035389090458612408328) (lf 7896026202248525037592) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12685107357) (lf 945838392502534166) (lf 12685107357) (lf 12685107357)) (lf 9298240007367613317292) (lf 3375485)) (node (node (lf 12684861595) (lf 9076437670186895654920) (lf 12684861595) (lf 12684861595)) (node (lf 12027664488512367419398) (lf 90167335764004) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 69827377979483) (lf 918841536836894748)) (node (node (lf 7315267629) (lf 1107960283043577864) (lf 7315267629) (lf 7315267629)) (node (lf 12544308438262711230532) (lf 135247849668646) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3293455) (lf 1080958479508570156))) (node (node (node (lf 110512261243017) (lf 981897979403911246) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655849) (lf 7231817313704694988822) (lf 3825655849) (lf 3825655849)) (node (lf 1990819) (lf 1062958371093446726) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 47830836387863) (lf 9372062974519473537064) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 9224110711864247484442) (lf 4228243487) (lf 4228243487)) (lf 16443662547) (lf 734172510832263184)) (node (node (lf 12819095695) (lf 9224065665972369047560) (lf 12819095695) (lf 12819095695)) (node (lf 1486230763086635018) (lf 7748524313849688014884) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 9372081034555501002938) (lf 819744752982736926)) (node (node (lf 3154436111) (lf 7231817309306648477710) (lf 3154436111) (lf 3154436111)) (node (lf 14430134423) (lf 1126035154961088550) (lf 14430134423) (lf 14430134423)) (lf 3391773) (lf 1080959579020197934))) (node (node (node (lf 10537279627) (lf 1144030864524427348) (lf 10537279627) (lf 10537279627)) (node (lf 12416524441) (lf 891795194289373206) (lf 12416524441) (lf 12416524441)) (node (lf 974887) (lf 134148204118090) (lf 974887) (lf 974887)) (lf 3375457)) (node (node (lf 10330573028833030774792) (lf 1062934181702803482) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 401441) (lf 1098962979258777626) (lf 401441) (lf 401441)) (lf 139104664330421) (lf 878287699444989976)) (node (node (lf 8412526040113757855906) (lf 1107960283042988040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 61028197556239) (lf 1098968476817408036) (lf 61028197556239) (lf 61028197556239)) (lf 69827243729007) (lf 1116982328389730334)) (node (node (lf 7583703085) (lf 945833992576614414) (lf 7583703085) (lf 7583703085)) (node (lf 5973286937) (lf 7382581298) (lf 5973286937) (lf 5973286937)) (lf 3424553) (lf 1144013272338382900))) (node (node (node (lf 25840603750407) (lf 1144050655733727352) (lf 25840603750407) (lf 25840603750407)) (node (lf 137451705696443) (lf 7305793441184017317910) (lf 137451705696443) (lf 137451705696443)) (node (lf 68727060930605) (lf 1126034055449444462) (lf 68727060930605) (lf 68727060930605)) (lf 3539313)) (node (node (lf 10404369013426501148682) (lf 1107994368642302022) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734412128261) (lf 9002956948562189631514) (lf 46734412128261) (lf 46734412128261)) (lf 140204444672183) (lf 963859940656201752)) (node (node (lf 10920724719606218129416) (lf 891787500392595464) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1728595) (lf 1062957271447273510) (lf 1728595) (lf 1728595)) (lf 3195139) (lf 981877088682983464)) (node (node (lf 168229171789875) (lf 9002893891570336563214) (lf 168229171789875) (lf 168229171789875)) (node (lf 6241869909) (lf 1126034055449444402) (lf 6241869909) (lf 6241869909)) (lf 3309875) (lf 1144014371850010678))))) (node (node (node (node (node (lf 90117) (lf 954865386523361338) (lf 90117) (lf 90117)) (node (lf 64324987412517) (lf 8707754993589701623822) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 9076689904751377694788) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 96217938927759) (lf 7600743184681767469072) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 9224254824853300346902) (lf 4094124077) (lf 4094124077)) (lf 1639378441399271468) (lf 3252619)) (node (node (lf 837756402579759242) (lf 5534662808028219293704) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117111747322053) (lf 1098962979259269146) (lf 117111747322053) (lf 117111747322053)) (lf 1117028513516011702) (lf 1135014318682636312)) (node (node (lf 11342749833) (lf 1062924286098489352) (lf 11342749833) (lf 11342749833)) (node (lf 981902380739748034) (lf 108856617779238) (lf 981902380739748034) (lf 981902380739748034)) (lf 3293443) (lf 1144006675268616232))) (node (node (node (lf 4764917767) (lf 1144024269602144328) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 1062927584767868942) (lf 65424633159703) (lf 65424633159703)) (node (lf 729169) (lf 945864778902487110) (lf 729169) (lf 729169)) (lf 3424585)) (node (node (lf 96766755192968) (lf 8043591149838238384156) (lf 96766755192968) (lf 96766755192968)) (node (lf 12684992669) (lf 1098960780236013590) (lf 12684992669) (lf 12684992669)) (lf 8523735087) (lf 3506557)) (node (node (lf 10551816850933027127318) (lf 7305586267904576503816) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1646665) (lf 891802890870865956) (lf 1646665) (lf 1646665)) (lf 1702428837122097210) (lf 963877533110681628)) (node (node (lf 130304007577765) (lf 6051207674188580175886) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497220) (lf 1108000964973576230) (lf 134154714497220) (lf 134154714497220)) (lf 3277079) (lf 878301994572759086))) (node (node (node (lf 900812294652559497) (lf 1135020366734786638) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 9076491721079005593622) (lf 8120639541) (lf 8120639541)) (node (lf 1876133) (lf 1107994367904038982) (lf 1876133) (lf 1876133)) (lf 3293523)) (node (node (lf 10256632915856673923078) (lf 8043735281518988918842) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325087) (lf 945840589646381082) (lf 12819325087) (lf 12819325087)) (lf 68727597867093) (lf 819744752043212816)) (node (node (lf 270353) (lf 738665113061720072) (lf 270353) (lf 270353)) (node (lf 51132458688581) (lf 9224263839749136498724) (lf 51132458688581) (lf 51132458688581)) (lf 68727732084845) (lf 918823944785068062)) (node (node (lf 104465417232526) (lf 9076491716680959082510) (lf 104465417232526) (lf 104465417232526)) (node (lf 14430036119) (lf 1098986069003108402) (lf 14430036119) (lf 14430036119)) (lf 3440927) (lf 837768497676632116))) (node (node (node (lf 13758603409) (lf 1135024764781297750) (lf 13758603409) (lf 13758603409)) (node (lf 33539064487963) (lf 1098960780235423766) (lf 33539064487963) (lf 33539064487963)) (node (lf 16712081577) (lf 1126035154961088586) (lf 16712081577) (lf 16712081577)) (lf 3539297)) (node (node (lf 101165338640520) (lf 108856349081633) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548473) (lf 9224254827052323602458) (lf 1548473) (lf 1548473)) (lf 9298262528114529304756) (lf 783715955561054232)) (node (node (lf 3154452519) (lf 1062924286098292744) (lf 3154452519) (lf 3154452519)) (node (lf 13893165199) (lf 108856349179942) (lf 13893165199) (lf 13893165199)) (lf 17114816759) (lf 810740302842593320)) (node (node (lf 11879702697) (lf 1125977980355788814) (lf 11879702697) (lf 11879702697)) (node (lf 67626072694859) (lf 1098993765584617522) (lf 67626072694859) (lf 67626072694859)) (lf 3244331) (lf 918841538581725238)))) (node (node (node (node (lf 13020446858) (lf 1080966176089964602) (lf 13020446858) (lf 13020446858)) (node (lf 12416622757) (lf 9224263827654508593166) (lf 12416622757) (lf 12416622757)) (node (lf 1794263) (lf 1107993268392116292) (lf 1794263) (lf 1794263)) (lf 3440961)) (node (node (lf 927837190414786698) (lf 6641539518842936737816) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094074909) (lf 891795196973989910) (lf 4094074909) (lf 4094074909)) (lf 132507057627309) (lf 3539321)) (node (node (lf 981886983952621706) (lf 7231763262812585050120) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1630279) (lf 9224480007033692536858) (lf 1630279) (lf 1630279)) (lf 113643749955258445950812216) (lf 783715955829489692)) (node (node (lf 3959808045) (lf 8707809033486695284744) (lf 3959808045) (lf 3959808045)) (node (lf 1744981) (lf 1098987168514752550) (lf 1744981) (lf 1744981)) (lf 3449251) (lf 837764099630121004))) (node (node (node (lf 40133852274697) (lf 981896882039767116) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802505322647) (lf 1098956382189502478) (lf 135802505322647) (lf 135802505322647)) (node (lf 1990885) (lf 1107994367903744070) (lf 1990885) (lf 1990885)) (lf 3260747)) (node (node (lf 14295670941) (lf 6715425577628246376478) (lf 14295670941) (lf 14295670941)) (node (lf 4228341815) (lf 9224480004834669281302) (lf 4228341815) (lf 4228341815)) (lf 13577380161132323242032) (lf 3408255)) (node (node (lf 10671579287) (lf 9224047651573859532808) (lf 10671579287) (lf 10671579287)) (node (lf 99135164195684672269221896) (lf 7305793448880598712356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140204713140411) (lf 1116999920441557020)) (node (node (lf 15906218149) (lf 7305586271203111387150) (lf 15906218149) (lf 15906218149)) (node (lf 47834326425623) (lf 1108015258624950310) (lf 47834326425623) (lf 47834326425623)) (lf 3473689) (lf 918829992434565166))) (node (node (node (lf 5033287691) (lf 963886879429279828) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 7305649325995941199894) (lf 12416639157) (lf 12416639157)) (node (lf 16443547845) (lf 9224480031222948347974) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 100066162573463) (lf 78073982926862) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325175) (lf 1107970178647638042) (lf 17114325175) (lf 17114325175)) (lf 1675407239156768852) (lf 927848735286345744)) (node (node (lf 29139809902597) (lf 882780298319020040) (lf 29139809902597) (lf 29139809902597)) (node (lf 12249124504285802504260) (lf 1125990074983989284) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 114852675792889672121417788) (lf 954852741804097566)) (node (node (lf 12752117902) (lf 7231862345302922264590) (lf 12752117902) (lf 12752117902)) (node (lf 5973401685) (lf 945864778902454322) (lf 5973401685) (lf 5973401685)) (lf 3178789) (lf 954862087988478004))) (node (node (node (lf 112160656195722) (lf 1117012567442522202) (lf 112160656195722) (lf 112160656195722)) (node (lf 8254873651) (lf 891795194289471510) (lf 8254873651) (lf 8254873651)) (node (lf 136355549839528) (lf 1108000964973805650) (lf 136355549839528) (lf 136355549839528)) (lf 3309933)) (node (node (lf 50031738724379) (lf 8657944614) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 9002902905366661087258) (lf 1614019) (lf 1614019)) (lf 69827109511223) (lf 837759151089598488)) (node (node (lf 3154436103) (lf 7305793433487435923464) (lf 3154436103) (lf 3154436103)) (node (lf 7583965263) (lf 7382384678) (lf 7583965263) (lf 7583965263)) (lf 140204511772862) (lf 900827139132686376)) (node (node (lf 11879686289) (lf 1062927584633176078) (lf 11879686289) (lf 11879686289)) (node (lf 12765696388745191374874) (lf 1099008059235991602) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3506477) (lf 954870335600754742)))) (node (node (node (node (lf 1006706695) (lf 927851485340483656) (lf 1006706695) (lf 1006706695)) (node (lf 16443154597) (lf 1098956382189207566) (lf 16443154597) (lf 16443154597)) (node (lf 1761487) (lf 1062957271581818948) (lf 1761487) (lf 1761487)) (lf 3547567)) (node (node (lf 10035244966473436872712) (lf 7600842268271616311320) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8389107741) (lf 1098960780235718678) (lf 8389107741) (lf 8389107741)) (lf 8855504637150434525356) (lf 3277179)) (node (node (lf 1279072875734892573) (lf 8707502788712033533960) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 5839118407) (lf 90164919844900) (lf 5839118407) (lf 5839118407)) (lf 16712114361) (lf 837759151358033948)) (node (node (lf 163831125229578) (lf 9076861008551869251592) (lf 163831125229578) (lf 163831125229578)) (node (lf 64327403610181) (lf 129749620441126) (lf 64327403610181) (lf 64327403610181)) (lf 3178761) (lf 963864889196724268))) (node (node (node (lf 92919001391241) (lf 954876383787122766) (lf 92919001391241) (lf 92919001391241)) (node (lf 135252682399894) (lf 9224480000436622770190) (lf 135252682399894) (lf 135252682399894)) (node (lf 1925315) (lf 9002956972751445442630) (lf 1925315) (lf 1925315)) (lf 3457357)) (node (node (lf 14228553884) (lf 7896026205547059920926) (lf 14228553884) (lf 14228553884)) (node (lf 4228309039) (lf 7748371185964799000602) (lf 4228309039) (lf 4228309039)) (lf 16175169712) (lf 3539327)) (node (node (lf 105014031999119) (lf 693629116787933192) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490495625) (lf 9076680879959936892964) (lf 13490495625) (lf 13490495625)) (lf 138004481663163) (lf 774708756708950046)) (node (node (lf 3288719399) (lf 9076473702282449567758) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419557713690646) (lf 137447141654566) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3277083) (lf 954858789453594670))) (node (node (node (lf 1171595) (lf 1117009266760155220) (lf 1171595) (lf 1171595)) (node (lf 12416622761) (lf 9224110709665224228886) (lf 12416622761) (lf 12416622761)) (node (lf 909383) (lf 129749754937418) (lf 909383) (lf 909383)) (lf 3391835)) (node (node (lf 1253401) (lf 1107967980363235350) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 84667361804314) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139104933028053) (lf 1134996725959720976)) (node (node (lf 1315079681179164676) (lf 1062924286098194440) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 44535523139599) (lf 1062939679395774500) (lf 44535523139599) (lf 44535523139599)) (lf 139105000063164) (lf 981874339568369694)) (node (node (lf 7583703087) (lf 882783596853903374) (lf 7583703087) (lf 7583703087)) (node (lf 5973385289) (lf 1107994367903711282) (lf 5973385289) (lf 5973385289)) (lf 3326245) (lf 1080962877555081268))) (node (node (node (lf 25840603766799) (lf 1144046257687216240) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001394393243) (lf 82470754467862) (lf 138001394393243) (lf 138001394393243)) (node (lf 16779149547) (lf 1108015258624966764) (lf 16779149547) (lf 16779149547)) (lf 3457393)) (node (node (lf 50031738707979) (lf 1098987168514752545) (lf 50031738707979) (lf 50031738707979)) (node (lf 46734412161093) (lf 1107970178647932954) (lf 46734412161093) (lf 46734412161093)) (lf 8523800631) (lf 927831143637172248)) (node (node (lf 26940786663461) (lf 9076680864566774104072) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965257) (lf 891820483057057830) (lf 7583965257) (lf 7583965257)) (lf 1056881) (lf 927848736896958504)) (node (node (lf 16174686353) (lf 7305793436785970806798) (lf 16174686353) (lf 16174686353)) (node (lf 16846119067) (lf 135247849963570) (lf 16846119067) (lf 16846119067)) (lf 3195187) (lf 1080963977066709046)))) (node (node (node (node (lf 1543626759) (lf 963880284506996808) (lf 1543626759) (lf 1543626759)) (node (lf 34638307680295) (lf 945833994456023054) (lf 34638307680295) (lf 34638307680295)) (node (lf 1695903) (lf 1107993268392411204) (lf 1695903) (lf 1695903)) (lf 3293509)) (node (node (lf 9731956873) (lf 8043618169236979400728) (lf 9731956873) (lf 9731956873)) (node (lf 16980091067) (lf 9076743922658138800150) (lf 16980091067) (lf 16980091067)) (lf 69826572574799) (lf 3391869)) (node (node (lf 1548445) (lf 5682272789415183171592) (lf 1548445) (lf 1548445)) (node (lf 963883583378350274) (lf 1098968476816818212) (lf 963883583378350274) (lf 963883583378350274)) (lf 69827377979451) (lf 927831143905607708)) (node (node (lf 4094009381) (lf 9076897037348888281096) (lf 4094009381) (lf 4094009381)) (node (lf 134704470319301) (lf 137447141359654) (lf 134704470319301) (lf 134704470319301)) (lf 3440913) (lf 1116987276527599660))) (node (node (node (lf 92369178460297) (lf 981897981551394894) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825655833) (lf 7305604289999667413014) (lf 3825655833) (lf 3825655833)) (node (lf 1089999767986520226) (lf 9003074066341757288518) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3162451)) (node (node (lf 47832447000599) (lf 8043618181331607306286) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 84665751093274) (lf 8523341871) (lf 8523341871)) (lf 16846348531) (lf 734173610343907344)) (node (node (lf 855771350710796430) (lf 738665108229881864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1486237360156401674) (lf 8707755005684329529380) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9372081034554964132026) (lf 837759151492251678)) (node (node (lf 7449468967) (lf 7305604285601620901902) (lf 7449468967) (lf 7449468967)) (node (lf 135804116164807) (lf 891820483057057842) (lf 135804116164807) (lf 135804116164807)) (lf 3440925) (lf 1116988376039227438))) (node (node (node (lf 11611021451) (lf 981902377450422358) (lf 11611021451) (lf 11611021451)) (node (lf 16711622825) (lf 82468338450454) (lf 16711622825) (lf 16711622825)) (node (lf 581671) (lf 135247849963594) (lf 581671) (lf 581671)) (lf 3408225)) (node (node (lf 10268893321) (lf 84669777584154) (lf 10268893321) (lf 10268893321)) (node (lf 96718788214909369626001440) (lf 1107970178647736346) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9298276040563618513108) (lf 734173610880778264)) (node (node (lf 1026915284316102818) (lf 1125974681820905480) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 61028197523471) (lf 1107975676206366756) (lf 61028197523471) (lf 61028197523471)) (lf 115457138711704186634747966) (lf 1134996726899245086)) (node (node (lf 3288670225) (lf 1062927584633077774) (lf 3288670225) (lf 3288670225)) (node (lf 8120901657) (lf 134148203823154) (lf 8120901657) (lf 8120901657)) (lf 3457321) (lf 837769597188259894))) (node (node (node (lf 43433863536647) (lf 1144052854756982908) (lf 43433863536647) (lf 43433863536647)) (node (lf 137451571470490) (lf 882787995303313430) (lf 137451571470490) (lf 137451571470490)) (node (lf 68726792233005) (lf 1126035154961088622) (lf 68726792233005) (lf 68726792233005)) (lf 3178869)) (node (node (lf 102815008792731) (lf 137447141654561) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459212463857270853) (lf 9076743924857162055706) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 136905775308983) (lf 963877532842246168)) (node (node (lf 97318121808009) (lf 9002902895471056437256) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033618231379) (lf 107759522054182) (lf 50033618231379) (lf 50033618231379)) (lf 3227907) (lf 981891932425502760)) (node (node (lf 168229171806259) (lf 9076680867865308987406) (lf 168229171806259) (lf 168229171806259)) (node (lf 6241869901) (lf 1126035154961088562) (lf 6241869901) (lf 6241869901)) (lf 3326259) (lf 900822190994817082))))) (node (node (node (node (node (lf 141837671120900) (lf 963872585778118714) (lf 141837671120900) (lf 141837671120900)) (node (lf 64325524299813) (lf 891790798927478798) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389369933) (lf 9224263857341322543172) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 113811198713999) (lf 7895891089861657165840) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 891795194558070806) (lf 4094124061) (lf 4094124061)) (lf 139104127639757) (lf 3424633)) (node (node (lf 981871590655615114) (lf 6051171642093026263048) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1026932878649893058) (lf 1107970178648227866) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1144050111280234678) (lf 1144003925751349272)) (node (node (lf 11879653513) (lf 74774173270024) (lf 11879653513) (lf 11879653513)) (node (lf 1089988771796639938) (lf 945864778902454310) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3318163) (lf 783720904101576748))) (node (node (node (lf 4765048839) (lf 927853684363739212) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 9003074035555431710734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 663585) (lf 1062958370958950470) (lf 663585) (lf 663585)) (lf 3539273)) (node (node (lf 12147990681) (lf 7822338307344378200092) (lf 12147990681) (lf 12147990681)) (node (lf 16980091053) (lf 1107967979624972310) (lf 16980091053) (lf 16980091053)) (lf 7449731119) (lf 3539325)) (node (node (lf 10551816850933027127310) (lf 675614718278418440) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 48933166964805) (lf 90167335862308) (lf 48933166964805) (lf 48933166964805)) (lf 1702429936633724986) (lf 981891931620196380)) (node (node (lf 15906250925) (lf 675618011981463566) (lf 15906250925) (lf 15906250925)) (node (lf 1761367) (lf 1126015363751493670) (lf 1761367) (lf 1761367)) (lf 3293463) (lf 837765199141748782))) (node (node (node (lf 1138699) (lf 1135020368882270286) (lf 1138699) (lf 1138699)) (node (lf 3825541145) (lf 9224065673668950442006) (lf 3825541145) (lf 3825541145)) (node (lf 16443613413) (lf 1126008766681956422) (lf 16443613413) (lf 16443613413)) (lf 3342675)) (node (node (lf 10256777044239291965446) (lf 9298140900131284402234) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325179) (lf 1062934181702844442) (lf 17114325179) (lf 17114325179)) (lf 68727597867061) (lf 837759150552727568)) (node (node (lf 1351843) (lf 9076536749378697986056) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 945846087204814884) (lf 59928551710789) (lf 59928551710789)) (lf 114852675792889672658419804) (lf 918841536971112478)) (node (node (lf 12752126127) (lf 9224065669270903930894) (lf 12752126127) (lf 12752126127)) (node (lf 16577650839) (lf 1107993268392067122) (lf 16577650839) (lf 16577650839)) (lf 3473695) (lf 900818892459933748))) (node (node (node (lf 13758734481) (lf 1135024766928781398) (lf 13758734481) (lf 13758734481)) (node (lf 4228341811) (lf 1107967979624382486) (lf 4228341811) (lf 4228341811)) (node (lf 16174882985) (lf 1062964968163213394) (lf 16174882985) (lf 16174882985)) (lf 3424615)) (node (node (lf 1269787) (lf 108860308766758) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 891797393581326362) (lf 1548465) (lf 1548465)) (lf 9298276040562678857908) (lf 878297595049787416)) (node (node (lf 3691323431) (lf 74774173073416) (lf 3691323431) (lf 3691323431)) (node (lf 13893157006) (lf 4966465574) (lf 13893157006) (lf 13893157006)) (lf 140204578889919) (lf 819747502097350696)) (node (node (lf 11879702673) (lf 882783596854001678) (lf 11879702673) (lf 11879702673)) (node (lf 50033349713947) (lf 1108000964973576242) (lf 50033349713947) (lf 50033349713947)) (lf 3260715) (lf 927841589735833654)))) (node (node (node (node (lf 2483101701) (lf 1116994973108994106) (lf 2483101701) (lf 2483101701)) (node (lf 16443187381) (lf 945833992576909326) (lf 16443187381) (lf 16443187381)) (node (lf 1794255) (lf 1126007667170033732) (lf 1794255) (lf 1794255)) (lf 3473729)) (node (node (lf 927837191354318991) (lf 7600770210677578252312) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107765) (lf 9076689879462610255894) (lf 8389107765) (lf 8389107765)) (lf 139104127393965) (lf 3187075)) (node (node (lf 1286173) (lf 7305550239107557474312) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 90163309232164) (lf 47834058006599) (lf 47834058006599)) (lf 13872528070710259286072) (lf 878297595318222876)) (node (node (lf 1342104577880981514) (lf 945830695921139720) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 48933972369477) (lf 1107994367903711270) (lf 48933972369477) (lf 48933972369477)) (lf 3482023) (lf 900827139401121836))) (node (node (node (lf 40134926016521) (lf 1135019267223158860) (lf 40134926016521) (lf 40134926016521)) (node (lf 104465954168982) (lf 1107963581578461198) (lf 104465954168982) (lf 104465954168982)) (node (lf 1876163) (lf 1126008766681661510) (lf 1876163) (lf 1876163)) (lf 3293515)) (node (node (lf 12080873624) (lf 6862999530218191224862) (lf 12080873624) (lf 12080873624)) (node (lf 4228341807) (lf 738675003834531866) (lf 4228341807) (lf 4228341807)) (lf 13577380161132323012656) (lf 3441023)) (node (node (lf 105014032031887) (lf 693629111956094984) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101460473106039095304) (lf 882795691884707876) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 139105067163867) (lf 1135014318951071772)) (node (node (lf 15906349229) (lf 675618014397382670) (lf 15906349229) (lf 15906349229)) (node (lf 65426781003799) (lf 1126029657402867750) (lf 65426781003799) (lf 65426781003799)) (lf 3490073) (lf 918841538044854318))) (node (node (node (lf 221195) (lf 963886881576763476) (lf 221195) (lf 221195)) (node (lf 12416639145) (lf 738672807227195414) (lf 12416639145) (lf 12416639145)) (node (lf 16443547813) (lf 1062964968028782666) (lf 16443547813) (lf 16443547813)) (lf 3424599)) (node (node (lf 117658348617879) (lf 78072707817486) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226783) (lf 1125984577425555482) (lf 12819226783) (lf 12819226783)) (lf 1675407239156768820) (lf 963859940119330832)) (node (node (lf 29140078338053) (lf 891787497707978760) (lf 29140078338053) (lf 29140078338053)) (node (lf 15906480325) (lf 945846089083928612) (lf 15906480325) (lf 15906480325)) (lf 114852675792886373586534460) (lf 954870333990141982)) (node (node (lf 1450033) (lf 738668411596603406) (lf 1450033) (lf 1450033)) (node (lf 5973401673) (lf 1062958370958917682) (lf 5973401673) (lf 5973401673)) (lf 3227941) (lf 963869287243235380))) (node (node (node (lf 112161729937546) (lf 1144034163059310682) (lf 112161729937546) (lf 112161729937546)) (node (lf 67623924949019) (lf 82468338548758) (lf 67623924949019) (lf 67623924949019)) (node (lf 131956697792680) (lf 1126015363751723090) (lf 131956697792680) (lf 131956697792680)) (lf 3285391)) (node (node (lf 32437673615371) (lf 135247849373729) (lf 32437673615371) (lf 32437673615371)) (node (lf 1630403) (lf 9076689881661633511450) (lf 1630403) (lf 1630403)) (lf 8121147447) (lf 878304192119652376)) (node (node (lf 3691307015) (lf 882780298721918984) (lf 3691307015) (lf 3691307015)) (node (lf 5436465169) (lf 134148203626534) (lf 5436465169) (lf 5436465169)) (lf 1056895) (lf 918826693899681832)) (node (node (lf 16174686381) (lf 78072707956750) (lf 16174686381) (lf 16174686381)) (node (lf 12765696388745191309338) (lf 1108015258624950322) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3359023) (lf 963870386754863158)))) (node (node (node (node (lf 1543577607) (lf 927851487487967304) (lf 1543577607) (lf 1543577607)) (node (lf 1098981675520925860) (lf 1107963581578166286) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2089175) (lf 9003074065242245660740) (lf 2089175) (lf 2089175)) (lf 3178821)) (node (node (lf 10035389090458612408334) (lf 6715425574329711493144) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685107381) (lf 1107967979624677398) (lf 12685107381) (lf 12685107381)) (lf 9298240007368015970476) (lf 3309947)) (node (node (lf 1286299) (lf 639585921259388936) (lf 1286299) (lf 1286299)) (node (lf 5302181895) (lf 945846087204519972) (lf 5302181895) (lf 5302181895)) (lf 136905708437688) (lf 900809546141335580)) (node (node (lf 1417261) (lf 9224434961141814099976) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 7382581286) (lf 64327672045637) (lf 64327672045637)) (lf 3211535) (lf 963877534184423468))) (node (node (node (lf 110511187435657) (lf 963883580894396494) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515577) (lf 693636808537489430) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 9076743949046417866822) (lf 1925283) (lf 1925283)) (lf 3490125)) (node (node (lf 1237015) (lf 8043618172535514284062) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 738675008666370074) (lf 4228309023) (lf 4228309023)) (lf 16577896691) (lf 734170311808974864)) (node (node (lf 10671546511) (lf 9002704737087451774984) (lf 10671546511) (lf 10671546511)) (node (lf 110514207752328) (lf 9224254832549881741348) (lf 110514207752328) (lf 110514207752328)) (lf 9372081034555501134042) (lf 783715955963707422)) (node (node (lf 3288719375) (lf 9224047654872394416142) (lf 3288719375) (lf 3288719375)) (node (lf 14430134471) (lf 1108019656671526950) (lf 14430134471) (lf 14430134471)) (lf 3293467) (lf 963865988708352046))) (node (node (node (lf 1269899) (lf 1135023665269669972) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 82466727837718) (lf 12416622745) (lf 12416622745)) (node (lf 909351) (lf 1099008059235991626) (lf 909351) (lf 909351)) (lf 3440987)) (node (node (lf 10330573028833030774806) (lf 84664945745946) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516129) (lf 945840589646479386) (lf 516129) (lf 516129)) (lf 139104933028021) (lf 1135014318145765392)) (node (node (lf 1315079681447600132) (lf 74774172975112) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 61028197556295) (lf 9003074047650059616292) (lf 61028197556295) (lf 61028197556295)) (lf 139104597409980) (lf 981891931754414110)) (node (node (lf 3288703017) (lf 891790796242862094) (lf 3288703017) (lf 3288703017)) (node (lf 8120901717) (lf 1126008766681628722) (lf 8120901717) (lf 8120901717)) (lf 3211559) (lf 1116991674574110772))) (node (node (node (lf 43432789811215) (lf 1135043456478969976) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001528610971) (lf 1098960780235522070) (lf 138001528610971) (lf 138001528610971)) (node (lf 1941613) (lf 9224471044914414518380) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 10404369013426501156891) (lf 1098987169387544646) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 42336097181701) (lf 1125984577425850394) (lf 42336097181701) (lf 42336097181701)) (lf 69826975031351) (lf 927848735823216664)) (node (node (lf 22542605918217) (lf 891787497976676360) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416017) (lf 107757106135078) (lf 5436416017) (lf 5436416017)) (lf 3162371) (lf 954855490918711336)) (node (node (lf 32439284441139) (lf 882783597256802318) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855771) (lf 137447141654578) (lf 138003407855771) (lf 138003407855771)) (lf 3227955) (lf 1116992774085738550)))) (node (node (node (node (lf 2617368583) (lf 1135017068199903304) (lf 2617368583) (lf 2617368583)) (node (lf 30239992635415) (lf 9002956941965119864846) (lf 30239992635415) (lf 30239992635415)) (node (lf 2089119) (lf 1126007667170328644) (lf 2089119) (lf 2089119)) (lf 3342661)) (node (node (lf 11879456911) (lf 7896134288639582126104) (lf 11879456911) (lf 11879456911)) (node (lf 12685058221) (lf 9224317875248083648534) (lf 12685058221) (lf 12685058221)) (lf 69826572574767) (lf 3416479)) (node (node (lf 1302559) (lf 6051207670890045292552) (lf 1302559) (lf 1302559)) (node (lf 113263121064130) (lf 1107975676205776932) (lf 113263121064130) (lf 113263121064130)) (lf 69827243499579) (lf 927848736091652124)) (node (node (lf 7315234853) (lf 9224470989938833129480) (lf 7315234853) (lf 7315234853)) (node (lf 14295916741) (lf 1062964968028782630) (lf 14295916741) (lf 14295916741)) (lf 3457297) (lf 1144008874291871788))) (node (node (node (lf 109961364504713) (lf 1080977171206242382) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639543) (lf 693636810953408534) (lf 8120639543) (lf 8120639543)) (node (lf 1941733) (lf 9076861042636729712710) (lf 1941733) (lf 1941733)) (lf 3195219)) (node (node (lf 30238650327047) (lf 7896026217641687826484) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 882790193923670042) (lf 8523341855) (lf 8523341855)) (lf 16577880275) (lf 756694357259911184)) (node (node (lf 270367) (lf 738665109035188232) (lf 270367) (lf 270367)) (node (lf 1486237360290619402) (lf 891802893555384356) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 9298289549712696230074) (lf 878304192522305566)) (node (node (lf 7449468943) (lf 693632412906897422) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 107757106135090) (lf 118211661586583) (lf 118211661586583)) (lf 3490077) (lf 1135002774548742190))) (node (node (node (lf 13758505099) (lf 981902379597906006) (lf 13758505099) (lf 13758505099)) (node (lf 16711622809) (lf 945838390623125526) (lf 16711622809) (lf 16711622809)) (node (lf 1612353545167224870) (lf 137447141654602) (lf 1612353545167224870) (lf 1612353545167224870)) (lf 3440993)) (node (node (lf 12416393367) (lf 84671053283354) (lf 12416393367) (lf 12416393367)) (node (lf 1564861) (lf 1125984577425653786) (lf 1564861) (lf 1564861)) (lf 9298276040563618513076) (lf 756694357796782104)) (node (node (lf 1026919682362613922) (lf 882780298319118344) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12322920481182758551622) (lf 1125990074984284196) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 14093889002893577470014) (lf 1135014319085289502)) (node (node (lf 7583703081) (lf 78072707858446) (lf 7583703081) (lf 7583703081)) (node (lf 103972048106303450790821912) (lf 135247849668658) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522857) (lf 900819991971561526))) (node (node (node (lf 43433863667727) (lf 1144052856904466556) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705688218) (lf 882787997719232534) (lf 137451705688218) (lf 137451705688218)) (node (lf 1639378441600868428) (lf 9224480056511715786868) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3277173)) (node (node (lf 120407194837147) (lf 137447611514990) (lf 120407194837147) (lf 120407194837147)) (node (lf 1459208065542299652) (lf 1062934181837635610) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 140204310192311) (lf 981874339165716504)) (node (node (lf 11879653541) (lf 9076689871766028861448) (lf 11879653541) (lf 11879653541)) (node (lf 185823237144659) (lf 1098986069003108390) (lf 185823237144659) (lf 185823237144659)) (lf 3252619) (lf 1080956280485314600)) (node (node (lf 1482805) (lf 9224254820455253835790) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 891820483325509700) (lf 8389369947) (lf 8389369947)) (lf 3424565) (lf 918836589504331834))))) (node (node (node (node (node (lf 1335435) (lf 981886984287633466) (lf 1335435) (lf 1335435)) (node (lf 11363716799950966136882) (lf 9002902898769591320590) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241755165) (lf 945863679390859332) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 783713206245908618) (lf 6198817656675055681552) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107771) (lf 7748524306153106620438) (lf 8389107771) (lf 8389107771)) (lf 139104396091597) (lf 3449251)) (node (node (lf 981886983952629915) (lf 639585916427550728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1026937276696404162) (lf 1125984577426145306) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2039929) (lf 734173611149213724)) (node (node (lf 12416524425) (lf 1098953083654324232) (lf 12416524425) (lf 12416524425)) (node (lf 1089990970819895490) (lf 1062958370958917670) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3326211) (lf 810742501865848876))) (node (node (node (lf 1122313) (lf 927853686511222860) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 9076861011850404134926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084339227268874272) (lf 108859033731142) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3162443)) (node (node (lf 14295474329) (lf 9298077833243826683932) (lf 14295474329) (lf 14295474329)) (node (lf 16980091037) (lf 1125982378402889750) (lf 16980091037) (lf 16980091037)) (lf 69826438094895) (lf 3359103)) (node (node (lf 10551816850933027094542) (lf 9002686722688942260232) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 40136939708425) (lf 1107975676205875236) (lf 40136939708425) (lf 40136939708425)) (lf 140204713140459) (lf 1080953531236483100)) (node (node (lf 12684992677) (lf 675618012786769934) (lf 12684992677) (lf 12684992677)) (node (lf 48934106587159) (lf 129749754937382) (lf 48934106587159) (lf 48934106587159)) (lf 3375385) (lf 900815593925050414))) (node (node (node (lf 1812062219) (lf 1144027565989544014) (lf 1812062219) (lf 1812062219)) (node (lf 8120639529) (lf 738672804811276310) (lf 8120639529) (lf 8120639529)) (node (lf 15906676933) (lf 9076897071433748742214) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 100615985504407) (lf 9298122893429356281928) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 84669777625114) (lf 12819292335) (lf 12819292335)) (lf 66528305913909) (lf 900809545336029200)) (node (node (lf 1351717) (lf 9224110701968642834440) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 90167336058916) (lf 59929625469003) (lf 59929625469003)) (lf 114852675792889672658419772) (lf 927831144039825438)) (node (node (lf 11812593806) (lf 738668406764765198) (lf 11812593806) (lf 11812593806)) (node (lf 135804116066455) (lf 1126007667169984562) (lf 135804116066455) (lf 135804116066455)) (lf 3490079) (lf 927840490224205876))) (node (node (node (lf 13758734493) (lf 1144031964036055126) (lf 13758734493) (lf 13758734493)) (node (lf 34638576115739) (lf 1125982378402299926) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711753897) (lf 9076861049233799479378) (lf 16711753897) (lf 16711753897)) (lf 3178861)) (node (node (lf 32437673631771) (lf 8657649702) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 7748524308352129875994) (lf 1515697) (lf 1515697)) (lf 2023543) (lf 810737553325326360)) (node (node (lf 2751782919) (lf 1098953083654127624) (lf 2751782919) (lf 2751782919)) (node (lf 5436465229) (lf 115454224252966) (lf 5436465229) (lf 5436465229)) (lf 17114816703) (lf 837761900606865448)) (node (node (lf 16174686383) (lf 891790796242960398) (lf 16174686383) (lf 16174686383)) (node (lf 67626072694811) (lf 1126015363751493682) (lf 67626072694811) (lf 67626072694811)) (lf 3309867) (lf 927848737836482614)))) (node (node (node (node (lf 4630585349) (lf 1135009371618508858) (lf 4630585349) (lf 4630585349)) (node (lf 12685058213) (lf 1062927584633372686) (lf 12685058213) (lf 12685058213)) (node (lf 2089179) (lf 945863681269973060) (lf 2089179) (lf 2089179)) (lf 3506497)) (node (node (lf 927837191354310794) (lf 7895918115857467949080) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094009373) (lf 945838390623420438) (lf 4094009373) (lf 4094009373)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 1279055281669775386) (lf 639585918843469832) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 5839069255) (lf 882795691481808932) (lf 5839069255) (lf 5839069255)) (lf 16712130805) (lf 819744752848519196)) (node (node (lf 163830319906826) (lf 9002956938666584981512) (lf 163830319906826) (lf 163830319906826)) (node (lf 51132995625029) (lf 1126008766681628710) (lf 51132995625029) (lf 51132995625029)) (lf 3514795) (lf 927836092177694764))) (node (node (node (lf 40134926082057) (lf 1135019269370642508) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682408119) (lf 1125977980356378638) (lf 135252682408119) (lf 135252682408119)) (node (lf 1876131) (lf 8707809067571555745862) (lf 1876131) (lf 1876131)) (lf 3342667)) (node (node (lf 14228357272) (lf 7896017198347805163550) (lf 14228357272) (lf 14228357272)) (node (lf 4228341791) (lf 738675004639838234) (lf 4228341791) (lf 4228341791)) (lf 13577380161132188794928) (lf 3473791)) (node (node (lf 10671579279) (lf 693629114372014088) (lf 10671579279) (lf 10671579279)) (node (lf 13490512069) (lf 7748515306650433257508) (lf 13490512069) (lf 13490512069)) (lf 139105067032763) (lf 1144003926019784732)) (node (node (lf 1062952877965025444) (lf 8707538820807587446798) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 65426780905495) (lf 134148204118054) (lf 65426780905495) (lf 65426780905495)) (lf 3522841) (lf 927837191689322542))) (node (node (node (lf 5033385995) (lf 981901280086278228) (lf 5033385995) (lf 5033385995)) (node (lf 12416639129) (lf 738672809643114518) (lf 12416639129) (lf 12416639129)) (node (lf 15369543845) (lf 115456103563338) (lf 15369543845) (lf 15369543845)) (lf 3178841)) (node (node (lf 117659959230615) (lf 78073983516686) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325167) (lf 882790193923768346) (lf 17114325167) (lf 17114325167)) (lf 1675405039931916340) (lf 981891930814890000)) (node (node (lf 1315079681447624741) (lf 74771757056008) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 15839371460) (lf 9076743930354720194596) (lf 15839371460) (lf 15839371460)) (lf 139105067245805) (lf 963859941058854942)) (node (node (lf 3288719405) (lf 9076536752677232869390) (lf 3288719405) (lf 3288719405)) (node (lf 8120901719) (lf 108859033698354) (lf 8120901719) (lf 8120901719)) (lf 3260709) (lf 981883685752750132))) (node (node (node (lf 112161730035850) (lf 1135039058432458864) (lf 112161730035850) (lf 112161730035850)) (node (lf 8254873627) (lf 945838390623223830) (lf 8254873627) (lf 8254873627)) (node (lf 136354744303784) (lf 9224480037820018114642) (lf 136354744303784) (lf 136354744303784)) (lf 3375473)) (node (node (lf 50029859659787) (lf 135247849472033) (lf 50029859659787) (lf 50029859659787)) (node (lf 1728707) (lf 9224263834251578359834) (lf 1728707) (lf 1728707)) (lf 66528440148023) (lf 900809545872900120)) (node (node (lf 10846928735012546469894) (lf 882780301137838088) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5436448841) (lf 135247849472038) (lf 5436448841) (lf 5436448841)) (lf 1056893) (lf 918841537642201128)) (node (node (lf 11879653521) (lf 1098956382189010958) (lf 11879653521) (lf 11879653521)) (node (lf 16846119123) (lf 1126029657402867762) (lf 16846119123) (lf 16846119123)) (lf 3522863) (lf 963877534855512118)))) (node (node (node (node (lf 2617319431) (lf 954873085252239432) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 1125977980356083726) (lf 1499191) (lf 1499191)) (node (lf 1761439) (lf 9076861041537218084932) (lf 1761439) (lf 1761439)) (lf 3227973)) (node (node (lf 82209907429036952849072136) (lf 7896017195049270280216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107373) (lf 1125982378402594838) (lf 12685107373) (lf 12685107373)) (lf 9298226494919463764140) (lf 3342715)) (node (node (lf 12684861595) (lf 9002650693891923230728) (lf 12684861595) (lf 12684861595)) (node (lf 5839052807) (lf 1062939679260983332) (lf 5839052807) (lf 5839052807)) (lf 2056315) (lf 918823944650850332)) (node (node (lf 3288703013) (lf 1098953083654619144) (lf 3288703013) (lf 3288703013)) (node (lf 12544308438262711230546) (lf 134148203823142) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3244303) (lf 981891932693938220))) (node (node (node (lf 110512261177481) (lf 963883583041880142) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655861) (lf 693636809342795798) (lf 3825655861) (lf 3825655861)) (node (lf 1990851) (lf 9224317901636362715206) (lf 1990851) (lf 1990851)) (lf 3359055)) (node (node (lf 30238650343447) (lf 8043618178033072422952) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341879) (lf 9076536759274302636058) (lf 8523341879) (lf 8523341879)) (lf 16846332147) (lf 878285499884830736)) (node (node (lf 12819095703) (lf 9076491713382424199176) (lf 12819095703) (lf 12819095703)) (node (lf 50033081294923) (lf 891802891139465252) (lf 50033081294923) (lf 50033081294923)) (lf 9372081034555501134010) (lf 810737553727979550)) (node (node (lf 4228243495) (lf 693632410490978318) (lf 4228243495) (lf 4228243495)) (node (lf 16577650899) (lf 1126034055449444390) (lf 16577650899) (lf 16577650899)) (lf 3326235) (lf 981880387217866798))) (node (node (node (lf 10403045515) (lf 1135023667417153620) (lf 10403045515) (lf 10403045515)) (node (lf 16711622837) (lf 882787994900414486) (lf 16711622837) (lf 16711622837)) (node (lf 974919) (lf 1126029657402867786) (lf 974919) (lf 974919)) (lf 3318163)) (node (node (lf 84628054252200188107210760) (lf 84671052693530) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499769) (lf 84669777723418) (lf 499769) (lf 499769)) (lf 136905641074869) (lf 1144003925214478352)) (node (node (lf 99517413531813) (lf 1098953083654029320) (lf 99517413531813) (lf 99517413531813)) (node (lf 43435743043599) (lf 9224434976534976888868) (lf 43435743043599) (lf 43435743043599)) (lf 2089087) (lf 1080953531370700830)) (node (node (lf 3288702993) (lf 78070291939342) (lf 3288702993) (lf 3288702993)) (node (lf 5973385241) (lf 115454224449586) (lf 5973385241) (lf 5973385241)) (lf 3309863) (lf 1135006073083625524))) (node (node (node (lf 43433863553039) (lf 1135043458626453624) (lf 43433863553039) (lf 43433863553039)) (node (lf 104466222637210) (lf 1107967979624480790) (lf 104466222637210) (lf 104466222637210)) (node (lf 68727060930637) (lf 1108019656671527022) (lf 68727060930637) (lf 68727060930637)) (lf 3506545)) (node (node (lf 10404369013426366930954) (lf 1107994367903711265) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 46734143692805) (lf 945840591525789722) (lf 46734143692805) (lf 46734143692805)) (lf 140204444672215) (lf 954852741401444376)) (node (node (lf 10920724719606218145800) (lf 8707754990291166740488) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965201) (lf 945863679390810150) (lf 7583965201) (lf 7583965201)) (lf 3187075) (lf 963862690173468712)) (node (node (lf 168228903354419) (lf 882783599672721422) (lf 168228903354419) (lf 168228903354419)) (node (lf 137453652033690) (lf 1108019656671526962) (lf 137453652033690) (lf 137453652033690)) (lf 3277107) (lf 1135007172595253302)))) (node (node (node (node (lf 4764852231) (lf 1135017070347386952) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258023) (lf 9076743918260092289038) (lf 65424633258023) (lf 65424633258023)) (node (lf 1144034166482518174) (lf 9076897070334237114436) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3211591)) (node (node (lf 97316511015049) (lf 6641539521041959993372) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685058205) (lf 1062931982814380054) (lf 12685058205) (lf 12685058205)) (lf 62129856700463) (lf 3441021)) (node (node (lf 17044242358287) (lf 675614713446580232) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661167575234) (lf 1125990074983694372) (lf 117661167575234) (lf 117661167575234)) (lf 1702429936701104186) (lf 954852741669879836)) (node (node (lf 11068532865974057410596) (lf 9224479997138087886856) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 16443416787) (lf 115456103563302) (lf 16443416787) (lf 16443416787)) (lf 3490065) (lf 810743601377476654))) (node (node (node (lf 109962438246537) (lf 1080977173353726030) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825639465) (lf 7748326147769501958166) (lf 3825639465) (lf 3825639465)) (node (lf 2007269) (lf 9224434995226674561094) (lf 2007269) (lf 2007269)) (lf 3227987)) (node (node (lf 47832447049751) (lf 8043618184630142189620) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 891797393312628762) (lf 12819325111) (lf 12819325111)) (lf 16846315731) (lf 783715955024183312)) (node (node (lf 270365) (lf 738665110645800968) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 9002902910864219226148) (lf 1679437) (lf 1679437)) (lf 9372076526007534436538) (lf 900809546275553310)) (node (node (lf 61026049777679) (lf 7748326143371455447054) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164759) (lf 1062957271447273522) (lf 135804116164759) (lf 135804116164759)) (lf 3359007) (lf 1144009973803499566))) (node (node (node (lf 13758603403) (lf 1080981569252753494) (lf 13758603403) (lf 13758603403)) (node (lf 9150418326558640242840) (lf 1062931982679588886) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711983305) (lf 1108019656671526986) (lf 16711983305) (lf 16711983305)) (lf 3473761)) (node (node (lf 101715094462601) (lf 90162503909409) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564857) (lf 882790196742488090) (lf 1564857) (lf 1564857)) (lf 9298276040563618382004) (lf 774708756306296856)) (node (node (lf 1026919682631049378) (lf 891787497708077064) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12322785372643846045710) (lf 9076897052742051069988) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 14093889002893577404478) (lf 1144003926154002462)) (node (node (lf 7583703057) (lf 1098956382188912654) (lf 7583703057) (lf 7583703057)) (node (lf 1794139) (lf 137447141359666) (lf 1794139) (lf 1794139)) (lf 3162411) (lf 900827140072210486))) (node (node (node (lf 81605370723237347941498886) (lf 5829855753602429288464) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548349) (lf 9002893895968383074326) (lf 1548349) (lf 1548349)) (lf 1639378441600868396) (lf 3309941)) (node (node (lf 120409073885339) (lf 1126034055449444385) (lf 120409073885339) (lf 120409073885339)) (node (lf 1459212463588810756) (lf 9003074042152501477402) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1144050661371822294) (lf 981891931351760920)) (node (node (lf 101716168319113) (lf 9224263824355973709832) (lf 101716168319113) (lf 101716168319113)) (node (lf 185823505580115) (lf 1107993268392067110) (lf 185823505580115) (lf 185823505580115)) (lf 3260675) (lf 1116985077504344104)) (node (node (lf 31339638579237) (lf 891790796511559694) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820749) (lf 891820485741428804) (lf 6241820749) (lf 6241820749)) (lf 3522871) (lf 927843788759089210))))))
set_option maxRecDepth 524288 in
private def p26498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a21eec68d07b91966346867a88bb199422e44278cbe109a327c65d084d183e32d84268aeb196421343dd8c9e0f7216dc60f05b500162ba80048b0f161c00245798af200126bbc2eb1911048609e8120824704f40914125827a049204bc143012d049e09e81269a37051468d4d6f851a35da6a2c1431add34b62b98d4482af094c0ab4d0585d63412182c2eb06090c261758308870b0bbc1c2438385de0e0a63fc57318fd0c7e176831e863b0bb418e438785de0e1a1c4c2ef0711056e0a2815a82bb05140ae4159828a05620afc14502bd198e1758d2c8c1705dc16d860b0bb31a1c2ec461183f617dc0c8460785b6109c33186108c030b6c13886010c0d363630382da9b170b6c309861099cb07ec0c985f799ca17da6c4c1290111361e029809b00d933860948d368d53026c04341cb80ae33820e3c1c705c2072a2cbc0470b2d17b635485ec99ab1494316ccd50c5915fe2bf80048b33195c2cc46938cda1a4a6c2c381009e164a6c1c04f1b030fa419e4cc180a233026bfc525199a0e026b9c12901a13386094808e993f01446704597823e006c0408005193e165a2d7c0d9065a35cc2d74d7d83e6028a256c573095935ee26c85509a9f095c26a85149a5b11046a7434b85e60dbc1a5459d884e16740934609851a15bc0e7847b1a5a18246bb432b87a60bcc1954d59891a35626bcc3d1017203526bbc56f080213242a64d7589720bbc1cf83868ce719cc17f4d738c2618926b8c6770b3f19842cf4d6f83be0ddc04a4d6d896a35ae21f843a9ad305140054d6788120a4c2a681111acb1a8c2dec6610b79320e25a843a8c131a6c304464985da10ea2e4c2ed0972320a2c8c5910b91162e2228490872f1a7c2c58649072d0c1e22783069ac70a4c2048113827e044a2edc6750bb5358616d80d70c1616a634385a89a5734ac16d468b8282036404c85a90d0e166a113c68b044e17fe2c885fe9abf092428580d90d131a242d6c6610b59357614981128b3b16fc32c458d8b1a1672337c66f0b7f1aa42df4d3d9a7a19226adc2eb1ab3111c18445fd86fa32b40fb42078bfa081a6abc44d09b9355606d80ce9a930bac6a44d3987ce34e269fcd3f05fd354e0a2844d02b9354605584da9a930e846a44d4f86660c126a6c3011a9734fc0a945bb827e16ea339cd3f02a113962c686728933016c0054495893210a424a44df89ca10ac26f45dd8b2217726a4c44b0611351e00782fc8b1f04fc20482930a9a1a8c2c785bd022535160ef8377095d1a6e34e869a9a8700441808d418c3a174c0aa4d3f8ba2186e32b861a8bfb17f469ec6870d3d34ee02583389a7309ac6574d3780ae042a69ac279021519061c08593800a1904336857e8063001401885750d1a164a699c3bd064134c602b800a9a5f0f8c1bf4d2d856608dc16d415783d2055c0c44d2b8c8e182a2dcc5b9022534a602a806c8d0b109c342865c8c6b109c31a83989a4f109c2b0868f0cb1072616381c89a4b0b6c30586858b161a1428641c983c60722353c6a70d521a62691c2991a430afc1744d1f85ce347616f81c29a37110c0ae488980ee01d44444d19852a09da68bc3030669224e02a800a911b223403988929a2b182416d4d1385d60c1a684cd0905b534460a281889a1f01540344d0d897613fa5a7c26b03f5198e2c88662917315b42b888b88c8f162c34245b9884e16e434e865a8c6b196c34e86468bd72d041d58b4e833f0a44202847b033e0d2c2f586610c69342e11b84f505b61584684c6070d1f1aa435345a18d1e16825a8cb5107ca2d2a683c37f01f218fc2d8c6830b61341622083069a0711c424b4d0188e2124a2ddc113041216ec67fc6870bf933f625d843a99f70a7410a4cf984a602b267bc471087a10ea67ac29d03d20ba2679c449089e0d3a678c471087533be0de8b6a99db0afc13b4ceb85da002a674c0e3015918a61c086290b41339e12c80e299cb19b42f24ce3867e0ce2670c339193332640c84cdf888e10ea66ec2eb0015336e1bf8cd98676335e2f1863e99ab195c34a4cd185263342669c6830b2d1806354860086370bb418d45618ada1582668c56f08120b6c0898609199f1a742dc460d8ae612b416d86730cea18322c0c00301f216cc2c0862b0679333631f86918d061a42328c4270ca21aa432c464b889a10ea321c6a90c9518de33786a90c6d0c8617683208b0b190c26885850cfd199e34686669997110c66545778bbe15dc33384829997084c0af45a38cda168a664cca1067915ee2bd8004998f014419e8c990325331602485e98372064a2c4c5890bd1330e2f38583800a16142c14cc1867a326464345958d1e165265fc3bd01a118a6347863c8bc71a0c314457d8bc605442be85cc8ba716242e94cbd8b96177a65dc6150c75322e0028c8b02a932e610f83a9195d32de0fc8cb5995a0dfa659c6570c8532c63368640995f0e040fd8cad8c86195c2fc4cab843e07ea654c5f10b971a342e54ca7840607e2652c66d0bed328e19d8ca1800a18a464fc6830af53276028833a993700440a84c9399260bf264cc5e7192f195c3164c95868a0cea649c6270c2b1a3430a4c9180a6026c0454c8f82a632360028c8b8b961a342ba4c8980a6002a643c04d0325187e347861e990b1a0c2f14c83877a0e222eac68f0ba9320602681bb032531fe1b981dd0959) (q (ReplayFast.packedGroup 6 0xbbc449407b80f6382a240c29d03c20ba2183c3610c6e12b203dc07b08b2115c2f68307028a01445c482ed0902060c5bd8955068a003c6fc8d9f1c611206176830708860514028815b032a063c2f385df192e32cc3338dc10d0e2dec1a284811c2212a40078e39112624ca183c051060e38f2725ccc3031d392610f81f69c070d141c882fb85f6185c2f1833906a2380c1904e47842e390a722c0050c2a388a721c15d02b607f40ca81f70bee063a6f8c18302b9194632883ea9bd306540ad4ce3875a37a2183c2ed1bba338c19783a50c5637c41834d099a12157a720c5e3067536c60ca8db080f701ec71fc4591c7b115c5c44e3b871638d61ef837e9b6f01446e385e70bf2359a03dc07b08b22e7c71785ed08b20bb471a8db7193a0f944ee8ac700ae35a26dbc2ed0886051402889dd16d636dc0058057158d38d60a283451912274a03dce2f08b201ec2f64e33801e25426dbc62f0b1236dc3154e319c66002a17dc2fb06460c7c701c3a51c0501ee0288e351c620ce41a8807b063a0cc4191805116f625540078e009c6b18ac3178ca505da051400584431c6938e62218183066211b271bc37d06460e9418f4e358b1201445b58d671c6701545634e31868a2dea717c53b082637726facdf50c5d38b61348ce49c57003c49d45ed88a217b2714c92d04d22522682c3331a09389e1de8e209c4b003c00a857a9c470d141804e2187de381a6cbc57b1c02178c6cb4e1f83f63876652857e9c370fbc1da8e069c3314f470bc40f0a6d385613481fa9c270a842aa4e0f84a21452151c2a300d5379e11081fa99c711041978ce3063908ce0c885f703f108c611982df046132ae1348caa9ba70f7c19f8c9c85470a8c0d745ed88b217b263fc441065e0c122f6c5ed163123ae6e983008c1b0fd41c345ed98fe11646f3805100220d142f68e0f0ba117b60288011068a38440ce801102a201440c781d103220ab40aa8281047e0d1447488eb1b1a18342f6862703820ce403d80049c23179c707c61b192e0bf46cbcd970671383610f89209c1311646f34c7f88b231fc6f34deb835e1cca63fc19d18fe014470584bf1c12139c220832f063a0d446f584410672189c2e58667090612042a084a908da11a40b8825b029e14540fe839b09c5382e22c8b9e99c70d4467183049c1311645bd4e07897e0e2204ec09d00d1364e08a888d015e02cc13982751b25381630a82fc9c070df431f863b0bc6185419c8d9705f538066e982fc9bff07f40fb4dfd867a37ee66b837e9ad712dc6b54da187ca36822ccc5990bcd37be2c9837c9bd3088c01080c498ff11646f78de908a2067402888eb11d22dec1a28dfd18fe063c306862706760f946fd8ac698ff00441a285e70bbe186c64b85cb0cce0c0417e8c7f067137f60088345033a01440c88c9f0bce177c30d85cb0cce0c0417e8c7f82a212041c6838f06d219f463f4dfb868a23a4130860d0c4e0cec1ef888c8c1b0ab400885cb0c2a199c0aa815105fa1204140823f03a20dcc3064df9874a37de190831f06a20c8c64983389bd311646f44df58b12063a29dc32f063914e629d84310a7136ae0ba8daa9be706f40c74df1871632c41be4def88a22c626f4cde91bcf115c6f34ded801a366a6f4cde900a21104197831d06a237ac19c862b19620df41c58d049bd70cfc1824de9875237946f3c451171137961d28ddc9bc716840624de1843e33926efc5c705b53776197831e9bb7004c4a54dd981b601026ebc011001a252a6eac20303ed374e30a80049ba306bc3ce4dcf845e093c0664dcd804a160a6e5c1b9031d372604d803e9b8f32cc64b8dc587ca32741bf8dc3867e0e2c6854dc1874a0c841a8833d06720f941a28cf515bd36fe06d803a9b7b004c2c14dbb8b0617e40fb4db98252021a6dbcca51acd36ce1398db29b6b113c0af4db384ea0ba26d8c261032136be2678dad8cb217c26a3c3451a8d36ae00681509b530cf46d3c3a51b4b0d441904da387ca0c7418f8351074a368619e8cd70d0d367e1f2868719ae32726cec31d0c7e0d442f1833c9b3700542c14d99854a15526cbc32306a20c726cac1f7195332a40aa4d9384aa0ba234ec0510d39364613486109b1f185c32d84829af3015466e4d6784d2357e0fc81911abb07f40ca815e9ab31504254847c9a17113c1844cf585da33460a288928c97051425b864a911b015408a810891130bb4449469d87ca09a419e81fb0d1b17ec317468787ca0e02341cc97067919f627284268cf700d40514675856e342a2d7c3d90b5d16e609f85b88b770a2c2dd466d8ae2357a334c13f1acd1996444888c8cc304fc668465f85d63562195c36f0655195e0a08d7886970ffc1a54613827e3572302c25319e914362b8850c8a1315c42844111827e0442087c13f021d15762b6855c8abf15b42af455b8ada156a049c1430125142e2b8850a8a8f15bc2a340998286026204ac143012912ae2b984aa895f15cc25740d98282036206ac14101a9035e0a080d68a9315bc2a4454d8ade15322a2c56f0a89152e2b7854a8bdf184c2f745c78cc2171a2c3c6050b0d17ee30285fa8b6f18142db45b58cae16d22d2c6570b4918e633a86388c6719d4319445d8d0e1172326c6870c99188e34386228ca71a7432946318d3a18c2301c69d0c051976336867c8b6719b42d9465b8d06) (ReplayFast.packedGroup 6 0x3d3e7a78f6d071611542158385077611645164f4f9eda0c2c1bc842b13ba3d3c7b04f4d9ed6277219cc3391e9a11544ef4f4d872211544ec4f4188aa28aa19cca2b0722286a0a8cf4102a23d5c7b68455087a275c4ef801113b60d1471184510c2e18744f085e31ec60eec4d28f4d067226da7a0cf6d02a23d5c4ee8a11087a28ac0088a231c4611647a0861d145a26c41dd80211eba3d344e04f6d9ed211547b5c45313a93da67b489dc9eaf3d6c4e341519eae05447ad4f419e82080c4f6415188aa284421e815114453da622d8a049e83116451683c71e463d4c1918f4112293d9e22a8a1a9ecb11545024f5b88aa27327abc9c713ba114c4ea8f5b1ead3d8e4ee845313aa004421583c71d663c8c4e8832304060bfc30c84190cba13fc28384ce9ec311444f04f5f9eba19143434339809e3d7419c801506a23bbc4834f5d809e161a7adc3a5002210bc21689d713b20c8418f835106460bfc30b85e3112626dc7acc3e51d193d5e4eb89d906fa004431d86151c4610f44ed4e49840639227aac3511ddd3d3e1c58f4e9e8b172c2f88ca68ba73d140fb41518022388c30b861d190a174c028819d031e058c0a84f5386620c7a7a7c9d51e9e2762651c3e5009e328a74cc2031d313d462c98ee09e9f0eec1c24f4d88560fc41c44f4b832a3a127a4c26b19513d1e02682691c3a329a654c19d197a32a27a2c2170a053d0e19f8e729e8305d46a54f3f84063cf613683e7196d3cee0f381c29d7f008c1d58f071d7d3ce60ca806e9e6f164c1bf4d67809a359a6efc1411bbd19d62b686748cfb15cc33e4d6182823582692c1411a493b0e0258ec29cf3012473c45af828216ba342c1410d0936060268d809a2b0a0468a466d828219b2793c1d31e4d19a62b786689e4b0f6c7924ef588123bd279ac44b0742344a771c01f1dc53b961ed8ee49e5711247954ef388923bca756c4471d593cce22783049e630a942a94f2f85c20b9c1164f2d83c2070a795c1ab02b53ca60e984ac9e4f127c2564f2584921432791c3c7063d3c8627284ae9ac30f6c1248d609e3f163404a454d8812153233ec3770cfa34b2451c0e711451616101858506f93c7600d8cc89e3712f41dd83889e330654665c14519953c5e0c1815a9e2b10fc28784689e2710fc287846a9d8b3b1419d4df586b206f46fa4d2584920f6c6924f1185b616b406a4f0f8c9e378632683b08d0b15c412483db0d09377e05b823b1bbe049a6c0c1bb1bc11566027826d07d236042ac8cd49e1b0c741908323074a3b726e5c0491b952386477820311c13c2e02080a29e13011c2c34ca9833a32a40c84f07809a161a6d0c04f1b4132f665e81549e0b12ec238853e9cf339e40c94e4580a2391229ec471096e153c29e4e97889e3a5a781c01306b23322780c62f06793bfe2fa863f03f20dfc0fe838b016533361bf8ccd0a453bf61d68cae9d77000c75d4efb875608746574ca9800632a40fc4ef98a1e13726a0c0111a813bde15e81249deb0a4c2a44ef38356057a778c3e707013bbe198831c9d87007c1ab8ec30af53bb60ef837709593bae03982b9024d3ba61a083430c9d3b9e175854f069d3b96124850a9dc70074009894c9dc30f9c1bf41a987ee10341da8320834706a40d182e89dbf06840d382e89dbb0df465dccbb05fd35ee1508d7a8cbf197c26f4edb87560df276cc44f02b93b4e7698ed79dae0d641ad8bc89daf2f641ab8bce9dab131453a4ed393da279c1aa89e8990711346414ebb87223aea768c3e51bf63a32767c15f04a6056a0bfc17f02b93b361f18ec69d97103420983889d930d6419e4ec7867a3b1666b83809d87178c69d4ec183d20a5c1744ebb9d760c0275fc64506f93af602485869d7732ec1bf4e0f868a3972339c0110ce513ee27d8e0e9d730efc25e83849a2b0aac11b8d149d6f0a9424685529d6b046c0564eb3878e0c82758c42d08d53abe217846a9d5b0d341824eab80de01ac0f580a29d5302cc057827d84aa038a13dc27b05ba09f2459c11f044222ca753ce5909593a962fd81f89d4702ac0814d4b8022352c17f4ea1857a157a74fc68f0abd3a762de81109ceb0cf41a88e7506413a6e13781929d3308740fb4e97873a0c226c4c0571b113a561358ce49d270ef41c44cc187d209bc6604e7780a639da748c5cb02a53a3e1f2837e9d1b013c19e4e8b80220bf2744c39105fd3a1e65281f69933014464c8c9c9d0b0154741c11500dd3a060fe8e7f822a02ca73ec115020939ee0088cc29cf316640404e77885e10b40054da3809e368a73ac3a5070139ce00883009ce318542ef4e6f99760df26fac0511be9324e0088c929cdb17ec6534df59bea0ce2735ccc3032539a608f80809a83350417e4d4d80223532733c171032a326a732c6930bc9398e3df849b0f71398634d860e9a8b34b46b88d448d071a0c2f34e5f87c60e0272ec051067132d665a81f69cb70bb46444e5989ca1aba325c4710c95395e0f384b28c1b12fc3064e55858e394e127822e9ca3056c0ae819503fa08ca6f0c2691bc101ee228807a9c9f014c4db4e4d8d36345271fc34506020cec1c583df070d386e661819080f701ec70d8e3e9c73110c0c18e3902b607b42594e3d88ce1382718c2c304ed3846227819502be07f419f847b1a160e2c2684e0b888610ea6fcc3f51c0d37061a88d328953))) (q (q (ReplayFast.packedGroup 6 0x3f1284cc26d2011425e1349008a12b11545ad509388a22eca2d1cda306622562062c3ad044215fc32085a3194a03140788de68bfb08841d685fca12306f40248e6aa11f12dc67b4da78a9e138a657c3e504d21a746d38caea11b01441359008a11717640bb508988aa2612843c4551321421602780471419366e0078d9aa01b403458a508392a2420622a898ca0ff047c07c466d87b619b283ec0210036276a804c0212011402e010900a9fab31744c2826d07ce0134712c0151c4a15fc32085b1194a3f52830d06103f13c361f28da89bfb37f4786507b87223f2a6d4c5870c8218bc6d446078682181a7bfc3911efd387e028826b1c3d41e61f1826b198d190e32183b29e7f0e4479f4d7f8a1e40aa250c3e3070235fc31f85e309420cf283bc45518d9319622a8c64a0eb1154583507380a20cf2629c45518a53fce0b481fa99773fcc65d4cc3803a09ac0248cc2a0e30e940fe85d2a0df004c4ad4cbb872232ec7d54f0380963c0a836c3e5173537f61f183511bf93a6e0268e9aa0d709bc662502fa05e41a622a845918b540be8178b949fcf3f9c62c506788aa31aa81bc45518b940c68189037160941961109020a0c708741108ba29f8b3f146715017833a3efc02682690bce405c3084f9d80923e72830c1fd20893f4e023801b023e3f4c2bf44318862143c686852709b9417e20c84fe8b9b07f42e6505d8a1e3c5482dc46f20b307c425950578946149282acc85032a3e52829c50f0a0140ee2f3903aa0a30f8c1358c98917f0eb445f8de6a09f2c7425a8b1aa09b12d4822504b9f9e24ea824c561208f049c2c8c5910d65411628784e0a0873b84811c63f20461912820c4b5207f143c27f503d88aa2d1a81dc5f91acd40e61f4833a9e63143c0af8f3109b940de22c8ac6a06b1a346f3503384d62b32818c45508a22b2a05ec0f9017a07ea817c451173140b600a8021129d40ae27f902988320c82813c3591a7540960098f08a04732142fd8d669bef0d140278df6a043290c10e8acaa03f15040fe84e29e333c6464c4ffd86b23ff280ec45518613f062218fc0a0370f9402783450c2d406622889649f3b00747ce4d618ae23582752c2031d4a3f2a661ccc31989405e0b68582a02b10fc58d5013843a36ea0dfc1bf0101404622a8b02a01f0e94062500d88aa2d32805c04d04d2402610e8e1ea00f1154592500580a23dca801c38b05fd22d61f488b4a003047c1348e789fff06740c74e9182e23a427fec1bd0b2d3fee4ed844513bd3fbe21e8fee9ff306f40c94ff788aa2f827fac35918613fce1918da29f4f3e9c0fd4ff185c206ba30bc617060122c61f286450c5e1a1c1d288b09fdf10fc5124fed843a2e1a7f5c43d18493fa627e85349fcf11545cb4af188aa2bc27f2cb7108aa2fd27cec5831f393f8e1a282fa9faf0d147eb4e05868a38127f0c19d1fb93f7e04d806a9fbb006c725c1bd1c953f6e22a8bce9fb32f3c22a8b629faf014417d4fd581f202fc0fd4fd38b6603e2702c5851b46189c1918e049fa3368c00a833112ad3f3e1988da2990309a46404fcd858e070a7e5c6450c3a3dfa7e4c45515693f1e00d8f089f8b03bc1c04fc3887e30a27e0c43f167d3efe0ce8f949f7b006c75e4c95809e0f9464a4585809e16127ccc34519b13c0602783571f323c027ddc43f172d3ee621f8c589f6f1a1c189833c982b110460a4fb587561a1a7d9c19d0bef09a47ca85f7194d2d5621e8b549f6309ac0c94f95809a3e527d6c43d1f593ebe02682691c352d562218b549f5b10fc5d44b55887e2d5262ac43d087e315266cc04f07ca33647d5c3911d1d0c461c883109f5310f421f8bea95ff10f421f8afe86230c5c1888edc829f172c0a74fa781f216d42fc4fa5809a09a445740c381a6030a7d1c02306b606f408f8e789f43116c58c4f9f804a00644a845cd8a8217327cec5e71b953a961348ea4982b10fc21e8c1495c72b8c1348bc69f3708740fd4de39bc617ca7ccc01f1e113e5e04d80689f2b09a40c84e6f9cde39ca7c9c45b1f23114c5bd433987220ce231ec63d195e168407680c49f1f2cf422a8b108d2f17ec34b4f83867e3e0a7c6c02307563d7a23dc327072211ec17f4f8b87ca013c79b4f89809e0f947ae8f009f0f0eac6d04f8583ca0ba27c1c195012201b2720c5410a69185e72086169f03186c6598f7f9c6e0bfa6fdc3e51bf632727bec3bd063d3dee08a80ae9edf3dbc4f04f79874a3d4a7bbc4591eeb11545164f73868a365a7b8c0a300d13dbe22889dc9edb0a740d74f679ece276276dc215053e02ba700c10d01ed36960118582995b0a5410a4ca99db6003c1938cba8cb7150c29145cd82aa120c32d85cc917f32b41be48bd88b62802060c2690bf63c1c06081fa9163369474648af9c3a07e2456c3271c0122ae1348ca891470d3c75548a1869e01ba44fc8a11146227c07588b0914703c445148a1914222fc07488ac912b22f445580b91129225e4de89c106aa26ea445c88b115e02dc44b49a7934e09a44d0488b817e02ec4454e8793ce115c4f845cf82a63a1c2e741ad835a069417445578aae14027b1c3e51b460dfc1918cba9e9f0e8c0584dad9b5a13422c2c3e5067511ee30c8cb11db50ce6101801106fa161431d85cb0c2a055423d8e72861f191430e837d061e0bfa0a8c1511e9e0ce27a0cf4113bd) (ReplayFast.packedGroup 6 0x36543224267809e2cfc4bd82478306056c0ca8d9081eb02f406080b501ea10fc13382471ec60e2c861854f1c0a0054010907d1f72254a123c0b5018202f407a8267002a008421f8247162243144a642678a1e10fc25d8f5f1f160e941c58d0d0a0641142b2824b0459091e07a843f017a12ec0608021048e0e2c82290c303fa153c62b4247a036125c5c340f5818203d465d83e5009e05447af83a51ea6091c1348e2484c7051467b4247a016255a0a8c0211fa103d606080f521820e447cc8f8b004200545888b872172253207ac3e5009e43041c88fab04063e2c31d8cb71bd200542e5865904ce098c47188e502a60554267824703aa182a05ec151018202f41c6800f05ea03d421f83dd074e0f7425a843f07ca1a1c1bf83a507163d4c8228213128d0e9e31f8645190a178c2fd83e5074d0f7621f83e515110bd60608151071a02f41f284e71f323eac31f8645190a178c2fd82f5074e110c21e8b56874f003c027833d06a23bbc6b3894685eb3eac32285fb04da3e6c17a40f581ea2edc1c7c21d195d03d61f2804f04da03d417c85850c5616cc6528cb101f242fc0fd40f581ea3cf46fd8d3903fa0d1410e90da871b02f41f2804f19760e3421f84b5071e0e2c82283a703fa37a41098b1e871b0f748058bb6817b0f940278011071a02f421f84b50a1e0e3c1c59045074e07f46f4845d12b600546cd85d31ebd11767a98331074a11bc7488686871f10fc22f8f8b004200547e7895a871b004465d40bd8022013c05e838f071a0f7448088ff176e008410e90091bd23d7c2c1826704c607fc1d285d10bae3d4c4ce81751b5605bc0e7860719450f761f2804f04da402471283399f9e255a05ec3e5009e0dfc7c5863f0c8a00842d885fb017a2eda0a8c0c1130a054217ac3e504da013c1c88fab19b2333407a8f3d1a0e18ec17a856f098a34e4250813d016e0f7422e8ee882a30f940a8800f067210fc4558a8988be0e2c1d348ab887e43445a1433986723f04455433987223e647d586450bf60ce40fd81f704da07f48708ef3187d0ce605a821d15122e3c19c8b109157003c59f8c4912f609b40c1815b1e56065486a8c3a82a30f9402788ab02a20e447d58f8b0c7e191401085b10bf602f45c74985930a03021d3c43f074d174e1d285f90ba52616008804f130a0544455c43f096a0f9402788ab071641140fe8de9171e0e9e13683a69bd3008480948ab88be22aa4c2c01107223cfc455cf8b00422e3a0a8cc4921322e2a060c0c11bd222ac1768985085e110c21f8b13043a37c40018c8902a206e47164df1a0162c4a4c2c8ab1be2003c7dd84551e860e2c1c88fe72186153c75289849f770bb425d8b13129e051467b8e389e8709a410e845503f617e4659837d074a3d4c4c24df1915612ec6f88f431f763f2c1c590452016084c5894df187223f2c2fd826920163c1c0fc8b13205a07f46f84ea586624172455c011115610fc7a183911d4922ae00884bb1f863f2c1c583911e86411486181fd0a9e402c4558b929f8700447ddcfc720163c1c4eb902d1f730d8c7774f43809a425c5cb4de99bd2110c7e18feb1f662cda6f4cf43166e2e0c10e804d04d2402c0078de912e93d0e008900b1705125e23884969dc311546134d958bf63852630c1fd0165315e4558b86892f143c21f84bb0a9e3be40fe8497042e158c2804497802207dc6ca85f9032a186c7a184969697104c28245b980223d1a2abc2130a43060c68d445f8a1e12d413683e71dc23cf431f864503fa1a442fd8ef903f6150410b85570a410ce679e831f83fa3bca060c5b9018210f421f8443185a31845a58c5706720e94215831f08be40aa62ec00f128d16e606084430b723ee479f8b468b73030422184551f763cfc58943018bea07ea060c0c118ba03046138b95043a34e41d28f53130a003c7ea40c1860203041c8838b07ce09b422a8b97074f12d482290c303fa15040fc86970a450c0622a8b9a81eb0e9c1f3826d1dc23cf4666863f0c7619142b7828d0b6218542fd81fb017e03d2060d0d3074a11541808b8f1ea6256c00780c11f950c061f3826d1dc218fc64286910a4a128c74d40f59a0e03d4001840906020bfc1b785b8a1c32e3c5a18e991891434e869902306f902f613680bca1a711545cd8b1307ce09b479e8f3f199a07f45cb85411df312d477c4d038a9e340a76ec01d1355378e0088edc8c7b114c5ca4381833a434a077c02307560884062838101e603bc6f18de68703008c1d5863d070122fe13488bea1bf11646154d5f990a32946af50dd88aa30e286dcb1b1de62ea286ccb1d1be2256286bc19d21ab0f8c869c345193143461098df112fd433e2298bb2a19b115462250cb88a62daa863c45b218d432609a8088a18f114c5d74de98c22060c6f450c5842637c2861c4b50a1e136a860d00b17153fb622c8bd295133fb4544501f994a1a4c80f81f8a17f02fc778501fa03e148a77ec2211df942f67048b8d2177115422c8c42a173060c79550b7984e11545c150b587ce30b2859c455188542c622b8a58a15f153c24745a5804216942c150ad88a22c92855c45517e142a60d58ccaa14f0e446fe50a583de028a6bfc4b51afd428e5b590a188a22dba748ce910c75427e00d909d8096160a84dc1b91435425622c90948b4b0eb42d24fc5849a08ba2d2c5a51966)) (q (ReplayFast.packedGroup 6 0x34fc0aa502b90ea215426387d6a02b001c40380e90e79404e0f48d109fd7001c0978105011e040c1f982c116530a6c13c4ab99022129c3d24aaf828a2abc0a28b2904d22ae27e8c007028a0a5c7e84fe787d209bc4034fd58022388a738ce711c453f4603581eb035d3f1622a8bc09f87179c2da80f689130a940a2848903da06ba5a1c007168535966b28ef49f83001c14a8b4286570c341954fbb83e612ca7dcc45b15c93ed608282c302111c5e38f82f30e2d00e601c8d109f4710bc2364f9b82ea1d9a212c3670849025e0ef80969f1b0e744a3405b81b6016c01d4983820a0a6413c493f81b60332497c92f130624fc4c38fb312c13e1e20683889ef312e41cdc39b128d15f62be81909db30bbc76c449985da051467f818309320cc401f4f6388b22b827afc04b06ae3b324a3c94707093d6614a82e8885710ac75dce93077a3d5266dcebb0722336a7aac40d064111ee007847a9d8b0f8c7624f43877637e273ac5870c5e39d419e4d3b86ae34ea79fc1fd1b693c9e36181610d7d3c5e1dd8ddc9df30f6c3454ed9897e33da75fc26104653a961778dde9a0711146814e9187d23f4a73ac07d1cd5399e0de8e6a8c2f0e2c30b4e5984d23e8a66fc47105d6337a712c3591eb1054e00881529c3b00340ba8c8e9c2f329c0068e1c9c2b041413b45338a6635aa702c32f1e4537fe25d82629be30cdc3204de3867e32626efc4bf04c51a0e341818e848f005c1234d4d815e07f41c58d4c915b00644564dab9966325c73a4227844e14326d2c44108dd36562218d951a35366e76c8d959d82057a6c8c9d713ba0d544ea4aaf84de09ac5574cff88863c5a353c51b0aba1a9c2a44ae58dca2b9485a8c228dcb1b9461b83e915cd1b961f283e315dd109619b83fb0c1e194c1f6432d861a0cb216ac42505b20b5424d84ad895a39642af46e1837223a236fc6ed0dc2002c36f818b0dc51b86370818b0dc91bb637586ed00151a7e1638f8484131a7c67f82089aa7113c0ad473d8e761cf40054d39853209da690c1491561341e1648fc499c70ae40924c5784963482608c54f08e2385c29e4c079956013470e4895873e315c25c840b0709222e445889496a3011c83f4ab395660f941f38c0c956730441f48c0695632d1455c8ab307c62ac25a2cb5107d20f9c5a24cd997662b1c1f48b94996b32d45d28ac307d22e4265accb507ce0f8c5604cb5a0da2b32657c25501953236043841b0115320e1408c608bff17fc3594c61847e36322f7c5ef0d65315e25c8386988f0b1c0f382e896af0b241174b498496094426e4b4384f62cfe13c8b3b85860412544c0071cf9261620a853e928f102c1c349018722378a47fc10308220422472c1b9037a2e7a460c7b90f0a11e43de48bf8426354a0acc1b91f3a05bc0ca817102b122ae0ca8f9c8cfb04547b844a1843a00842504629856a377a303c1430cf9163e2b7858e8bab10fc77c45d388b642ea2d2c43f2185168e1b58f26894301242bc8de90baa06e40b781491f39125e22a897888bf0454081445d84aa0852218c43f08610f7604083df04c2047408543a7822a02b21c7ce671b0d0e360dc8ce486fb05146414339852e09da133c54f0a6903be0868c6081db0d5c7c340c581c602c205ec0bd08b6031407680ef0886003c22d82670306115c4ac40ef8022115c58e40ed818a02f422d80ef1f1a2e62062c0bd018a003c22d80ed08860ce40c182668673253c8118fb484cf05740ad81fd032a054613481f90bea32147ca40ed88b600442298b18818b02f4062843f096a013475f82691b4a0e2c2fc9060818b02f486383911d7d02f605e80b5046205440628011001e42f41768267075a088469c845901da0ce43258e3908a2255219cccaf1625099e0078011087e02d4118826721b2084c58e426785da003c008821d067209a422a82670c9638e44cc426781ca0de413d83f711820f9c07ac3e518c503ce22a8998818b02f407a826704d2031477e83e508a22e52076c0e506f209ec1fb8b9b04d20f9446040c5875a00842d280c50bf2379c07680f30c51099e805804d04d22e641f28e250b45091e6468daa82a302f40a88391048e099c008800f117e0df432285fb1c2a087458e844320450df61c88fab06fa3de44c44339995e2d22133c24702a20e4405e8f63117e402c5cc424782a20e4405e82670006004400788bf171a2d044be821d0886091a133c151072202f445f900b171903b60108ce301da03120a8c0bd071a0544007826708b20ce45cb4267976a0e3c62f415184ce0134062802102a22e5a1c6c0bd188e11645c542f5a0463eaa133d00b176903d605e90bc8183013c71640bd817a12ec06080f50022003c133843f0a1e0e3417a83a7068a32546fd862b07163294658904520e21a1a1d3c43f074e3a944a943a785da192c82542f5887e12ec10e83a707ca087417a854f087e3a94843438d871a0874588855712990e3621f84bb07ca0bd42a7838d074f0d1464a8dfb0c560e2c6528dff20890e3621f8b3b218a25da17ac43f21863be41c581fd1969099e07a800f00220304133838f05ea110c21e90151f322c5a17ac3e5009e0ce47d5863f1966178c81d833d1eaa24ea133c0f5001e004406082f504ce2e2c588894d1f32060c7958b8685eb110c21e8fc11f322cea133c21d001e004406082671f56) (ReplayFast.packedGroup 6 0x347c79382510056347c380825d04b619d401d80830a26051412b823506da1bbc23081db0f821e8403b8917120a080c48441db83b605843d383d90d151bbe38086ef0f7205843f947018fca05843d746ef828a1bbc3e087a1093e035a377c1450c9e058406b849b0f7e105420e80cf0dee43fc39a4675a1761ba2041c02b04b6094412e80830cea1ba437986b5005a1bbc23087011526347c85d87c49527001c17382df038a022a3e2cd1f0b4e127c03b89dc8ceb020c3e2802b0a26094412e80290d8e1b0c364851108c21b4433a8415082e249c36b80cb0d76347c24d80b70b4e0584530467580521b0c21c8007028a0c8406786cd017643d427a86d7081e10741c480892186347c0b085a68cc30f04190408385ce009c051800704b6094412e82e305be020c37490d9083a436a041c2e7004e028c5498927005607743e28513087210d40a2825b04a208d417182df0282438c20e812f0822020c13b83890a7e15448168661156220e442d87b710da127c33a4ab1996a05d455846618ff21e843fb8d2105761982871c00705ce0b7c86c502d85020a344074a9385ce009c051800704b6094412e82e305be2a4c374902d21b2436e21c8435082e04bc208808304ee0e2437e90bb0a7e32d2549c51105ce009c05187c50056144c12d825104ba00bc549846121ca436c05d80b71032105c39f50db863a10e400390d1011e1e9c20b81350822058440c8389218540b600382e705be107486c4a93887205143f989270642033c42f80bb21ea13d4439840f0712430c0ba821f14911f16013802b04ae094412e82e70dce40b401786c10f8a028c54984610fa52a4e3e386e70f820b9c16f8927019e1f3405d81c50f3e058424f8a608cdf19bc0934927800e0b9c16f90da8c9f1b043e380070f3e022c0b08077120d169e37180290d7d0f864a48957040624ea06bc94322062592015c25b21f21dc428885130056097436e814104ae1d8c1288765028a08d4173892708c21df42b9836b220a033c3bb90e307a243d406b84f50b4e16a43c185bf0c9e103c20e87790e622a4c1f082b5024544163be87710dba1d940a28415082e1e0c0658731093602dc5398a61043e43d2493c6dd0eca01043b4892707b2105420b80d90f061cc488085a7056e02dc78585bf00e2049a87cc25704b61d8c289825104ba43e2549ca93149a080c53651038406265a880c6bd00761dc436e8765000e032c3988089016e43fe03a8902924f1b740a280cf21c6247648e89210406249a015c25704b61d8c12e86dd04a21d942898439028a43e4288802b0642033c3bb90e321ea13d43c1840f0712430c87ec21f154b29ac1d48a6e8057144c288825b04ba094412b876321f21dc436e876505ce0b7c20b841501961cc43c180b700561da4230877d09362a9453990fb843e2982015c027085e001c191802b08da1af486c8d7ca1f310e420c8b4b0dba1d940a284190836104c3c180cb0dee1ddc87bc4f521eb29dc5288203155143ce35e90f180561da2877c221043a2562876c02d0ddd1f3e3f887cf03ea201a363c029005e1b1a875c4150a6943a60738a36a1cf1d840a48784a1cb1d9401787dca1c71d9405d87768def438c3f680b70e9d1bc6065831d085e0c1437486ef0de21bdc37c86f30db60bcc18680bf14f1438e05c80bb0e71438638a8721061a1c6a86dc41721b307140474085810a347a690c1450eca42d469087f0a1a71e7c3eb8439086a104c20584150f8e14d43e787d9094e14645d950d185ce0b7c0e250c394b229941d48a5ca1771b740b086e2a16b1e24030870e98d7105c06583c884cb0994134826b0b23048c2c8855c961715cc0ee8d8c898f131c121850a95db2bb46358aed081a106420d8413217642d48618b0b01a2412a585c439000e10d411880cd1caa093c11782bf0f4a042c29f826904d62c2a85ad0b514ee431e06890c5819a394e15f8e52a1772bb4209841b083210341a880b5004208c485d90c3218a27c485a8261038e39e43da80bf0f41430e0dc81bb145942ee5768c6b86c6174a576c439212e42ec19090c3218e104409a812f071208c4868821d0fda1f943f88c6b15da0f9461a4c6b87560d5463550d1a12e431c09a90bb064241c2863d0bb0642425c003808f1caa41b485d8007212e023c72a8231036202240f290c300e2014410e873919ca0abc134826b024a171c358855d0ff20b3c0e250c3a1760c8486150bba12e001c2058417082a022404781e5036242ec8629087216b10e400384350a7e042c85a50c5816a08c40288439000e10d410e87f10e721fe467282610a3a03c429f810b161542ee0039097082e023c04481e5082a102c21c84352176421c29f506da0da2a32861c45b17a5430622d8c34a177105c2058007217e042c85d90b515562c2c1dc826918de0f9440350bf800e09ec1608982a177105c205800702163f9c85a8a4304d60ee440383e315f5425e0e39096a16b2fec7f38adaa12f425c22d90bb141227c451683c3037642d285dd09708b606e43d7835918862fcc1e190b5a09608c484cc21d0f41425e22d8321141206e40e387af06b2310a843c2c1038941fe3f6830d0fb939560668e5501a141c622d8a8ca0db116c53249478872251a830c439076a41767c38320a0972994822c455154940b601580290f8a119c3b14d3f8022)))) (q (q (ReplayFast.packedGroup 6 0x2940318891111e2274442807503ae025288cc7210875231e23088c68f1b369c1088471088a153c24884b709b6369c12b878d102f099c2b3879589620ba23c6c471088a153c25b84c10a2e102c21d884b10c644643c943978f1a206c3ca8865109a0a4420083d3072d1e363c683cd102e0c3440fcc3108aa2e1240bc845106644643c8478d902e207c3c683cb22330a442008396a22b11c42a784b7222a0fcc2078537222f0a54676511584ae099c889c2cb1e4b158c1174d138896344a344cf2507b61a2406a4d598b4a356478a511187760c6a68ac5870c4218bc68a830e9e070f94781510f84d236b61018dad194d442e25e8388a20b198c682833319fe14840c180650152010a1faca6108a6126452c41a18342441452f41a18022291c007891f19fe0044523910b14aa084c531820b03fa06540d090bb02a2299c51a8db3111a0f7c1fa8a5b14ba44361a28cdaa2170044523800f0a42247a882c00f0022441448f510985da441e52c845314c1441685c8a46a207014c646c09b191944060f182c7038936f608a8d0e919301247ff458b8a9e162a454c0db0079229e0068dbc914b1ab432683b28d6f1adc45284010806229a452c6b7114a102446446b787fe101420388a8805b00b401786b6a1ff134c1d150f9801223fa26ac2a109a943ce243834e9d3f15b43194d098fb21f1c39b879f0bdf0ae42f746ef81a643cc880434b86d215b41a5463386de0ffc37744278ada34221a5c3ff07a6109c319834a899b19642664b5996620e445ac4d278ada0ac474f8c8291e315b415b84f511e2349a242c4850aa5135612b84d50429359615e855c923b359448e50f7882a099a6d3c4b7088a369a214c40d0822023a0f8c50f08523c5423781f10311099e25b847104cd43b625e8eba99270d14649833aa1c712fc7c64319864e003c00c8319067a0e941ef82ff07160e0a86dc0db019543661018dba9b37113c1618d9aa0f7161c83d4e0b828a382a716c003043a38b27dbc3e5192e32cc7db462d993a18b432d50d3857e0b2408150c9810a0b3408150bb800641761358232813b014c04e4ec980963b22824c11d074a034268ac31906f60cf2301c3bb20b909c614081f51a2a180c1384ec183aa0a2416d423b847602ec06a4397872e15226b7c2c11d81315e14a8c56841313241048d6e8cbb3d4c2098eee8c330e44008890104060bfc7e586190bf619740fb8ff989de133a793c34d0cc53c7616e82e503853c3e0248ff89a3b078c68e81889ddb092c11782dd04293b6e01482290a05017e175805f1ad138362e881529ae33b6c0584617870a0f7c30b4c0585ca0b9c10a4a938b7e048a493c1f1049a0ba2337c03501c517be03e84a7209107062b085ef038118de12c81888bff168c03e82b90cdd0c1e1b5830686c30dac24f85a30c6e0d82112c55d0bfe089248ec40905260442445c35900963c723f0c45b15991f7614d82e88f9f0bbc17583a30165025e7768d71012d1f1620d841301991c0625c839f07091536149854c8ddf0f4c17986348dcf09ac60246df855e0492366c3bd07051b1e24384b28d6b13a42ae467989a61452263c3d5098d19de1bd8f0e8ce3097407145db84ba14522ecc4f50ab90f862b982b10936146c684409786ee025a1aac4bd076e0e220edc8e513b1021614a82c105d1020e6528cb10d2607e41bf84c90a4500ae1aa81bb198d00a612d825704a2097421c85130056020c206841b0832104c067838903b600a437490e508c20f82014c4390a0a00a437b86db017e1be2014c145010a176401486e70e0a43dc37c45d9828a1b5c36690f70d810216013814505ce021405183630bb205d40b08a510f7e13d43da45d9828a430c5238a5514c616ae10187cc87c3009c21c8505028a0b9c37487f90fda1fcc37b80290d86021405187a106c612748618175149d076e28982510106106421c84130a0a10341c4825d019e106c12d825703b601041998f4e83b705140ed864f07c2222c48f41db828a1ba43e086f7123905e636390ed0d6905de5d7820316d5020e041802b04b6095c128825d046a14440ed80cf02ee176423080410c9e1ba43e087dd07b202b406c810d0b5642d42ed814903aa05e2327c6ef1c1a24a22ecc1db04ba094412b825b0a2600ac0418177046a0b8c17382df0bb117760ee81d50f3117660a281c50e0217740b087b903ba0dac32781790bb219c425784750aaa06bc460464f82c21e7c8738061015917763e087f30f4207742d186770cf216f42ee817902921e2403290b50fc20a2c203811282ef020c0158513028a096c12b825104ba08d417382df0c9e1f043f283e1008211843f981dd02ee176433885a3038a1e82327c1db0a22020c2898439085e10d412d825704a2097417182e705be193c02083330662118454986df082a102c4938d1f015a2a24031806104ee124c29f855521a61f1466c87cf1a431ebc41e849d108d1f3e76981f515711f1641c87cf1da51b7e0e28a93019e1f147a783ef04f202b403086df0dee382453246df800e1b7a3e2c4390f892ac603e8d90952710e420b84110f8b0e247a740cf8196105c067464f81462524877891f026a032a0edc511010600ac2898007028a096c12b825104ba00ec0ed894907c21f0432790ef1a3e432448f41db9526076a377d0ef044625a20edc02b04a2) (q (ReplayFast.packedGroup 6 0x122e3a7874709161cfa23cc40d07e609dc19c82e5085e001c21a8461092207141a7808f060634147b84209886a10e429a8d0d0a0a00a429b82bf045a033404a840d016a139c433875f10f6211c09e856f07e609dc19c82e504fe0a5414c879d0fb21cbc204848b104200e41f78783047e052423c820910b20c0c81f83a288f311e4230887289170f3418683690c8615d21e9c2bd0b210e666908e63094e127c43942258e8620c43d585ef104907b614c806e81d705146564095887240fc21a8d0d005210e429b85350a0a0afc04a822d019a001c07580a700dd03ae68684390a0a00a421a8537057e14d404a800701d6348c03740eb828a0b94602827701fe02ca04ac33901fe06b47e8403fa02a03ac0738752805b12dc2a78da7088a136c12b8095053a08940f682e90bfe0b14133840d044a369c04a81ed096e11142a784db04ae00b414e82e90bfe315c1618399007e3cd4162826708e20bdc2458475098210ec03085a50d6e102c27b87150e3e1c2c38d872f0e1e1c8438b836907a6129c47844f7827e163c42a881d108620b41a5887a873312dc222854f09b61184112403f807e369c04a829d096e11142a784db04ae08940f682e9005a17fc1628267091611d423185330daa1db43b887750ed20d2c3c142f7859e0b0429b403f896e11142a784db1b4e095c04a829d044a0bdc2458399000e0c7403580a5019600fc27b8947079113de2a785a4807f032c0b8803f0de216943774399888a12dc0168cf085b31e344ec4225805a12dc22284710876153c2388445091e12dc26d802d0b4a1c246d380950c0a0b6412b84750982001c1128e190c0e019404586750732210c43786d30fee1ef403b84af82c2127c4ee43998a2e13dc35084e507321b24696883c8733145c27b86a109ca019c1cc81dd095d0e66393885f0da2214409f836d073112be1b584ae89ef13dc2a680670e3d18162a78471088a123c12b8475096e1304302843b00ca019c2b385370c0e1c642c7870b0d721c6c38887268e33210c43786d30f7a1c4603b8d448e13103420c826685b3089401684b7088a153c23884750982145c21d87710eee1e043ba877d06d60e6427b82d91e421a821b0c30d06c11b5609e8143110d19d670c8633857e08ba303c2c1090100ae4d3802a87330f2c1cc45bd823a0e9437b80bf0dd11516397870b0bde1c6a27bc4010a890e662b784010c0d010e823855a805b12dc2a78da7088a136c12b8095053a11d426085170b4a13dc24581ed08c6118417485ff058a0b0c62b82c104ce00b420585bc805b010c1d280d10059010e3a6875d0e8a1d041e982f3073100b601687a90ed6208c3ef84f502c202fc532402d827a00b442b887d1d3e20ba016c3cd027a163c31987ad0e321dbc3f180a500c200b40b080bf0086247a319c56f06de1014303c60f0d3615122dec75110522194426881b027a16f22ffc4b7182116f62b7863289ef153c22284b709b602546d38257035a12dc222854f09b611c42478da704ae0254112806708ea130417080650b7a159c20684110a6e315c16084f70b1e215c43888650daa0f2c201860689ef1c24394870d0e3a1c8c38880bf0bfd0bde238854f096e07b46d982e90ace14da04ac095083a10441334095896e11142a784db08e208946d3825705ee025470c8397857e08b217bd11501a1089620590f6812b369c25b84450a9e136c12b8095072e0bdc112439788e2153c25b8397081e14dc20684b18012023c04481e501090e5e00482670a7a106414a82c5011e3e1404442f785de0bb41e4840b09ee099a112c471088a153c24884b709b6369c12b84b10b7a0fcc04a82ef05d60bb4681833f08e211142a78491096e136c6d3825708ea130428b85a508c212c41b285bd07be103c29b8261072e0894884878d0f2a3f4c08f87410e9a1d743a883cd05ee0e62112c40f0a6e09841ef82ed044a00ac7438efd1df62822112c40f0a6e021413083df05da089433a8efd043a3bec3d181bd188519d617683651da606e43d845bd84ce14f42b38f58844b0f7c207853704c2205c025833b0c5e162466240959a0611c4222854f09220cfc25b84db1b4e095c28b80950b7a14dc1338261052a0f7c2d2846308c212c467b840d1a2644540428db305d2001c18e841108160aa404780d10cea02942e98224903f0eb411187ec902f2a1454a8cb914d9089606883790f1a1e5411290c31b3e296a3cacabf08ae2b2a112cb51023e16c439c874f0ebe1cc477f823909ea08923c6c9b713a2269405e89d28ceb001c04780411e161bbc33a86f30cca3642377c6f70dde05e44908929123624946c0891e8ccb1994441887f00fa2202015c9ad1362269401589aa873310041cc8d3d0a8916f6222854f096e136c6d3840f08e211142a7849104ae16f204ac471088a153c24884b709b6369c12b809504ce16f629e82c5052a1e5204ac445096e11c421d8007012a0e941c2854f1b4e103c29b829507e609dc2068ced05820b0c190808f0a0a034421185bd14de2a6451f8d8114b916f61d7881e88472e8c84b8c5088432a3454a83571365025623884450a9e124425b84db1b4e095c10888170f1a369c6818471088a153c24884b709b611d42058095109610ea04ac40b082210342118421096e130428b83d307ae231c2a286a10d4616342de8d632232) (ReplayFast.packedGroup 6 0x85c12782bb0c6614dc29f873d0cf20f7c3ac84e9079e1ad435686b30c8e19341d8810f16de06ec5f9410f828a0dfc32285fb03ee090c140850b11c2080c6c581b3163903563af874f012a10e421a838b070a043c06a853f0ea60dec14290c504610a163a780d10e7213d45f281219746087454d410f8ebe1d3c04a8439086a145c29b875b021e00a431980d10e720adc27a85d90d561ab434d85a90242130426480eb0e6d048631987390eb60f2c1c58439085e044c2718ef50e0e029411d86da821f1d6c1c5874f087210bc26d8759098613a408781131ca60342089cbf7176a08c4554821d0e71043e06686db04621bdc55440d58e9e0f2c3af8095000e145c297873d0562043c3ac84e90d6a1aac3568ccf0c8e16a426387370226033436d82310dee092406a4113814a1c1c14284030225043e3af80070a5e1cf43a78095028a00a409084f5021e1ce2090c14509aa1cdc003852f0e7a10e41c583850e9e025409080d10e7207d453b8be50dee0eac36d8bd303933d4c3384121800e14bc39e814500520254087c231045e395406682dd05c21cd42ed854f035e062c39940958872139c2828d0d0052025408781210e9e07243a5840d079610e421a85170a7e1d4c14d82bf04ee0fe41bd822d01ca0fac05a8de10ca9072608780951a1a00a421c8505000e10d4206853f05360afc13b822d020a029c0664121821e103427384390a0a34340148095021e0484163822d019a0c2c0e480b5000e10d428b853f053609dc072810507a60caa185c2c7045a02d421c84350a2e103429f829b04ee1a7c62380e507a621cc1bb86d6839310e42828d0d00520484163822d016a04f404a84e7086a145c0e4853f053609dc62380e507a6219c436887307960fe42b98676839310340874121821e025421c843502420a6c0e44121821e343401484390a0a139c003851702420d8415f8277045a0ba407280b506160f4c3c181ef06590d860878439086a0722196c08706c904860878d0d005210e42828435024202d411682bf0393103429f4121887240fc08780070616343404a81c9010e01c40a284d5005210e428284e70a2e15541b0832d027a0afc13b82e901ca07ac1e981210fb21efc439879d0b8e08fc15c85731d810d860f982e9057e0cb62068f048617043c6868029087214142738007086a145c185840d0a7e0afc13b822d01ca041406683d310ce1efc15c81230b8619341d983cb0657029c42c41c986ca043e087841e827f05d44ee410f828a343404a84d50872141427380070a2e14bc08782a905c208ac163808f027e1cf43af87470e6e1cd42ae84a70d5e13940e4873103a2349c37088cc8393118c2d18756827f00a409f8d11004e119c23183990656359435686af0d62188c27285c703921ebc409883d06e63ca20e4c1c90f6a1e9c1e68369065907260e485a310150cae43388470f7e2084439807d06c104fe09e814509aa04fc4338811108e1f643c187bf050208fc0e8807d0812320c6c582db0b7e18942cf86df024e039c05c872f0e0a19c4053802710b2024c36b803500c6208419588308813232c22a88ce827f04f40a2856d1aca1ac434785c7027e077403e84a7039227344ee89ed0f861d9c100817303fe36320eec79f0ec211e40ee81d50f7212243c241c980fa129c36f826913d904fe3ff87c70ee21ebc0e88c82821f025429781451a1a135401484390a0a139c28b822d016a043c09f813d039210242b682bd1aca1ac434785c7024e01c40e385451a120a9c17481cd08f217bc3ff8c830ee111e63d28c830ec1102640887d90e5e1e0c1578281054e08fc2048489188e0b52204c847027a21cc58585bf024e01c403e81c70f7d072609f80951a1a00a428b81c910221cbc15382e903d2078c16ac79d0413062c3df41c988721414014822d016a139c15e8d650d5e1ac427285c7024e01c40e48545054e0ba449381cd03de0e64287855508ea12ac3688075107904fe0a28d0d012a135401484e7000e145c39e875f0e0e1d1c39b82b1054e1574174868f027e1cc40f481e30e66062c39a413f839a15b41588c8302860b5435d81f30ead043e21c85051a1a00a411680cd016a0254297814509aa139c0038517021a04fc104810f0ada1024245873d0562157434784790165122e2738517057a359407386b10ffe171c2f781270f4a01c40e344798152119c23087370e621d5c0ee8c828813145c27380b504120c8400383d30e7a0a14158855d0d56333c49f8111080e100c3a18d170e95043e04a875f0a5e204407382af087214146868029045a02d409185c1199e14bc4088285021d082610488670ebe20444238821055e039c18683cd02460ecc32685c2841311e410487fb08121cfa23cc74f100a102607383d28413001c1e682090e7a1d1c158830d114a1572104c3cd07a6359407386ad0ffe193418683b2812b343401484390a0a139c21a85170a6e14d415f822d016a02542068209091611e424f8409103a218c3ad8843079a0c344528d64893f1c1c39090e10e2a35941e688a4891703fc69c44099a1a10d421c85370a6a141415f8029045a033404a840d021a11e42048293027e08242b680b509ce145c24583d3057a359435586b10d36171c2a5812701ca09dc19c82e500e211d421781451f9a12cc460846d0bde01cc0c480330d91))) (q (q (ReplayFast.packedGroup 6 0x202a01cc56d027a09a409185c50b7e171c2c686b10abe08ec0ee87851a2200e401980270f4e1afc0eb8375013108ee0c5849d09661e62104c2d51021043e087823b09d20824408423b901a062c3dd4207812a0344066824f045e0b8415486331caa02d4062804301aa04f40a285db1dda044c49f8189047615b4274880d0f761dfc1348206847704f440887bf10f21e0c1348571040f07445498c8282271f6427487d4818b010c22b80c4821f1e74274879a818b031402180d5012a10e421a810f0462044c100812100523d5428a81c90a6a153c2de8a7100f629b2100c4e909de1fe2090c87909ea1fd2089c23114d6044c1d685bd0ff22f2c27487f5112a176a087c0c50086025421c8435028a395406880cd049e18cc11785370a7e0b741708f55164604843df84e90f76176c2a78bcd035e06743c240c58086025421c8435021e031472a80d1019a1ed412786330a7e3d54090cb6303762f3a062c867087210d40a282310fda13ac08988611eaa00a429a86791ea61354062411394d6088c5b141118982134c26b80a710c61f343908237051a081c77a410f88ae010e02180950655010e06a80950086043c08990c704c210e41c28517046204443fc87e90fda359435885c702423bdc10083ab06f61fc47aa8173171908060b98ba28243145c11887f91aca1aac66787ed0fd210e41c2812120ce2e8a090c04d04c20dec0fd87f10bf214bc2da87f701ee100430941138872010c1c280d5012a10bc10b80d10242412c05f821d022602f45bf8309067e367c5cc4113812a085c068902107e62a22087c0d5012a043c10b80d1022640840a681ff94ca06365768a94829b02fc13488048227025406a810f042e034400381030226201405f904a822707d482580b7017e1be405287cc821f02540878b99086a10e429f8f5508b630aa087c09515da145c04a80d5087210d429f8113021e001c22f8aca822705141f98aed163a2b2c006826912b21f6c49f8230821f09a402687db102207ec11882bd1aca17e405a8e550d62160c3d285c700f2049a021c0d5012a10e421a8517021e044c29b80430ff21fb46b286ad0d621acc34786470b8e1f6c13285bd01521f0414082bd0ada04f41348ef700e2053411a82591a3e362c0da81dc829b02a43e08007028a19e405387f502060f3c1218ab70406142a021c4350872044c29f83df0a6e043c1c580d5012a145c11880b51caa0334127822f0cf20aa416e82e1029a063413488110f4a06ec0dc8042831b15040a28b1d04d2443c5da854f175606bc0ce878a829b04f40a283d30246219c3df881110f2170c2df8571079e191c32683b106fe19142fd81f70502090c6c6850b0366080c58e4113812a431c130810f01aa04f404a851704621fe43f6856d057a359435886b30b8e04442de80a90f82044c77b814d02e701241c6414d80e2051458e8acb03fe080413a8d8b039a06d40e187a08227043c04a823101aa1fb42de80a90f8205140898b1d04062ed41cf83a1174602f45bf411381aa047c04a82310fda16f43fc82bd027a145c026845519ca06c40d98112829707fc1008426822708c4003814503f640242fa8c8502261d9412c80e3032200cc0a68087139d044e0038145047e052c21389cf05160a2485a8086822308c43fc8d650d62171c15e8a6507a6049c07280710372044c3d0410f81aa04f404a8145042e0ad4068811110ce02fc53288d314a208640b9818d01ca0a143ce81970476066c87a8d8d05b61f642df85ad021e06e4093423b828a29440ce819711a6145c260823b10f60a447268546850b2994003833905be0b8416087bf02c206e43c189b30d52344211dc14514a20a6c2a7827715420b840ce8dd0831b0984433838b1486048c6fc85c10b862a6c34d86470476130414284d3031a21e2142c439086a145c29a887b01fe3bd4397423b828a294421c8435155243d465b8dad07be39020b9c007102207d413482b10fb104461c58439086a051428b8d650d561ab466786470222299452883d302e608641328537100a15048878aa909a620340c6c3cf0a1504461c58145016e02fc10e86f9163a02a43e6820304022ed41cf83a1014e418c5bf8721017a39bc203811082e709846b286b10b8e1ab42d486b30ada0ad409e814514ca29441e981270432039402680710372007408781130f3e43d41008d8b0742065c5408e7b0319044e1608f1d04ed043e14a80a904ee0b043da86570dc5035604a85170e9e1d7c08782310e720adc2ec86ad0b52035436d83d10475035604a875f01aa1d2c087830b065a1d3c28b82310e720adc2ec86b309ea15b421c8435028a02a439b823702e608741428b1d11da2e3410182011eaa044c6c5853504ce07340cb829b1bd505ce1188739046e05144688a6514a208046c581b3032e05cc39a87330e6209646b742858e9e08c439c84f5028a08741d58b1d050a080c1cf8112865b1d3c118873909ea0cae5b78aed17b90c2e3a785170ebe025408782310e720adc2ec86b309ea03543a5856d0872001c21a81450a6e1cf418586f70db602a439b8281046e07d44778b6f164e362c0e6819702e61ccc39884890c6e00cc3ab81df0d750c2e003873d04621ce453b81f504d21cdc158cea31485043e06a874b0ebe15b43a780950872001c21a8517016a395406880cd0e6a) (ReplayFast.packedGroup 6 0xece20e80fc876310e421a8411083a14fa1d7c439083a0eb6095838d89fe08c21baccf900520b9c2598eae86e7010c078436185c60b7c21c84350a6e14d408082768673051422e432d81fa02b2195c2e503890c2e0a282dd1fe10b56809846c857310bc21a90ae8403135405640fd887210d407e80fb0a7d0486100812110c10806100886709d61fb20a1c77f0d7a1b743b6877907b6050a158c00700d1050e0a18424831305140f7803303110abe21c8eda83cf079c0e24271855609c204bc175012d0a4e5e983ab17c90a2e202857308ee39842a541c983922692142c2850e6a01dc35d428580fa01d435f4283828a2984527817512490a06217846884131d9405f8730840f29940dc89b281e3430c0788b8d07562e8a078c3ad075e2e12021c21f04462a9201cc0f101a2010c01c80071c4240a420c85630ace053404782090e721f943d0807d1b22081c11d881f075e280211dcaed1429082610480bf0e8e3b4c10e822120c60eac5c64209a18643f4825420788321f9439c80070ace05343d0808f00fa07260dd89b0829b001c0e281c703ca0222088c5bd0dee1b6a078c03901e2093c0668563046103c68898038808700e402180d1019a0b2c1278f2481d3116c486409581d202544e840e9837233ba062c071037a071c3da40438072158c0214099958e114c55f4095837627b2021c043100a00e4003851704621fb404c8861012a14a406280e904d2117c0da40e98a2e010c04c88610072025429480c514ee116452a40c5900a218c14382310fda1d3c21c842f016e1be42ed84c1018a044442584e3080202942a487210d46039c74e40c58e9e08c43f680b70df22014003821d044207d40a68acb0f9a0294081409584621fb4402874f000e216c085809501e2072204cc2310fda031402188050e9e00e400380e9013214a442d810b012a03c607890648133141c11887ed100a10e42178863040e1f3426e81f5098a0262103c8630e9e08c43f680b70df2141c4028439085e001c05482071096136c08187210986039c8328ad881d3141c0628043100a1d3c01c8007039214a410480e9040e040c874872081d3218c2838439085e03a43e6420984621fb4402874f000e07d43e6820702061c8407381b4840f10e42178145053e354410a41c984621fb4402874f000e216c085809501e206d651a821f148503163a78043100a0abc09e842f05be0b9c11a802910c2031437c81b50f9a092c12986f70eee081c0e48283050e1e4c431848908d5081e0e881c50f6907261ed85711e2106d606286f9005221842b882e705be1d3c0218805055e0a040da8231049a139c3bb81c50f6a074469241b583fa031437c802910c2010c4028039087210bc3f686f70a0607d404a852910c603a626e8ed4818b00a44308043100a00e421c842f049e09543f685030f9a07d404a852910c613742628a7501332db41118bf6812b20143a7800710b6042c0788adb146e088c55d4043807214ac4318043012a03a437b86f9013200a412a80c48133010c01c852b10c6025407486f70df2130407587cd098a21842b185da812b010c3a78039058a14c442d80950a56218c1fe8517036a2184014822d0fda1bdc15a86f903921f341468237013107260038295014a38520dac0430e9e00e4162853110b60254295886307fa145c0e487ed0dee0ad411e86f9040e026414682930f9a029439040998ade04f42a486990d4a16fc6c58125039a01c40da8098840f15bc09e825504b21f343bb828d0a921a6435285bf1b1604940e881d500e21ed47968792839314ac431856f058a04f41188f2f045a09342738c57038a08d412787770f9a1ed437c828d057207446958ee4821f029405384e281d308c479784f918ae031643084c50f99025607280e904ee0a64390404380721d3c04a87ed00862954814845b14d50256298885b0a56218c1fe82c5027a10e4217851704623cbc11684f918ae071411a88610f9a13743da84c5051a0ae40e48a6280870ad410b853110b614ac43183fd058a04f40a285170086025410c80c5021e1f3414681c90406077622a8a4e839315bc2a48aa30d4a06ec6c587b5039a0712087c0eb0052095443086890df1031643183fd04c2130406287cd052a09dc072812303f217042fa869b0ca632142a483ed052203560288190818b1304431856f027a10e421781fd051a13742a480290d321a942df8d8b024e07340d9807101330ba478e87b4812b10e453285030052143c0a28a4714c603ac2d54043843e40a48584039812a010c01c809910ce08c427987ec8133035401c8867057a031404a8439086a145c05a8e5501a203343da824f0c6614dc40282690316048c3c985c709121ac442f849d0abd00e60628043012a00e404c84f1046208040908029087210d40a287f9043e088408787d901d6135426b8535070a3d54861410f828a291c21c843503fa080c5318701218607247aa8ddd016243fc29a40998086025401c8231040204840628439086a051429b84d501321fe440881f50fb1026627880428073031402180d5012a10e421a81450a2e02d472a80d1019a093c319822f0a6e0aa416e82e1040e153c0d7810f0412026426a80390f850266104813d03fa00e43d2878b039e0a2404c8ea1084e1ac411f85c70ece3bac68880330d8902663d2849d0966)) (q (ReplayFast.packedGroup 6 0x3bb462b821509fa0a8429b41618072104c0b0418b83722c620b0c29302c205340c4c2c10449058604b8293031203940b0819b03161e1439a87af0f421afc15a836d03ae049614081248317066c0b0818901ca001c149808f012e0acc152818b04e608dc19c87c70e6e1e1c36081cf06da338c140cf1f0b8908de003808f05660a9406582810fca1f040758253094a00ec09f87648317001c04782b3054a040c0f6818b046e032c140418b8f86062c3c34237853e0ce20cdc19b044908d60dd89f683db1e240c587da8337001c149808f03120584072827303da08d401482d9046e0ce412980cb03360a043b287e5094a058c4ee4281800e023c04a81c90572087425289dc8337001c149808f01960c1404b87850e6a1e8414087bb0dc615c40cd8628860b05144e389c9056642644d142d9800e0a4c0478161028a3d5c0f6802902c206240038293011e025c15287850e6a1e8414087bb21ce0a242b882590c521b8a152c09504060a9211bc0070526023c04b879f0e6e1f043c387d5056604f415a81cf0ae2338c2df819b1b1907b60b0818901ca001c149808f012e03ac6d981ef03e607b411b82a50566080c3e987c70f8212bc3b142b3828a0f4c4e642a587a228aa11bc7850e6a1e843cf87610f7204f415a823705122c2c2df812483db05144e4809521ce1e7a0b0c2930312001c0b0826108bd05860c4816103d90a0604b8785039a07540ec8db30ec21ee40c38d7c83db1e941d782930a5e2a220b0c2930402062404b8039028a145c0de82b3054a0b6439981cf03da1cc40b0823911d22c640cd8427060907b604b82930e660a1401c851703de36cc11a802904b2094c3ac86db03da15c40a082891b1a1a3c1408305882a1d7a16cc1bd052608041428189000e023c04b807d0f1e0b641828db300523abc0c380a2860b06f4142814503de30143b881ed02c2052458c42d9852610bc6be81f31b6600a40c3846f0ee200d40b080cb0de602dc53042a5854a1cea0c4c18904490a9603e87fe844b00e421c8435081626120c4c2a50312001c149808f012e00e42178145082a0ebc1cc81c30536155413b847505be03ac18584610a2a118c18e830509ce0f141db825f0746089416c81ed037a114c8738b10844b08740dd82250e6a1ebc3d987bf0f4e04f41a5430b84ee0b7c1cc80070386023c21c850100da35f418580db019d0c2e003808f1dde097c217830b06c200cc337846e86c30d840de84530e6a1b8c05b8a5886c3001c0478d9105710c2e10f821d03190ae6003808f0f5e1d1c37980b703910a960c48039082a0ebc1cc829b090e15520c4c189067e0a9414983af000e023c18e825f1ed20514181829b0aaa09dc16f80eb03da3ab415c43039632116c59e42b9840630646208c5900223b0a0f6c79f0f8e01f439b4189854a0a4c04b81ed075e14bc217854104ee0b7c07582e1000e0c74182808f04be098403680a303120e8c1aa82b8831310e42178145070e02c40c480db08de141c18583b1194e080c26685f083db025c00381ec854b0a9414d83ae854b00e40038293011e09dc16f82e1058a03ac152836108160c0c1d1835520c20ae21b0c039000e0a4c0478097087210bc21a840b0a6a01b42aa80a3092611841988501057338241ba42a5800e0a4c0478097016602c4152867b00d90a9619180070526023c01c83a50872051403183af081615541a68285070e0d820f3c21d02e5025e14980390872001c21a8145012e07ac032806103ce104c2058415075e14fc0828489054a3f4413b82b905be0b0467d808f014600d405642d5843e088453042018e721f9403e87a083cf025c0f3842f00c205141fc846d08d200cc10083ae84bf3b4c04a87ae83cf097c201901305aa0b7c0f34403885e11b41fcc489075d097e04b825f052600e41f6c0070826023a12fc42f1afa097a16ac42f05aa404a1edc1bb120d0f4e0dd89c687a306ec4ef43b380a21a0a04bc0390826025a1d8cab51662293c05e8b4c86172c0c60c8c69017a2a8a04bc3af054a12241498007028a02240e3828507620e644e689dd13da0ecc18581af1b320b9c0f48f13045e28b410f86c30fe6025c3b243b38526001c04481c7050a0ebc24483b1073227b40a289cd032a153c2468a2b00d617dc08a89c08763105401c42819d42156c3ac84eb0e71097e12f8280875f00e421c8435081643aa142c2850e8e1b2403987ae86c328ac4fb89cd1202286a141c0cb000e021c0a2828306c204fc4e64361850a19943a380b70fc90cb60de87ae827f04fc48a42d5805211a2149c4170071097e01482d482871dc445c814283871f943d084a70ff103f610e8292807303f401c8439086a106c208841d07620c8429a82c3053609dc07d82e9025e04ac11685051c12070c0e3839906e9070e00381f3091201a207ec0390872001c16f82e70052097c1278503065a106c20e812f06c203f409081c306ea0e6424480e11ee10dd65d8909718b505e60bc86bd21e21b7212fc25f065b00e417183d084bf0dd401c825f0a9e0f4a12fc3db1bf20dd401c800704be0cb405583a3025e0c0c7938eaa865b00e41d980ae84bf0cb40148039075e097a1f5c4871d5d0f6e014842f065a11ba1e6c54f09b90cb601c8253079a0cb21e9c41d06c10dd61ba82e300720f3407e83d19c620ec21e6c41d0071) (ReplayFast.packedGroup 6 0x2bb2111c56f007209ec12884e90446169c40383e920c22b422d3c0390b47418429b459f8ade00e413d8fe71575088e01c827b08722d945e4851b1d263c6c536823117ba088c3ed44e984a213a428d85758ade00e413d8fe70ae9146e2b7826f15a513a6128803904f6201c22d856f16ca0fa455d4251881e10442059061128e09445b2845b179109462b7803904f6094443388050a6e146c43184e92082115c2cf425184a24104274803904f615bc2d183131fb1168e3ff88470a36210a274c039000e154416e82e5038a023c12f42518ade00e413d859f0b461ffc423851b09ea13a442187e51082094433c45a3862611645b1459f95da2dba2ccc0f104622bb402187f08b230f8c1f48ad48b1b116c29b457588b62aea2b9c2c7029915be01c8fe48a5712f429544d189a239aa2b1c33f07160cec66b8d2e8a77377429d83a506a23b322adc0510325155613681f88a9b06f40dd89d68a9706ec0ed454791ca286a18dc3b51f0e0c6a1c1c40d07050a8675b8553054236d229bc53704d209bc5ea453795a209ac5774383873a0e0a299ce01016514c601c8d6a8a5f00e476c43ef897e0fbc1dc8388893f18bc24f452b8776185c78d4529883a050a286c4bd1f19091e00682468a1711644fd44fd937e2b546618ac289f7116450f44f980923a5227bc45917c913c6571826f04d62b3a272c26b03cd1346024804d137d13364f281b916c100c6009803082a705d40a944a7853e17342d2431186220c3e2c3830e8383129c0e0428b86e20a2a265c0131e8d13260ad815d032a07f485d44c78c3632cc71b82a2895f087c134817287f33f541a28d8e86d712f41b5838885af080c1fc423d899e0aac113c23d044d0a361c9832505fd090e25783411dd2183c323869b051a143416b82430a961342146c4cf09960a342a544af8ade15c426544ad9a2a0bcc18744ab9cee3fbc255801d1f5912ae7d68c551cee3fbc0258b55182a0044217842d11262bfc0dc82371f51128e2bd85870bc6127e30e8e3e84a70b043ee403384b200cc071408584a6021224ac0330145124e12a8480891b015c047448b80aa117a034c06900d606546f1448980aa393a243c359037a331a23cc8c90b32011c00d8e6888ef26dc02789d6880f101c202c0210809101e20389a5002e240a203c01d0036101a234c021003a26b2213c41708360c82212c42517ce0fa45eb442587ca0f9c5ef4409837a0faa203c013123d101600d8015120d100e153855487f3067485d8f4887d7006c80043e1983a114461043d388aa303a0a5c21d02950f4622a896e87630cfc6fd43af80a23ec211ac3af046a274a1d7c1b9037a2dea1b6c3451c460bf41c583231ab10dae207904086c3143c21f833508dd0aee814850483830aec0e0434b85c24322143c28707c10ce614386a685b301247ee425f86ca097a0dac2d903690c2e00788ac860b013c7db42d9816a41920cdc38b03350ae60279038856f01447ff4205889e081215ac2bd024d0ace0248df2854b0adc2ec42a380220bfa14fc43f20990a4e25e86028503143c25a843f09b60a84826423f8a061054280422580a23322102cead069a06ac7958ef308ca340410241e983d20a8a01bc037214908166a98d5b1e6635ec2328494836f0ba476f817d1aa5062e008819d0ba2179c64d81550322063c11f81d104060814156860083133c5428790591b49052e1108b7e8287105c282413f88a62b1a092d05b08d1025e02682691f86321a01cc13f012e050c6818039031604940388293044a053c7dd8284828700e40c5812500e2062409f8293085e0ebc11290f3028635f40a782848287341419981b68073062c09280710296062404b82930072145c20a81c70ec21cd43d787b907321efc2ee836b1d4e3a82092c0390826052c09f8097052600e400381250816105411282670286023c0b1c2c10299050e0a281c70f0a0e644e6819d144504960a5813f052600e42058415044a050c1338e5709661cd43d787bf05c207340f982bd04ee1afc072836d0249053e1608f3a8297062c0a7803908161054112814304c204fc1338007052606c404780970a2e052c1cc84b305c207cc6de8276829727740b1814a836f134c237418b882600e20a7c1bd00e204fc04b80390372104c205841504ce2e540a78ba7078201ec1ba4189827e025c1498039000e145c0b881890362104c2058415044a023c133826120b20e640a5828503de028c01b831d029f062c0dc8ba7172a2e240ce83570f1d052e04a82b31422288c4ee88cd00a206740db81b303221e742ef814b029d062e0de81450315062614981890e6a025c3c2813f0072145c209840b082a1ebc13387bf057a41643dc839903b20dac256418983c606240e2423784d239aa0cdc19b2056130c3ea41d7805214520cdc4c9205505863c481490f81050e1d7829b044904fe1d781d705be0b8c04b8007027e050c1128e8304ed050e1498039000e018c2058e15044904fe0eb82e30aaa0584126803909f60fac14981d705ce0b7c0e28007010e0584126824f00760b8c01c8415033613ec28b8413050a102c112827701ca050c11b85a705660a9409f84a30fb108de48a8455120d075e01c8161046e0b840eb8f2e846f058411b82e9057e089211bc16100720b7411681d7878a08ba0cdc039087210d40a28c050496))))) (q (q (q (ReplayFast.packedGroup 6 0x53404740bf8056072409a81d6808702ec21c80bf008610642824043807209ec05f87db017202ec4028419102213d420d804309d203440c640bf883602e401c827b017600ac0388439000e1cf405f841910220af415a85c70d62044427385611f0e115427441119b9e08c205fc03904f602ec40280070e7a02e4015807108720aa416e82df05960b1c09388110f4a16fc2e386b1017e10341c48807005600e41b184e915ca04440dd83a90abe2bdc1f48c4e817f20442b6813d007210e40a284e720be158424e880b08c641043b382150aa207443e1902d18c102e601c827b017600ac04a8439000e02d405f821d0fb608c40eb80b90392093c82f822d0ce20b1c35441d7846210e420e82c909fe00a411641c9800e15cc04740bf807209ec05d8805005610e400384e91f0e0e2420882230e7a053405f82c70fb502ee0158095007209ec217800703921e94209840b082e1cf40a6808905be0b1c3ed80bb016a02dc10e86eb09d200cc337835508de35d40eb40bb807209ec2058807017613a41dc8a3514ce0fa452d40bb807209ec20a8811005601c400384170e7a0ad42e386b10b8a18e42e186470b8218c420981c90f4a053417087ff0176126c40584b308ea0b1c3ed856d05ba0af409e840b100e025410f82190aba146440785510d8e13043fe850906ce0cdc1fd880d06be0d242ce8461064a1fea05dc03904f607243d28413082e053416387db05be105440880070e7a0af42058807005601c404a80bb19b21ac410e85c7056907260d8802b082e0fb2088c03901ea06ec63d83e9160903d60dd8c5a819310e41cd40b9800e02e4376403f8dee044437c402b838e00fc01580f509d21f1406440f5808600aa064c02b082600e413d802b007e032407a84391f0e146a07ac0070dda104c20d80b9900a02e439e40c98056103401c827b08521e9440381b9135a26841f489b4818f11542b7403f8056106c01f803904f6071c06387a5019226dc0dd89c08193071c01c827b018e1e9401581b9008613a2063c03f038e00e4015807d012a010c20c851b019202d422c80c6819309ac0dc89c4818f025439a82650f7d01f604a8039206500fe04a8269005600e413d8413081a106c0218805100e00fc38981c70f4a01f41bd80a7100501f62a58546808710e4765402b808600ac01c807d0a6e025413587e080fb418419084170786079a021c02b04d20252015c1c7008600e4207840b1eaa001c13d802b0e7a1ffc3d28ab900fa3da2021c043082a00e413d800700561cf40e3832c817700e413d8807012a10e42af85610a32139c10f84eb101e32d44068679070d010e0e3803904f610e41c484e90f4a06ec05d402b807209ec3ff809508720724274802b084e105c09d880505921f6c294821d00861082015c03904f61044403802b0392107440887ff087203240638321100a14143ed8ae509ea16442ba80f518dd16464e1835715e515d67f383e718a100ae01c827b000e00ac2c8859f038e15d43ff873d0f4a2ae4208880719b202ee01c827b037202ea2cfc41d082a03322c8c02b023a03342058415038e0cb42bac56f012a00e4134826b15ea2b344e281bb06b21eba2b7c095007209a41358b06865b00e413d87ff0f4a2ae403e80bb938228447f38a2e805700e413d80070176072419686ed0ffe1cf42b788070816418440280b9038e1e9403e802a8adf00e413d87ff000e072439e856f0f4a01f41ef85750b3e1f6c05b85911fce26b22cfc03904f61ffc00381c90e7a1e9403e8439071208c420a8f1b1572225c7f38a108aeb1ffc3d2807d0072278c0dd8a2e8adf0f7c003803904f6072439e8095087205140d885750fb602dc2c8804d0ade294c53389b5003a3e3411b80111505164604a8a3d036a26841ab8f1b147515be04a803904f610e40a2804d1fce296c2348a4d046e3e340088a7a865b02ec19684290ade15d404a803904d209ac57a89c5159a08743f283570b4515be21483df0392025401c826904d62bd44e28acd043a06e410087af04623c6c1ab8536885302541348095007209ac522432d8176072421489a7065a102c41c8753038e01f43db432d934e025401c83210a6e071c2b7835b065915be01c826b154d10a605d80390ade418420585370176072404a803904d209ac57a89c5159a06e41ab84290f5e15d67978fcc8adf02ec0e4809510721bf43a980b70fe208c47978f1b1f9a1edc03e8269112d072621c8411082e0e2205dc1e7082e04ec16482cd0a3613a401c827b000e1bb440287db0f4a02ec0dc81c883cf13a401c83f7012a09ec003851b100e1cf40f3856f07d20f9c54784e5141915be2b783e51442047c54e456f942e047c54b41e7807209ec1fb880709d202542b78a4503ce27122b7c56f137e139451f456f87c628f40f389bc8a3713a404a803904d209ac5578a45138a128400689390cba1632274c03907ee025413d8cb5100e09a481944298dee08740888898884b00e45028a2f143626c44ee826b1df5094683f87e48447001c21440958446103421282510ade00e413d843908260e242c888070a6e0d8c04a81c70f6d10961288bc920c21092128c22308723b2c01c83f70aea1092111c03904460fdc212859f08b60942212c03907ee09ec569851b084a201a128c56f007209ec2cf8591100e14dc19083c108b2) (q (ReplayFast.packedGroup 6 0x34412786330915027e2058417027900fe09a802b0072001c01f84170816123485f810a807f00a409a802b000e0c8401f812f055a123401a81e5013e35cc72a82af0d3e0a6c245811501660a5c68b806e813f00ac0718043091500fe0148223005610e42178007021200fc129812f0216103c04f810f0bb5027e09a84390392141201fc109005204d40158439000e00fc28184ff049e0b2c11681290396362408181190d3d00fe09a802b000e027c01f812d011d00fe04f82c7059e00fa04fc109005201dc01f824f16ae044201fc121007d01de0158007083a103c085403f844600ac6b9803f021200a421c842f00ee2014430809f0152136c42584c30299027e4308439085e137415e4077805635cc0848135064200a4003814504a604bc15681ff00c20294085803307e2082407e81610bd500fe09a83211086218c40e87f710ea0c342778362805302fc084802b0052102c20b8a88805300fc09a8321054e00a423180bf057e074a01fc0bf00720742017c03903ad00a604f8041026a02fc1538029085e032431980cf08da00bc0a78d7d02f202ec3f286c30f4201dc1ed8914805f02fc1538029019218cc067809f008204d418e802b007204bc24690bf08160fc401f82b503fe00bc1b980c6819302fc08482a700520d7c04f8041017e0cb409a80c9029e35f40bc82850a1e245a064cfa3013f02fc19682a7005204d401c809f08c20424064850f06be071c075829904f20b8416280a307320a1451540eb854e00a405f80eb0159042609a802b025e058c24640c982120a9c05f80290c66033c04f83350a2a03241e484610072074c0e8c27903a20a6405641d3817e04d416282c305820e640e9841e82130a9c04f8461017e04d40158039000e0c8433083c3082e102c20a8231217e04141cc808f053209e417080a3050a0a0c4d887310eca02dc36e409f807602fc09a802b1dde0ccc084812f091a027c8434109854e118405f8135005600e40848279058a0b0c15f82c107322a240e9c25f019e04d4015843907be102c1f884250a0a00fc10090fb06e90426111842f000e10d414c82970922228205fc2a70052088c09a802b000e0e3408581ed04a204c4097841d082e0d7c1168321017e010423081d2817f0a9c1c681ed005200ac003810b026204240c280be84a300ac003838d0256042a0f6c02b000e0e340858135054e00a4128846708c6344480981e303de022c0958135000e0c7412f802b02163cbc20e839906be0dd416a81ec84a300ac003838d021604d41538029044600e40958131025e107420b835f045a0c840e984611afa05e405d87f90fe21f6c128851d12fd074e09a81c704be0e641ba82d50fca1ba43fb87f90fb61d943f987a1028209140e98286871b10441c641ed83da1e821c6c00708be00aa196c2a7005200ac260832d071a0e9a1afc02b08720d7a1c6c0ab01d6094a1afc12b026208b4294432d89820a9c01481451ae10c962078504857b1f34262814c854f00ac08a82a6847708c401580070216105c090823b03fd0a9e0158039015a094c0e88fc1058a04c4205832484a700ac00388fe8447088c129841d081e0af2111c2a7005604ac1af8223054e105c09084390a02412c1af8223054e105c09084390a02094c196823b805600e421c8411025e0e241c3823b15da2f742728c62870f04d4190803901e22dbc5dc826b10090d8e5468b8d043a2f4a1afc2a7044600ac21c841707590d2680f857e854f00e4003802b04a60cb408182a70aa20af41118439085e102c19280a5014e1382196c03916510af60158039000e041408582a704f1094e1118253057a0ce419643258872033427f823106490ce60158007081e0b14085432d805610e4003832d057e042c20580cd07190cb6015832508162a22192c439047e033c01f812103fd0af6098802a84a700ac098803905ba154411182bd065a00e416e855105c20b7c09a802b0872001c06d80a7073e3fac081810504c2094c15f8324865b00e416e855105c20b7c09a802b087210bc00384e1128e02941a580db1fd6040c082826118ae0c9616283df0816140c090832108460dd40ff825f1dfe03d46428f0f13c10af617082df005610e4217800701c60a6c27080a70206041420582bf01a10a6e0158007014a040c0828c5708160342111c29b09a6051426a8222856b04d418e80bb04a2248a156c1350056001c0978088853700ac01c80070aa20a9c14d88fe844739fc015419b88a62e9a0c6c19b031a1f2a0f3c9830215075e17082e504f1074601c81b5852a09e20c6c19b20561314429414d80722fdc1358c7c82271f343e187cb0f3e044c3ec87d703360ab42008338827b2a2401540fd81fa03c205cc0b9045a0b2424541358056103420d8a8881eb2bb45ee80f52131049e127822c805f1ddc37c802f1031031e87286e88177193c05d8948817f046417440bb8c9e43bc48f40b980860e5a04ac45312a901f6130848a808700e416f82e304f100ae02180c70055010e015809504d201f2015c127008602e401c827b017620140158095087202fc3ed813d102213d40a68411026a0e2440381b515560f9c54d414d807209ec05d8805008602fc3ed802b024e04f440884f5064202e4068906c827b00e4003841d0ad60b3c0474127808602ec0158439000e02fc282841d0ad2) (ReplayFast.packedGroup 6 0x3dfc5ed43999dc20f94023801d0b0e18bc0dc9073046e3b5a1cbc45514210e561978da2871b0e341c1439387160ec21c7cde50d0d0e3625d81108713111c23882eb0a62088c22a8bd918b6392462c4387803a3c321c1c45914290dee176853086eb11c4128437385da03d21b5c45513810da659580bd14950d8e2c185e704d217a21afc35108f10ce61c5837b0a650cb62c185e7065a301c22a89ec865b27c46408a2c8643115422c8c1a863b11544fb431183722322186c017121905567a28154858711545ff42bd979a067415acf9d13cd0ac622c8c02855f405c50142ad979e310c2578a04854f116461a42a5873e00b214dc4bb0411097e009804b1b51058600d84a282033354839403f807200fc080827f02c2097a14cce650cb50586566816101310a1e135901e82c3058429d427f807e2ab455e8039020240c412f8099159a004413f8ac9050b0144853427f80a22b341f18011029a28d46bf83a51cbe19046ce8015066224b212fc03f158640c401f82930131062e1dd8d7e82c3012c11d89b6820340c425d803f155a00e40808abd02222b14563845300a2067455f8e050cba031451a892d1592003400a8c8b04062aea080c03f20622ab40b080110976145c46b88d5007201440c58ac907220404562820905da0c4455f418b897600e40e48ac50a9e062c60885d50aca34620b0c03f155a145c46b88d5206200e4561852f04be2b140b08ac884bf14bc0e48ac481d70d346ad403f81d640c401c825f08aa09fc55a803f029d048668285630cc5031e00b8e1c807f00e4702865d018a031c581853b00962b5c4998203007e0482063cadd148a24e40638b0884ff12ec22a8111029e2ad457e865d00a20674123893283db0bac0f68d4907420a0424285a484bf03ac8188455029e3c5c57b41c386663762062c65d065e03120b1c38b1d71048611d89a081d703ac090414d8a1e12d412f40eb82c605348188fc9007209fc07581c307c6116c568853715d60a0e1018391196d03ae008845501d62c0c5208ad7040601446f440eb878e3d4c581893315ae05d4075427f9f9200e40a784b520ea143c008825f08aa2b5c8468a4084bf3acc1e3905e84a701442c98d2e8387116c5774163a062053c1498162829b04840a681c31f91001e0038cdc84a3001c324423b800e396a111c00719f9087e0038c888413001c67b4207800e12a2100c0071af107fe0038d3083e3001c44441ed800e35b20f4c007112507960038cea83a7001c6bb400b800e002a0e8c0070875070e81881c30072115428b81d103922bf20e8d01107222bf446d88dd02033f5430d8100839306740a241c3800e12ec238843d0c92053a0b3c16702da173a0c6c011191e05946dd418b84ce102c820417f871e37220bcc3c51aa905360a6816388aa2bda0b0c3450202186c64b8fd51d16383c64e8393072a0da4328414d829a053e22d845515d1053681884bb0c0505161a28011094e0e2c1fc8d430a8204f60fe85d4822706740894135877e0daa093c007087e0bbc67e839f1aea14b42d2412188aa2b7a08cc007087e0bbc67e850f0976389c1dd90410a0615942938b490459045e1de83831a65044e02882468223001c66f410f877a010a084c3a51aa90406028818a81ff007484e40fd80a2128a07dc21319960e8432f40f5800e423a075c3910022080c7c08e0c8193084c1d0829e818f080c01f40c5800e0bac25a850f1ada07c46d2824d047d02fe0ce8f9c80bb017445440bb84260a7a05cc2e319d1016600380db0016355401d8eed00b202b204fc411127d01de19382a280873d542e4403f801a05d410e85ce80732bc4560402f841605fa015c3450a5500a60f4806c800f00ac04f8077000e04ac0684007807e071c03b8135013e0c8401f802b0872001c05c8039020a103c1f88505005203c441a87b515621d3a014c0770872027c0148007017200ac01c8105081e141409a83f10176176c2608321007e097c1ef8253005e039406280430cd211d4259839906ea109410f8200808704d43878707043e08742a24039808600a405c825301c201dc09a809f064200fc01580e5007210e4080841d06be0e245a1825f04fe02ec2ed84c1017e03c406380c5019214641fe891d0a921c3c34c868f0549032609a809f064210e41c480f100ee1fc42cc821f043a2a52062c077007e088c3fb80c50f79031e03b803f0ff21efc062c21f043a081a05fc09f044600ac07288630e42219c42d8519123902ee03b8135013e0c8401f812106ea07fc0e180f501fa03144f040b9808600a40708223005610e421780a5022e029c27180b901f610741af84110bb608ea05cc0b9005600e40038339081e34d205cc42f044610e4271809f070a01dc014813500560514282841f0bb603fc0898121070e03d487a4077805200ac12780b90052036c021c09f005210e402180770ce213fc28182cb024d01de021809f00560abc03b835f091501de0178077013e010c157802906be034414d8d23016501de04f8043055e00fc0148039014e0d7c12980d1005e0afc0518279052e0ac2021c09f005200ac03b8043025603441278633014e094a021c0a701c6010c1294077805202ec071842f0872088c01480bb0ce2136c118809f028a010c12a825900ee0634090899b16be05347cd8bb48177027c014802b0256))) (q (q (ReplayFast.packedGroup 6 0x1e42798fa687a3006c4f189e1206a360a1d8c26900a215ec2d883b114ce26941f48e7501f10ec67a383b11ffa0f440c589de87632ecc1d889dc87a30f0c1dc845117710f0e2288a64877309ac0288e671c3e08844f043b387662dac75d84bd21410ed68568b268767081c01f89d114aa2dc41d8c26f1d210eb64e8801b14a90ea61da8ddc872f00341cd438f88b63f6a1c3ce2f092d001e02b800686eb116c85b43018722350a161c057022a3f7a034c0bf00d20a0e08a820980ae0fcc097810482cf0e2c740413d832a36f2034c45b017e08ec05f806902230bbc10f4069a03a02fc0e9845b007e04f41f28111001a0044001838f017e059c1348053013601a408680f7012e16c40b4830082cf08ec4b5413d8222004405f845b070d04461c7803f027a0e5c027811102ce116c1288209002e0e544bd4111807e0e5c027813d071e12dc80b845b04a2082400b8395022225da104c26903eb160c11b85f91fe504f622d8397071e00fc09e80be82cf3d1c1018166827b405c13483e5027a08241618fcf116239b40fa42098506115422c8e77188231c41ba8c76827b405c09e838d05da22c407a85891902304a09ec4b7202e115422c813d05da3f3c45882091322005c783413d875230e462181670a9e04f20fac04f180207d44b843a9809e3e2c2c3838b0c5e00b464a90dc872f116c1cb80be82ab080c0aa439784763b821c7c45b017e08ec7ed43878476074c5fe431d8646199c6ac4189866606220fac0171e1903fe22d8fec817f116c05f803f040203fc00880bf007e11540f88bfe81ff03fc05f818d840200fa07fc45b01fe0c740c680bf007e03fc10381f11401063605f803f070e03fc1cb818d002e00840b381fd03d20e9c176890d01b626aa0c6c051031a161c2c181fd0c8a18742e885f9075103fe22d80bf007e0e1c1d6838f0372012402a801d094203fc7ce8e6b0bae09840fa8dbb042e0ec40f2896b14f23554205888c87630124063437589760dd21d6c45508b607c461343a980aa04541c98e7f04c20e2c0fd8e7302ca0cfc79c8c9a87332234245839307be0b341bf849307163dea1c9ce7f1c7622321c7c3870372012400e80ff1f3a39ac2eb818d03eb05240fa816e871b115422d8bfe871314f46e98d02870f116c05f803f03e23f6a121c34304850d8e22c845517e50ade15b819d19790d7e4758645066e0dfa0a9c01d1f11039622c8918817f116c05f80e506be3d940068017097e0c6c2978ebb06c6013c1c38f5d1bda17442fc845902a627944fd8e99024e27e20a9c00d097e127c0a989eb144e080c0938a24870f013c4d484a3135d0d8e05f80e506be27a402680c708b2080c50a812714250d7e07280bf06be00441b1890d0636242a1b1c0e5017e004425f836306363d4c1dd850a86c73e344f9435f81ca02fc1af890d121e013c48784bf063614bc75d890b1226101c251435f817e03941af83b51ea50d7e25f8f8d13ce27fc4f9804f07de26ac0108583094617e45018e99054a281a072c35f01ca02fc008800d097e3e341e8435f856a02fc22a852f003a011c2bd8c8506222fa218dc4bf065e0c6a072c0bf01ca116c25f8f8d002211641af8f530776115460d435f897e3e3416140e5856a039215ec1b91c590ad6023801d06c5039622d80e5017e0ad471380111c5e14bc77784cd14d20d7c5df42b581ca004405f84bf1f1a2eea074c3bd127d039605f84bf01ca3aec77783510372165c22a8a7281cb14bc15e40bf817e003407280e91222197445e40e981ca02fc00682b5121e03a4008800d072a242a15ac45b017e039400882b504a20cb632e89fe856b27d47e789f2855b19741998f351865039622d80bf01ca003484084550cba30c2072c45b01c90176331833300b9094633183931a09039605f82ad0976003400880e508aa0e1c15a8471087a04441288bfe81cb003400880e506620e24770865d018a24ba156c0bf001a41a41f2838d08aa0ab41968c7f069a0ad21c6c011071a3f3c006801112e612bc7e2438d855a300c6c08bba87130e241a68c7e87133c9c4ba438787ca003400881b9062206742f383b3192e0d442c2833f07063bbc63f896e87072ffc331897886631154604432d837206741d983510bda310c7778998856b264432e8c38817f116c05f42af87ca3c0205fc0bf055e280415a8a19210a0674123865d12210ad61768209097613ea05fc2af056a02fc00e909d0bce0c4463240bf817e313215ac2af08e20074842843d203a0bb411181b9046e13da157c32d070e0e0c1578395063a0ad400b8da308aa0cc448a42b5994611541a28a22855f280c0ce82af05690e0e4ff8a0f009a0674123890f1ea60e0c2c185e71f2a27a21c1c469078e0e0a196c387087a11c41c48f6505da14c41118395065a005c6d183230662242c48489190c32245a196c43d08e2088c028832c871310f423889ff05da14c411189e9071a284c50a89f50722392426385f8870f0e241c78387008e00742c185e70622314a1c7c047003a160c1c7844107320e6e7c5838b06120cfc65143998bce0c44612438f808e00742c3862f1dc2389461c8c9517fd0e26023801d0afe32c42c185f907320e6c1c78388873711c421e82ed044614c41cd8387808e0e1a1cdc047003a15fc65880050c2a160c2fc839b19563d1c62f439b977a) (ReplayFast.packedGroup 6 0x375c08040319c5e06a424c803100560394117427d93ca003c48440e58a16003c072422f920e003c4e941a98cba06a20eec9c70022274a0d4c03100560ea4053c0a7120a004448540a7801a003c4e54031814e1264018802b035238bc22c81bf9502003c49441a9806238bc015810f8342295a018c0a7093238bc08780310056062e22c8bc5001e25a2087c0311c5e00ac021c949001e2d82018c0a7093200c4015810f1c5e062c0078042831711644cf410f89ca00c671780a700621264069c02b1702003c4ad4031814e126401889590056003c103842715c206a413d84f1023e22d2018c02b0006088401880d3040e24b2069c02b001e081c55e40a78056034c0538a49001a197449040a7821e029c00684590315043e523800d021e1974495410f801a043c0c5c65d1251043e008800d14ae1974492810f06b2156401f410f873a39fc13e8f7a820f11545ae40d381a60ed401580d3001a041c32e8968820f00ac069800d0cba4062069c02b0752034c0838b5d06b2081c204803e820f000c103803f023e09b41f480310b0208841ac8b5a820338ac58740d380220f840088003040e00fc08f826d07d200c42c0822106b2306a021c459184100c608f826d07d23e9a015c02b0062034c25e8ebb021e26c2018c0d3020e3d0c021802b0062013c1b54031820e00c406982ed1bfe0402083c02b020e043c4f6410780a2034c0218021070a4022080c4bd005600c471c8f170759034e0218f77005700c40698101020e0bb46ff804b0086389c22a831b0055041e01880d30202010c00e909d0bae0bb46ff84bf00960c6c22180dd07610406069852f05aa0ea406984bf0086012c00e84550201034e14980d30096010c00e85870c5e116422a8d3318f6041c1a88d832061034e1dd804301a6012c00e909d0bce0e1466240dd843a37a40fe80dc81a7034c021845508b2139463d41598416346a06ec01d02b100c6021803100d203747ad410f88aa010a06ec043006201a40878e2703ba3d0c01f804b003a01a408f857b19a6062c06e8f171661062e025801d06b206fa06ec069097e14bc06e410f808600c4034909481bb012c00e84a308aa2d4a06bc45518ed029e22c8a508063029c0c58030814f029c069c3630085029e1dc803100864254087804309420eca018c29305b20ef47a98107007e010c69983bd083632fc776840d0d9a033405380dd045e0afc44f80d306a23df41918f77009e007422a8f0901ae18bc0188d8302ea2d7216cc2d907770ecc02143b99eee010a015ca9f005629f21d9c45920890ec622a8be909462f021d6c04308aa0ecc4fb43858b0e187478b84bd07763c6c1c283df071633241a8911106460bfc1f884f085b3010c1d684591eea008416c43ad843a0d8a16cc04b08aa2fcc63b90d916b50b5622c8042844b278c00d8a668203306c2518c72812307a401f405b80b6056a03cc5f90bce09ac0c881f9032a3cfa021c07900860c6c0488b608087040402183ad00f212644e8894916e229540098d33020e161c1a88abb0c5e360a080c079020227445b58f1b07be222a080d0a300f3010c24c80791c4e0c6c2038091046a2dec11b8abd1e860402048c0430932389c203852f097e01442c3857b094618bc6698a5f13b62e9c1d881bd05b20d648138ac500fe065419f80911a5101e6021822500f212647178ddb13a501e60218079044a0eb42c3862f05aa3df46998107065e0d4455e8d8317010b567178a56844b010c1128499080e34cc1a890ed020e0b544f189b713c215644ee42d580260f42112c079044a43b453389a504d642445304225808601e41d685870c3a0b547be8d3306460d4411283df20061b3216aca67134a29941358e1f21220b521d6c04b19ea11da08ccd3306a2360a03cc0430932101403c82931c5e2e040a58e1e80f3010c24c840500a204647b9807882c3012c23b41198086126414980b5080e058411080b5080e04620b0cbb907722ec208cc051063e36ea03ccbad20fa387c11082931755010e0218e2700f22954021852f063612fc028811900860c6c713852f00f2058413f84bf07620eb44e983db16f50eb602883ad09450ec65d38ffd13b50586306838b075a2d847228b6880f3010c297831b1c4e014403c8a5714be0d1429585ed14c901e602880430a5e0c6c25f807902332c5c5878161138d01e6021852f063612fc200827f07fa046403c83b087fb09a4028852f0636389c25f83fd07620eec7a984070af63d1c6428baf1e1e277a200c0430a5e3d0c03c8bab13c20f6c5d840798bda01e21d8c04f16fe2eac1d889e087fb08841fe8dbb03ee006c83e85fb093e274a1fec45102ed0fb625a83ec87f7015433e434b85be0d2a1fcc1ef09290fbe238858a810b078c0424069828e01a21f6c4431e610f6e0248fe0846f013411b43d192aa11444ac43b3922a288c00a84a287633f1c24f410188a22dfa03cc451174d010e08083b3076200fc1de8f531a66010c1a88079138e2c7c49d83e90026089203cc07913c62edc265895a80f309a402883e91b063304112862b0b66329407c8ca700f2277a1d8c101020f3aec25e83bd1a661034366812b197e033412780a7045e0afc08341018766081c01f82690202271c58f8e91148d040613480510762101c7a98eef07760d441e88a67134a29941f48cc10202)) (q (ReplayFast.packedGroup 6 0xc423a821b1c5e03241c784590101086e1d08f35117e3524109812388ce0a8426f408188b611546188049037209ac0c985e5194a139422781f909f207f410d815f032a310402481b90326179434985df0cce17842ca801d0a860a6428f848308fe0f9c2b083710d5e1ac431c85c706ba048c04040c988b638bc866403188b6032471782a708b60324717831b037201241f1835308b2330c135807911f223dc14c8c97196600c21a9c45b019238bc7f6431b88b2312a064c15308b606e4064831b06a638bc5e58c33075e09ac14c85e507be1b9465281f903fa015444681151b3604121a9d0770637032422d81b900920c6c29d83e306a6330c13580790532325c65988f511e600c21a9cbd105320984200853686370bac7178bd5056607a4577417d82b605f41fd42b3889e36da0e1c183038508be25b83b48353014c7ef41a188e242ba0acc1531b2902460a3809082a706040ac4107881624fa062c38b01dd00ae7ab802b07c24032015c0c505b200ac0838b131622054c587865d020224ec0d080130bce3af43178b1906b2409c1598e0f067e06546818b1682a70cbc79a410780562c4c01582d916222c6c0248107161e0e4432e81011276004c0d088eb1f163af42f3833f155a191471a82bc818b00ac16c8b11018a2c4c58f804911be0f8c0a98b0d0cba09ac080893b002606842bf8e1b1cd6161c70f85f90d2a32c431781f90a4634bc304833a82a70f8c260844b1a920e84586833f04d60cec762862b194a1a4c80f8b4f0a4a13d482740c580560314589410780560b647178b10818b00ac58d8049163e0b6458883e316323b243158cb10a7634bc1c88b0e805700ac19a403187c641e464e8d2f1cbe0d4c1ff83cb05f218d2015c107006219740628455009200745a38b310056250c0dc81a10af6161c7358f9d08b219ac2f1861d04c206545ad838906da2d4a08fcca1204d041e083903c818b031484a410787e2197408381a9063609ac08f4107809600742c3862f020e0f8c7648cc31649047e18d822f005500c616c8f8f207a38bc32e811f006200740a98b591f1504861f1812085330a646624401911a0ff6208848a87e3012c22a853b16b90fae0dc83ae87c3000419a43dd87ca121a1e9c04b07a503be13480f701de07e20c5ccd303150f4e1ab801f0b0e12b4761431380320c9c68a830b062637c2140c50f0972136c140855282cf059c645439d873a03aa1e8cf7b08ba39fa0e0c1cf038103e62d98ca501f107d619f8f4a82ab09840aa4047808e3d4207cccb104da0f9c77881fb03ea03e21e6c33f1be90ef670b8c3a808b011400543bb9fea2802108c2111d69074617784b9087e0742081c12902050ee616c8b36876b08341e643b387ca00b41c58dfb06fe0cfc31f90551a050ec61898f88875b0044006896c8753014c404800a817309e414a80b8870b026c01d415386b2054a1b5c01321210cd616c8f8e86431a5c5a7431b98ba2cd216cc4531f410b56310862f0c3a0c62092c33502490af67428db111190a4e1ef827f877e442a0c5cc850bc6062a117c3e3090d07d610b9048837f012c00981a11b7637bc33f8ff8812338bc048814b08b206fc00881f5002e08bc1f18da9009e07c413f422f88b211540348c7a83eb197417681e9047624dc15a8918837f0c84048c65d020208ec7b781bf02960bb404841bf8cba0f42048c25f07ca02420d0c0132139062e0288ec906b206f41ee8f0e829707c432e8001007e062c4a08b15029600040078e2f165d052e000865d1282005c0a58236831700fc0c5800d04d2013c0d0801703e90686000803f0316068411d89d883430034134800100e20ad400981db09a1062e32e8001210505ee0f8803882db0bb46ff414b83762d3208fc2ed0121042610b8108823336bc0fc411782da05ac67240e980020f4c5bb40e585da07fa069c051009a00e205fc17b02b5000611d800080b300b45c9404384d24242000c001052640ba000c293000100c622a802b9662003c4a1400180620c6c0008499006200ac021805900220ed202ccb21017e2d82021c001006200ac02c804303ba081c034803f139e36044e640438056081c01f8043002202fc11a8a5716f60d641f540438086043c2578a508087010c22a84af16b5010e58c800386b21022000c02b000208bc072802a800300c4713802b008603a41038031005600040878a39095e06fa000c00108b20af457040018296000c0008abd16fe047c13480d281d3081c018802b1c4e03a4021c18b008503a6074800f05aa1154257899881d3003c001800112b224b40d08221023e38a4069cde71f4e17cc1ef85a1201e381a018c29300620ef47a98031022e034c01580310856029c13e8cf501d227f408c89b881d3003c48c8459045d034e01880e9022e1264074802b0062034c67a836b05b22b3c2668bc71b82330216cc2d91ec50dae015803101d2034c67a818b001e0b6416ac459126d034e074802b006210ac02180d319ea0b54007811915790b56215892d023340ec64b811881d303a416a42d98372000c000826919ca085c65f811d1b8239e202cc3bd05da0162074c031077a3d4a02cc0e91aaa1c04683805885ab00c408b802b03e200fc08082d5035306a4008800f12790b5616a84af166600344b942d58022003c257894483532c84006895c8203) (ReplayFast.packedGroup 6 0x49461f8499047626540658a28824b011488683df014a116c5728499047624e406589c4822f011481b40e587be029608a8055167e2232041c20f034e057a032c147000e029422a806501063bcc0fe8bc101ea303a041c06508aa02940038c0f08b601440038045028e0f8c04181fd01ea2efc5e18bbb022e03946d584f10d2a196a08bc00708b62eec176804513ca0a640f484f081071154003815f032a2f041f1845b08b201441358611032205a410e85e520f2020c1a88c1f18023acc53f40f587c6014413581f9046617e42fa8c97190a1a440189073075e148c1b381b3033d03ce1d18e7e810709ac04140dd84de0fa464c40d780a209ac08b826b00a2387c0b48e6a810309ac1f18d2f010619142f285fb01020eba062c01d065a070a032c007008a115460e40458886011425f800105de116422d845504c62f3c1ba8c3900ca087c5024065800e01140008bff068a310c0dc820715d240ec15a8c971c5a32741498a8a808b01940228ff680cb011403280c50476110c22a849912ca035c0b6836281af126422a80d704260dec1b183c10861035e007801701ae065406e817d15ad0376783864517b23eac5f840d797b22fa45f889ed072239c46e540cd8cba2582062c045071d0306096848a80cb01140038fc4808b0194022865d0886001c22a8c0f04763d9c4c681bb003a003c11b8af7011722ac0be407d99ea00e2022c065008a1974045807d019a03041b980c500a2005c22c907b01ad030603e80cd0476197406e80c108b20ab480240dd80fa033400b845908aa401463940cd801e1974062c45901e5030622c899280fb08ec32e816d00fa030422a8991200a007448a40c180a205b42738517002e031480284ab0181031602885830bce161c340861d0c8a0e447448fab1c8a23ac1bf8329067e0f7c12182bd11b101f60b680510cba0bb4007845513220d147018997117e084c1be8181086201f41d281251b3e24ca060c16d03e2160c22a903b15f9022e032823b00ca0114045865d000e01442218153046a115453e821d0182390c56f811502fa055c674408b80ca011467a815300fa110c003805108b22b84458814f07ca16dc2fd80c4808b019404580a504760bb4022844308d21264844800f0b0611542eb8a9101ba2842052c0070661022e032815320d201f622184bb1d663c8c1e38419057613fc11584671dbe056a032c153088601f425b8ccb117e084c06680a508e2153c0d18d5705ee118c07a81a100120194384808a814b01f422d8459000e0294859414fa0463a3a092c18319ce0e9a066c07d042603342a785d50ba50336003807d014a22fc0c18ccb032a116c1588459141225f4065c00f1f39029645f81830886143c092408582a6110c1608159010a181c0ad407d8446116c80e830d08aa31042218c2700a20bd403e8ae9151600840528c3905720c7c6f440a58722054c88681991c8901f6221830d08aa310461382f500a20e440a985d3029e04a405282b901960c1c4bc801700fa39aa065c1ff0ba6001c0b5816911d60a9c19f81a31d0902960ff84330252015c25d8c41187244341ef80a5020a033406584031fd10c36003838c860f110c0c18e4721b50a9e11583a30fd502960948ce1020a09d405281588447071c0038365054e0dd422d85d308e2110c1118f6500a200740dc87b107760d645ff8c4107220ae42c3835e8573003c85c8978854f054c003837508b611541c68a05188230c461c8391003a3e648868e45029e06661ef800f111a25e413a8edf19fd03260a984431dbe05f2003c00721c6001c0cc806901910666153845b08aa0662156c01d002e2462153ce2f06ea116c100901d0566053a0ddc1bb21350a8625b844f07423cd445f82131c79086e15c868d0aa9001e00380010a1a174a0f6cae9179e3cf46224025804a008476e41c3803a005c4874113803a0c32003c113040a001a0c6c45b21bd0486642906a8227116c0898e2f2039044e00380c903a603ac1c58ead065e0d341788201007e11541c18c45140a005c0068046800f044c0a380070435044e71780c90226116c0c68c3f184a0484617418d831a2f2c61b82d7055906361998f35031904860288120822738bc064845908b6044c0e18bcd12ee30fc61281ed04d6005c02883bc822706740898d4903da0cfc6258bd31856414461a41138542044c5e48c2d05ae30a2150c97b12be0b5c4bf405d85d60174005418d8cc60cfc175821f033a06344ff8c2d18520c442a18576831b09440c641078822041a07dcf35117e119c07d421b9c5e116c86e41c388b2116c61e403187c63272003c031019211d410d8006833338bc5e74007838638bc003832108b611546118c3317962a1c028854304d601e410e8c97169e18442f881990cce19647088e5d060e11f2003ce2f03860a9c22d831b000e2b9429b835d179230a41508a8486bb0d741598a3b05422baa1aecbd115a2196c6e3869486a7325c6598c9d1b8634ba18dd1050635070e0e18e2f05d6087c45e432188b630da186c0250619070e71782eb03860a9c22d821f0637113c4ff8a07121a279c1f180510a86005c13582b300f233342c189bb07161324059c11502fa055c05942a79c5e0bac15381ff08b630b457782b317a90a9e22d8a0a85430874190865a819338bc19a408182d22d3a018c0710056)))) (q (q (q (ReplayFast.packedGroup 6 0x3f66eb8127097a025400c845301f9049e6eb809508a62e7c5bd8b9500a20c4a02ec19d1f5e04fa01ac035001601745c38a59129a067400680151f5e080455f405d806a002c2298a6112aa0644011800d1f5e08045634035801601741778035043e3d3201acdd700e23b8c103803480bb002c6eb805d170e2dcc52c8b85129a067405e8015157e2e0c02881671c8901762298b9f14c22dec4aa8ca9017a11ec1c58ac7175e0a7c7bd820d01c5002e005805d0016049c0e98f4c824f002c0938b89170e067433183cd216d049e005850d0092002c2298b9f14c206441d58b9501da0d5c7638ac707be062444681771d7d03f65d38b9501fa2dea01ac1b308a62b1c0c88fae8017051c0b4800b012e036c01a81e9074e3dec0fe838b1e9a0d940938b89170e2dcc5c181bd00220ada093c1c70c7a01441ab87b1046a00440ed801f061d00d60a3803f006a114c5c38b73170a053c5c14043873e10fc09382808017002c0a38169040e00d47b5801b08a6010a01acba7172a2dec0c881450345002e0a38169030206ec02a814702d23d34005842d033e02842598035074e3db41a78e84806b0fe401a846c833f045402a8dbd00d6065419f819f171237d485b419f88a63e4c5ca801107a506060c0878d0036067a0ddcb9f08a62e1200dc01f003629620d9c04313a9068e5d38ac71f662eba0cfc19900872e245b98abf0022010a0ccc4531f26298405e8ac6832306745d34181973e2e1452e8ac31cb227620b5cc910836021a0b4d10302d607840b4416b838a0b740d78169869e361a0adcb6b08a62d8a0a5c00102962e420acc4531705055e1018300829f0d14008804f192a3e641f2901b0c4e2e2c649838b0639047e025801b023d04967c98b72824311445da411d822e2e2422b8bb0822f114c85e4113a0de278a07ac38f08aa0d8c07a8bd900d22fd40008be100a219741f18965002e00340638f3703fa14ec1c58bc1053e429c5f840f58062401a072c0310669037610f802a819b00446e640a987c602a2065c22b0a0903266d9853e818b099c162853c8187159482040bf80a24172045c4590115014e0298f968167116422d8c0281530f9c01c4081858201f61748edf017d01164578d5d1c3500c6221845b08aa00c40008bcf00fa0114018800105de087c05480b303063cac04040b388b611645468a0909ca312a040c473010102a603e803105de016e005818300b5027e24583a7023a030a04bc27f077e027a045c0d7189501f601882ef043e110c0188001000e0e340188001071e01f422d845500620004089808b009a40ec2c1800f12f1022e018800115d1020617784bd1c1501f6103803080cb0d5c1ac8bfe808f15a416940338afe15ec1358d5e806300c41098ccb008a06ac0198459008e0fb45f24047800e011401882130066116422a8c0f199606ac2268083032a0fb46368c5118ce09ac03e834515f6039464c40338062116422a8045199606ac2268083032a084c00383ed008e2fec5f68bc117ba0d1486a80dd04c200cc56d4047808a332c0d5821307da148422d8459032a001c0238065010209ac06b90d5001e264a040c99f1896003c11d8f9d14650196028845b08b2332c0d58195098201140a38007182e308460183e304d603d464c8611068e05a410c85bb012e33d4570404798c6302c61589890476003c6618a1480670ff4052403188860194018803317c6116c619865d0476263c50e800f056a33d457c403380623fdc0328047006202cc0418045000e115404081ab1e563b3c04580a51d0a36f41ef833f03de3274174840b082218bc1d1848b0b123dec15f83eb143635cc019408b80ca02cc018804701023bcc22c8455008a0fdc13d8af703fa09ac1f4821b01ae0d041a182f91186046405486851135020622d826b0106011403e8081014a0f7c04581f1185d022e1a2862c81032b9c32e823b1262003c27e407d88b640ec1f48c9701ae3274839800f068a0d444c58eef185d011e018806517ae116c611865d130208ec00b800f141a06e411b807c806302cc03280470102022c77981fd21560f8c13581f9196e17e464b803105f2035a045c08b17d60d14018845908b6189c3178bf717a2185424c823b12ce27bc0078d471f7a0c8c7918a74811701441f1826b08b6035c007808b018a045477f8c850bc606440fa8030818b24d432e8aea8117053c81d82f9192e00c2040c3e3011606ac22d845501023a1419f8cda81033bcc0fe83910102011400380c50cba08ec56b8391010201447d590a70c7e048413e40c5872207b2045c39101020f8c886845b179a12644b18017001e094a023c0b300ca116c0238bdb1852126411d89871426003c661404788b602cc032839101922f2424c823b019a03144f4800f008e022c01c40c980ca0e440598083008a001c1359043007202941ef8cb703fa03ca059c04520ee01940228117016611545fa8c7903563b3c795808305ea2c1c08a80551d0a36f419f81ef19b60ba41ef8fb48167019408b804508b603245fc8c751892126411d899d1462005c0078e451f3a0ad41c58195161202cc0ad40c988b601140658bef17aa44347cc849904760f7c56e80c9111a045402a8b3a8197116c041804505ea032c0ca8125160230fc24c823b02f9049688683df014a44341c880511fc62b92065c45b008a) (ReplayFast.packedGroup 6 0x33e177842d001200a40d083f7196a20ac434886b0dfe213c367837103be030612483d50d15011e86880cd0182011a066c0091919030617782eb04ae144c7a74047830e0084177802b05ce0bac216803b08d612cc0608047015a02c403080630746340c05bc3f7196a0522023c2df00420bbc21b82ed049608fc635804701e21bec884813b016e1fba060c3a71ef602ce10683a2813f34fc092404b81e22172023c0df019d0086023809b00420024025816b02f2440406d83848097011c025802081170024044841301a1012e04d800901b60e1402584170f8a0222023c04705da03fc02382ed031a00ac04f8011008e0644176845b0115027e02382eb05da02ca025cd551a0e24fa023c021086e011c16e82df0456012c10a90db05a2414a025c021008e08ac0b3802105de0bac06d8f4e808f011c010843700960ba41148511047d012e06d82ef05d60b8c10883a31ae1011e0c280a11b7e008622d8021008e012c0c8804b013e093c126803b049614440158437019a13fc01d82ef05da0e9c056840f01810336176802b05de102c1d380ad01832b940308148813f144421b823e809710dc02581c9047d012e12d825d0709011e22c82ed20e20bbc11882ed07920084175804708b62f4c5a08c03043a02f43f7803f0096061c0708384808f0bbc17690c08043011c0608459019a008417582ed08b62f4c5a08c4b180630ac10e80111c3d012e176802505de033486082eb05da0eac6018a0918560044025909f0af217e42d0809e819b0bb483840c1818200fc03482ef05d60bb407a82d903d903060c880cd04ea0302066c191019a06b4175834f0585033604d8dbc808f10dc00480cd027a011c015809b1922021c096822d0832050a023c13d0012011c116811521a5011e034813d086e0024294804703ce10dc207840b0a09011e21b852900d204f406682dd008e0b14282840b014904f6066910303220bbc1fb827b02d204f4404416985da163209ec2ef05da3ee2066c1c703620bac004809b019a04f40b4818f032604b4044840d1a6d064e04d81ad1b79063e160832b04f104f60d880cd00d20b6404d81b105da2c8c59b8a4b00a2087467282610326179c09e818e83270bb41778b3919660e646de40cd85de0bac176803f01ea034c13481930bce0334034845b03db0da459c40cd807e0bbc17582ed07ee09ec4048b451566033457241498fa21dec0a4879683bb0f940768fd300222dca0e4c24f049a0e120e1c009058e0b2404341bb8c7a2e0a0d9c3591711068e17782ed06ca076c3d84161993e053e5898d4116e902460dd89d303863d3404889e306e6053a048c19b13b227440a784750376274c4eb83e31e9a06cc0b0865d03463fec01581dd012212d4028826b1bfa0e2c1a4814d080d053e4e889db03da066c4ec81ef005606ec4e989d7029e07244f185ed13c107be0dd89d313ae066c4ec81f503de27544ee8fd70716084c14f8f6083eb01444eb41ef8376274c4eb83450616155c48341ed8376274c0e1c9d702c23d32091c8bf04260e8418481231e6906ee7178f4c836713040b08e2f13a505867b78f4102c2278c0cd89d907220bb414d8fd713b5068e0b08f41033627644e8821319963bcc0ca89db04d643520b0c19b13b20f8c1c8910d19b6276c19f816100563bcc0d581fd0336276474289d11e7a26da0b0c2ed002207a40cd89d902c2429a04fc21d03ee07ec0fe809e81af035c07a40bf8a4233fc0fe8195017d067e028830a833b06440cdc0011e99064601880690055037600c80dc831707ac6dc415d84aa09640ae4189849632ba0b3c4b50a1e08fa0abc38712d5055605a823116ce2b0c4ec88b317450516011801b13a902de05b8750824f2dc474d8aba821f36647098db481fb014403c83e306a5037600989d48177004406e407b803e3af201aca591c5e296c07e8a57021e29640008a5d0cba01ec48f80bb14c60e4401a8a6702da3bcc11d8a6503fa06fc4d240bb8892442405d864b14cd02ee028865d0476101c019407b94b2296c07e8a570002297452f834500f6299c1f1803504d63c64531407b817601ec53240bb800229747eb838b072202ec53140fd94ae29640008a5d148e197407e8a67024e297c52d8091068a06740a2815714c503f652c891f01fa29820a7c26b21ad03f6087826b01f9049e530910905360f0a07ec36b0476269202ec001220d00d652c80351c5e296201ac10f050a295a005c00b0cba00d402e8ba712a6003417680fd03d22b1207ec2ed04d20dac10f89da80bb381417681e91bae06741e380fd0476017456389dd00263eba02ec19d00ba004c4e989b71bee275a07ecdd7129624b46fb894e806b002c32e8035174e254c52f80fd1c5e2de207ec001173a02f4562805501fa08ec4ed40fd80022e7405e8ac5002a0034024857b03162e4a01ac00b1c5e00d204fc261013d00d6005865d006a0bb40f48dd7033a051c01f8fb31f5e005452d8a630392295a02ecfaf027e26da01acdd712aa247c1ed823b120d002e01a800b01fa0bac02e8b89170e25340ce800d029e087c4ea405d8336002c01a80fd05d607a4093809500320172093c00d012903f607e8b871bae2e240ce814f13aa2dcc0938abf02522e0c0a2848b02aa2e2a0a7cee3027f01247254127833a375c02682691f6615f45c5817106c1)) (q (ReplayFast.packedGroup 6 0x19e208848b04c2102c1f983df00a60084018811500aa06540d581a704f20b7c8698d73005233a40fe8213004e03542f28ca50d26019a029c055022a014c0358d0f035608041a7405380a608041a78f2b007a4292029c053007a028a033c1f916d2196c5b84057825e122a029c11500aa01ac0f58e84808f080c0fc823d03ed00be10f8090804f2ebc0138b1b008e255c006802f00de02440de8013046e2db2023c02900ce2e842298b8b1f9e00ba020c21f022a1f3a017cac9005e02440e381bd008e07a2017cac900ae01b2013c02900de0104017805300022e840138ba902da0482013c09100e22df40078f031592009c1a28df5032a110c0be407188a638bc5c5405380a60244037c45304762e2a036c1e5005d014e0298ba100cf00040174053837a2edc014835920f22db2020c95708a612645c5403b916200a2017c453171500a601481bb007600bc5cb863d1706014c0bd402f96ca010431e8b83047600ba032cdd5194e0aac2768226806f110c01b4059803e0242029c3910cba253c0078fcb204a00e2025c0130071010632e81ba807b00240f4402980522e4201cc23b012100be4a780910026003c0178b13089a084c6658049032a3af40228faf0c8a09841c98038805f253c04880490376004c007857b190a15fc75e802f14b607c47e58039071603e47df8059173500be17680bd005d00ee7178b74806f0a84091402f83d200e2014cb9500020562010c21f001310b4010802f004200c417782ed005200dc1e480f1001202441b282ed00c620da004c2ed00520bbc0108031006e03c41e48041086e0024219803b059e0b34160804b081a019c42e403b813601040048139010d00de01b9103006e026c02081c3086e0b3c5a5804a806f071c0208569004200c402080470866024402482e100520fd4175843705da0d9403181a3006e00f401d83ab1ebe3b1c2298bb303320f7c064404781220bb41b282ed00c61ec2020c42d008e0082014c42d0042011c09b802900ca0104010803100a6436c04882dd016a0bb434f82bf00c600ec3d887491092200401e845704c90196209893e80830084018805301220bb402080d1058e0d94176806c8083104c010803105de024421b82ed001210cc20a840b00ca019c020806d80c61ec436580730e91019e29f810b1969019641d875500ea1b3a029c09b0266070c045404b813610b40108009192202241668047810601f2020c42d00423c74040403b85da2d945b1835716d606f43d8402985961054068402180420bbc21b82ed001210cc01480db01c200ec04d80cd00820d4404482cd038a08b417281e11b7a107420b8277082214fc2828cb50095010601082ed008e01040dd4047804200a406d803b019a026c03880e10012009c04486cb059a071411681cd03c61f9c04987730472422c2cd4041881a0bb401480db00420bbc884803b019a106c0d880e105d610dc2198047007e013c0208e8d0eaa18ac31785b30b12014c08680f704c2019420c853e80cb09a4093405385d606a40298725069e039c0d682c11011011e0048e7c80830f945bb8b85162a2d9c0088023046d00ee176802b01220d940e3803b0022018c0d187b1006e0f4c01ec1bd171100de2a68b94805300841768027008e00a4050809b012200dc0208171007a018e03181b31705018e1ad8357172900f6015803b0022071c17683650122068c40a86f50f6205041ec803d067e0dbc179883300c60e9c0568eb50f9200fc03082e904821e4415480d90b5e0a240e785ad055e239c16d4063801202ac0378cfb1eda130426c847500cd00f641380631a9a02b201dc1c705da0d9404882eb16ea08d403287b0806f0bb4014809b06ca008417780910056028402382eb004e0c8c01d8037067e018c05680af03fa0e2c1a783a308ea130410884d709b20ba4154803d024a352c0ea80671dae01b438188770e5a05041228571051e182a036c1c705de0a442c7870d0e561b640ed866d0bfa3582033c71d0b1e211201ec2ed06ca024401582eb0f22053c6a080648077065403080ad015e07f41c5809e806f00a4176809b006e0d9401082ef012200ac050804700123a14037803f02360ba401d8d71016200f401683f704f632d4404883b04d23b5a01ec2ef05d60bb40488437086612cc7588f131a9e00f40338ed7030204dc49f90db21d6445c65a82691011019e0e382ed06ca068c41d86f5108a209c4198791107e02a40a083d705220a2a01ec2ef05da0d94175803c80770bbc176836505d610dc21980ab074600ec681856709663ac478986790a6a00f62058107030203c4769883680770bbc05b4029808e00f401d846500ce008417782eb085a0024219802708ce030c035806d005204540d6848f0746153c1fb80c0818700ec01e8467030a011c2328067071605c4191802105de0bac1768009067e0e8c1a7821105d2030c1d381151b7a04c40fe834b21f206540438261029e058401580910ce60192061c2ef05d610dc176842d001210cc013803f01820fdc2058107082217fc2a783ef05ee030c884808704c213740ca80f102aa00ac04881dd03fa053a060c2ef018a32d4434886b0dfe1b3c0ef837704923be2033c03b007a00841778437085a009c7bd80af1ae2119c26d80cf00ce3b9c1fb8cb510d221ac37f884f0f2e1b3c0ec83770181) (ReplayFast.packedGroup 6 0x1040144019801a0c9c00c800f000a006c2c3861d000200f40b182fe802b005400d8019001a004400280010b0e187401e816300ed006e1778049005d0056006801108a60054048801f009201ec30e8681001a00442c185f9000a02d4000803d1d7204d41c5802702ee133c1468064802b008404a400d808e3e4a005c44300fd00160028001001a002c588802900a200d400a801b0b0617e40118b87005a2afc1348de7171a12f42518b73089e40ea011c00100d63bcc0fe8fa480370004177821f003500560028001001a002c58882ef005a00540278ddf171d0056002800d00022afc5c3800b162200a401a8071171e438c5b9800f129a008404880031711002e006800500020bbc0a3800b01762dcc7bc8067005a009c5c38fb3157d002e0068029000a00d4000800b129a00840528091171201442bc8595000601f402a8abe801700340148051000a00d40008ded0bf200541108b8d001600ec1358ca7112a009a005c00d00160bbc14d401580a200542c3861d0c5e37b42fc80011c3e37545c78027097e3de45b98e3f054a2e1a006c005006a00c4011800d013e02aa006c069043a00c400082ef017600340ab8021000e000437380ac80470004072400588b600d444a8005008e009c0118f9305b216e40554053811e0044015400580520014029804188a63e4c4aa8041017e00ea029c45300ae001601a80230102014c2608f790972014422d805d000a15e42bd857f08a6185430f85e316f60c6471f832703a20bf417f84ab174e11c419b838b050e00ea02ecf79001e3e42029c03501020174011805100a6160c002857b0b0e17e430a85b100f2014401880011f260c9c18582d505fe00b419b838b01de026203cc051006201e4871803a80a7020401a805d006202cc22990e3005a00ec66c8e97067e014a059c00f1f25017616c845b004e008c0068f47015500d602e845b006902c601882ef0176035a01ac0011516115401a4025965a01a4606401b8036009404840af80023f62056cb73014227ca055c02d007d02a61aa83b70649023e010810081170f940458da1062a3612045c317076101b603580291f3201bc5c340478002143401e40418082114c0238345033e2552020c02108a601041a290b9174d011e7528ba6808300b422980911a7618bc2c48cff032a2dac7ca8ac68077023c5c0804105e200045d2803b21262ee40a680270cba01b458f8101008d00ee045803a80c7018c6c840a5804a051201bc0fb006d028e15a80f4814305cc07a409fa01603d204eccc301e9026e00b80dc8037007400d4093806200a2023c0b509ce38147918b8116e20c8c1c8820312023e042fc867f008e0f3c267408f9c5e0102036c499007608ec089403b80da00ec5c0406d8cba2dc4220823b005a2b344ad8001174a01b4006802b056600a201dc23b012219744ad800f00022e940168acd1e1200ea045ca67044a0054010895a811302544a64087809a0112040c45b005101fe0c18e5080fb01440de8359027e047c7c1807e80eb197449d865d05da2554668823b125a38a41ee8090809f2afc5c18071170e112402783e904de3bcc0fe8b6302a240ec0fc8c970bea0cf46428691075e14947048063038101c6038826d16c501c60388b8b112a2e1403985e71996065406a4073992e32cc64a8dc516e501c602783e904de196c34a8c9719660cec19f834516e63a5c6e28b8480df01bc014802d157e019c5b980271f5618fc3228c850bf601c458884491ace2d8a038c029005a2afc1f2804f00ce2dcc0138fab0c7e178c19e863b0cb218542e58cdb067e0e4423a88e305462e247048063064601c44ea817f04de2534194824280e3014464285e30ab6129419e406f97062e245b18379005a2afc1f282690766121c13d83f707522752033c39d170a00b455f80eb071600a41f2837f0c7e0bac0338691190a2e3c1378e9b20ae2e22036c39b005101ae0168abe80cf2e2414d811680af44144aa405381a6327464b80788083433c5c7403d8ba60472016c055022a01046de802d00ae014c01e848b020a10340eb80a300ce0b04047406780ae010401e8dbd00aa04540298105005a122c0eb80a3081a02e40e281ca80af00b40208dbd022a015402b840d0822122c0da82e1069600f404780a280af00b44468295014900b61f98055022a041402982010059014e0208dbd074e00f4097812b01460b9c071402d911a09cc02a811500a60a0c02b83d1007a00b44514057911a09d413980411d0a36f4029805705d208540f983ef069d015e10380b28083010416e8057111a09d40524057832a0f7c208848b04c2015c19f806b03e2019a035cc990051019e64c837480af0104208848b0582103402a8115011e015a020c201022a01540208207032a23fc130829704f20644033833f005232641ef8105083a0d3c0d282670746364a033c041022a015402bc03d1d55010602a8041053a015c094818905d212040c54057822a04bc010848b041202e2020c02100a604541d3804100ce33a433882e705c606bc222822f04f2015a033c11500aa040c14b820904f1014e08a805500a6019c082812d00d63b7c10583a71cee0572035c067111a04540298055020a04b40108129017209cc0e98207013a332c174820b01e5019e0298411081a122c0338e8519e6057c76784b1043d))) (q (q (ReplayFast.packedGroup 5 0x6000865d00a22d9c4a8802d001e08ec561809104d2004c221804480170014004c23b0055001e7798ac48007000c0038b61000e0014001802901d22dec0168abd04d20f942438038800f000c0028031000e2cb4012865d075a027411d89f4800f03d400080050cba000c018802d047600fc0c88269156609ec1fb8007014e06e405088bb02ca347445b40078322035c05189fc800b00140188335000a000c1c6800508b611540348c450022035c85b4005800e000c7c8815b000200340038005005a2b0c00a8443009a09a40058e33010d00160038009000a022c0144009801a110c0078007000600b40048019033100260048029125a0c1481d40198886016c044400d82b600040148051000e000c016803f001a0404047805301222ddc1ab80ed07ca3b1c34e810914ad003600084530019005600080151f3d001e0018b731fb200b455f8269000e00645884007800200b455f8b850052001c0378027170e1134039903a803300045c28029005a01bc55f8b8707ca0e02006c08b173d001e0008b7300da2e12001c003005a00fc00380290002000c0e9802b000e02440068b9f08a638bc5c2400d88820e541288ee3072e0222001c205005a001c01b8027021e000c006803a8007000c717803c800744140a9844f010606dc102802d0976159471780031a16006402f8ea88007001c04c8565097600a41c58019003e02440318ed100022d9c52e8003173d007e00084bb0aca006401b810f0716001c882802702a604e40108413081614e41308ced010a08fc0468507003e07f426781190cfe371c5b34021800204e425d85650032001c01b80270a0a343410b8ced058e141c29c840d011a007c0fe84cf0cfe1a0464b8cb30bf637140fb8b66803f36d40308ce880330f14065400d800209ec01483f7196a0034000826b01fa23142a18b9c801b000465a83f704f60034462854316d10036135826f157500060068000800b00b404c4001803200040028c39171200c407a830300d2311416b84591882010c6214005800200f40578005022212f4000802d0a6e007c10b80a8803f07ec2fa8c8508aa3c3c0cd4005815e001413f83df077e00046fc801f022200040ce8191090e09a455f401f8052024c03483b8803703d455d4019800200f40068001003200c45c480af000a09fc1ef852f171e09ac177801b090e00ba00cc019001a0e74000838d16e5006600680af000a14bc00082ef0176006c0288111003e09fc1ef80970032026c664806308aa02c4622401f800200f200dc00d000242da00cc94d01ae25fa006c00d00020e3c865401580420162006c45b0032005416c800d05e2) (ReplayFast.packedGroup 3 0x5ba000c001000a0bb401680070036013411d865d0122252445385e716d611440de8b6f024e232414d8b68800f00b400180010022051c002823b0cba0244014803f02960f94134848704be2552000c029005a0014001800b00020034003865d001e252400d804b1945003e002800300160004006800700a20bb403a8d691b2e0bec00983910912009c6cf88b104d2084c2db8338801b003c03a4007805a001401c8003068a001400580010cba0144176800d157624b40038ac5002607f410984490066009c01d83911bfe06fc565400d868a000432e8cbb004e084c6658195001a42a44a9400d868a004c7d78ef316d1)) (q (ReplayFast.packedGroup 1 0x115403480110476284406b8a2e800f06e407a8011000e08dc0168932800f03d400b81b9046e01240ba88a7018e091c04e8e6b0bae065c47e88fb04e2) (ReplayFast.packedGroup 0 0x280010cba11540188003001201a4005801d000d002e00280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26498 : (runProg 6 (evenMask 217) (s26498,get4 s26498 0) p26498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h70 h73 h74 h83 h85 h89 h101 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s26498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1312,Z7138,Z1312,Z1312⟩,⟨(R u48 Z2360 48),Z7738,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3589⟩,⟨⟨Z326,Z4737,Z326,Z326⟩,⟨(R u32 Z1520 32),Z7360,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2757 u50 50) u53 53),Z3849⟩,⟨⟨Z660,Z6707,Z660,Z660⟩,⟨(R (R Z1737 u33 33) u50 50),Z7482,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z3047 u115 115),Z4106⟩,⟨⟨(R u116 Z1030 116),(R Z6856 u101 101),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7596 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3324,Z4306⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4586,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,Z7157,Z1376,Z1376⟩,⟨(R u48 Z2461 48),Z7768,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3651⟩,⟨⟨(R u70 Z391 70),Z5116,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u96 Z1558 96),Z7390,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u51 Z2804 51),Z3877⟩,⟨⟨(R Z746 u47 47),(R Z6768 u89 89),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7512 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z3128 u57 57),Z4166⟩,⟨⟨(R u70 Z1133 70),Z7053,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u74 Z2182 74),(R Z7615 u83 83),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3424,Z4374⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4638,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R Z7303 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7791 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3703⟩,⟨⟨Z532,Z5658,Z532,Z532⟩,⟨(R u96 Z1600 96),(R (R Z7415 u83 83) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2946,Z3998⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6799,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1925,Z7537,Z1925,Z1925⟩,Z3158,Z4216⟩,⟨⟨Z1173,(R Z7078 u119 119),Z1173,Z1173⟩,⟨(R u111 Z2232 111),(R (R Z7693 u89 89) u119 119),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3462,Z4422⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4682,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1466,(R (R Z7328 u83 83) u119 119),Z1466,Z1466⟩,⟨(R u116 Z2671 116),(R Z7816 u101 101),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3763⟩,⟨⟨(R u74 Z605 74),Z6393,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1645 96),Z7451,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2996,Z4064⟩,⟨⟨Z941,(R (R Z6831 u89 89) u101 101),Z941,Z941⟩,⟨(R Z2002 u47 47),(R (R Z7578 u83 83) u89 89),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z3236 u47 47),Z4258⟩,⟨⟨(R u96 Z1229 96),(R Z7105 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2304,(R (R Z7714 u89 89) u119 119),Z2304,Z2304⟩,Z3519,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1333 u10 10),Z7143,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2364 48),(R (R Z7744 u101 101) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3615⟩,⟨⟨(R Z348 u67 67),Z4923,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1530 32),Z7365,(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2775,Z3863⟩,⟨⟨(R Z669 u73 73),(R Z6737 u89 89),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1763 u66 66),Z7487,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R Z3074 u52 52),Z4124⟩,⟨⟨(R Z1036 u83 83),(R Z6861 u101 101),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z2135 u73 73),(R (R Z7601 u83 83) u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3328,Z4322⟩⟩,⟨⟨⟨Z158,Z4600,Z158,Z158⟩,⟨Z1396,Z7166,Z1396,Z1396⟩,⟨(R u113 Z2507 113),(R Z7773 u101 101),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3665⟩,⟨⟨(R u74 Z501 74),Z5176,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1572,Z7395,Z1572,Z1572⟩,Z2840,Z3881⟩,⟨⟨Z761,Z6777,Z761,Z761⟩,⟨Z1833,(R Z7521 u89 89),Z1833,Z1833⟩,Z3134,Z4176⟩,⟨⟨Z1139,Z7058,Z1139,Z1139⟩,⟨Z2203,(R Z7624 u83 83),Z2203,Z2203⟩,Z3434,Z4384⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4648,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1432 32),(R Z7309 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2555 113),Z7795,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩,⟨⟨Z545,Z5800,Z545,Z545⟩,⟨(R u96 Z1604 96),(R Z7420 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2965,Z4018⟩,⟨⟨Z894,(R (R Z6807 u83 83) u89 89),Z894,Z894⟩,⟨Z1945,(R Z7544 u101 101),Z1945,Z1945⟩,Z3181,Z4224⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z7084 u89 89),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R Z2239 u108 108),(R (R Z7697 u89 89) u101 101),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3467,Z4440⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4696,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u21 Z1483 21),(R Z7343 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7827 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3813⟩,⟨⟨Z622,(R (R Z6433 u83 83) u119 119),Z622,Z622⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7457 u119 119),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3005,Z4074⟩,⟨⟨(R u51 Z954 51),(R Z6837 u89 89),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u48 Z2035 48),(R (R Z7583 u83 83) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u111 Z3256 111),Z4274⟩,⟨⟨(R u96 Z1238 96),(R (R Z7120 u89 89) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2315,(R (R Z7723 u89 89) u119 119),Z2315,Z2315⟩,Z3525,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1352 74),(R (R Z7148 u101 101) u119 119),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7753,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3619⟩,⟨⟨Z353,Z4960,Z353,Z353⟩,⟨(R u32 Z1534 32),(R (R Z7373 u101 101) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2782,Z3869⟩,⟨⟨(R Z694 u10 10),Z6741,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u51 Z1775 51),(R Z7492 u83 83),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u116 Z3087 116),Z4144⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6874 u119 119),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2144,(R (R Z7605 u83 83) u101 101),Z2144,Z2144⟩,Z3339,Z4340⟩⟩,⟨⟨⟨Z165,Z4618,Z165,Z165⟩,⟨(R (R Z1410 u83 83) u89 89),Z7171,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u113 Z2515 113),(R Z7778 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5242,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1576 32),(R Z7403 u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u116 Z2879 116),Z3885⟩,⟨⟨(R u111 Z766 111),Z6786,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u116 Z1854 116),(R Z7527 u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3147,Z4190⟩,⟨⟨Z1148,(R Z7064 u119 119),Z1148,Z1148⟩,⟨(R Z2212 u47 47),(R (R Z7628 u83 83) u119 119),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3445,Z4392⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4658,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1446 96),Z7318,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7801 u101 101),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3733⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6285,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),(R Z7435 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2971 u50 50) u57 57),Z4034⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6811 u83 83),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1977,Z7551,Z1977,Z1977⟩,(R (R Z3207 u110 110) u128 128),Z4232⟩,⟨⟨(R u32 Z1206 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2249 48),(R Z7702 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3495,Z4452⟩⟩,⟨⟨⟨Z300,Z4716,Z300,Z300⟩,⟨Z1489,(R Z7348 u89 89),Z1489,Z1489⟩,⟨(R u113 Z2712 113),(R Z7843 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3828⟩,⟨⟨Z634,Z6561,Z634,Z634⟩,⟨Z1712,(R (R Z7464 u101 101) u119 119),Z1712,Z1712⟩,(R u51 Z3016 51),Z4086⟩,⟨⟨Z989,Z6845,Z989,Z989⟩,⟨(R u48 Z2044 48),(R (R Z7587 u83 83) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4282⟩,⟨⟨(R u96 Z1245 96),(R Z7126 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u111 Z2334 111),(R (R Z7727 u89 89) u119 119),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3553,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1362,Z7153,Z1362,Z1362⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7763 u119 119),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3637⟩,⟨⟨(R Z379 u6 6),Z4996,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1548 96),(R Z7379 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2786,Z3873⟩,⟨⟨(R u70 Z705 70),Z6746,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1787 u33 33),(R (R Z7497 u83 83) u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z3108,Z4156⟩,⟨⟨(R u21 Z1099 21),(R Z6879 u119 119),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2162 u10 10),(R (R Z7610 u83 83) u101 101),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3388,Z4354⟩⟩,⟨⟨⟨Z187,Z4630,Z187,Z187⟩,⟨(R u32 Z1418 32),Z7297,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u113 Z2519 113),(R Z7787 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨Z519,Z5416,Z519,Z519⟩,⟨(R u32 Z1580 32),Z7410,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2927 113),Z3978⟩,⟨⟨(R u111 Z770 111),Z6792,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R (R Z1894 u33 33) u53 53),Z7532,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3154,Z4206⟩,⟨⟨(R u21 Z1160 21),Z7072,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u111 Z2228 111),(R Z7632 u83 83),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3452,Z4406⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4670,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u96 Z1456 96),(R Z7323 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7812 u101 101) u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3758⟩,⟨⟨(R Z591 u10 10),Z6329,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1639 32),(R Z7441 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2991,Z4052⟩,⟨⟨Z931,(R Z6816 u83 83),Z931,Z931⟩,⟨Z1993,(R Z7561 u119 119),Z1993,Z1993⟩,Z3222,Z4242⟩,⟨⟨(R u32 Z1216 32),(R Z7100 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z7708 u89 89) u101 101) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3510,Z4466⟩⟩,⟨⟨⟨Z317,Z4726,Z317,Z317⟩,⟨(R (R Z1514 u85 85) u89 89),Z7353,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2749,(R Z7850 u119 119),Z2749,Z2749⟩,Z3832⟩,⟨⟨(R Z644 u9 9),Z6595,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1730,Z7471,Z1730,Z1730⟩,Z3032,Z4098⟩,⟨⟨(R Z1015 u52 52),(R Z6852 u119 119),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2083,(R Z7592 u83 83),Z2083,Z2083⟩,Z3319,Z4294⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7134,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2349 48),(R Z7731 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3560,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4526,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1316,Z7140,Z1316,Z1316⟩,⟨(R u48 Z2361 48),Z7739,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3591⟩,⟨⟨Z334,Z4743,Z334,Z334⟩,⟨(R u32 Z1521 32),Z7361,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2759 u50 50) u53 53),Z3854⟩,⟨⟨(R Z665 u73 73),Z6732,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1749,(R Z7483 u119 119),Z1749,Z1749⟩,(R Z3049 u115 115),Z4116⟩,⟨⟨(R u116 Z1031 116),(R Z6858 u101 101),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2131 u73 73),(R (R Z7597 u83 83) u101 101),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3325,Z4310⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4588,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,(R Z7163 u119 119),Z1380,Z1380⟩,⟨(R u48 Z2465 48),(R Z7769 u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3654⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5122,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1559 96),(R Z7392 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u51 Z2805 51),Z3878⟩,⟨⟨(R Z747 u47 47),Z6770,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1818,(R Z7513 u89 89),Z1818,Z1818⟩,(R (R Z3130 u53 53) u57 57),Z4168⟩,⟨⟨Z1134,Z7054,Z1134,Z1134⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7616 u83 83),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3427,Z4376⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4642,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1426 32),Z7305,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7792 u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3704⟩,⟨⟨(R Z533 u9 9),Z5733,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1601 96),(R Z7416 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2958,Z4002⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6802 u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1929,Z7538,Z1929,Z1929⟩,Z3163,Z4218⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z7080,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u111 Z2233 111),(R Z7694 u89 89),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3463,Z4426⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4686,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1472,(R Z7329 u83 83),Z1472,Z1472⟩,⟨(R u116 Z2672 116),(R Z7817 u101 101),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3764⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6413 u83 83),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1648 96),Z7452,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2997,Z4066⟩,⟨⟨(R u51 Z943 51),(R Z6834 u89 89),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u111 Z2021 111),(R (R Z7579 u83 83) u89 89),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u111 Z3249 111),Z4262⟩,⟨⟨(R u96 Z1232 96),(R Z7106 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2312,(R Z7715 u89 89),Z2312,Z2312⟩,Z3521,Z4480⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4538,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u74 Z1347 74),Z7144,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7746 u101 101),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3616⟩,⟨⟨(R Z349 u67 67),Z4924,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1531 32),(R Z7366 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2776,Z3864⟩,⟨⟨(R Z670 u73 73),Z6738,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1765,Z7488,Z1765,Z1765⟩,Z3075,Z4134⟩,⟨⟨(R u21 Z1044 21),Z6864,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2136,(R Z7602 u83 83),Z2136,Z2136⟩,Z3333,Z4326⟩⟩,⟨⟨⟨Z159,Z4604,Z159,Z159⟩,⟨Z1405,(R Z7167 u119 119),Z1405,Z1405⟩,⟨(R u113 Z2508 113),(R Z7774 u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3666⟩,⟨⟨(R u74 Z504 74),Z5235,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1573 32),Z7397,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2862 u52 52),Z3882⟩,⟨⟨(R u111 Z763 111),Z6778,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1840,Z7522,Z1840,Z1840⟩,Z3135,Z4180⟩,⟨⟨(R u70 Z1140 70),Z7059,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2204,(R Z7625 u83 83),Z2204,Z2204⟩,Z3436,Z4386⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4650,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),Z7311,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2556 113),Z7796,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6119 u83 83),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),(R Z7421 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2967 u50 50) u57 57),Z4020⟩,⟨⟨Z897,(R Z6808 u83 83),Z897,Z897⟩,⟨(R Z1950 u6 6),(R Z7545 u101 101),(R Z1950 u6 6),(R Z1950 u6 6)⟩,Z3182,Z4226⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z7085,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2243 48),(R Z7698 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3488,Z4442⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4700,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u21 Z1484 21),(R Z7344 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7828 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3816⟩,⟨⟨Z628,(R (R Z6435 u83 83) u119 119),Z628,Z628⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3006,Z4078⟩,⟨⟨(R u51 Z955 51),Z6839,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u48 Z2038 48),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3259 u119 119) u128 128),Z4276⟩,⟨⟨(R u96 Z1241 96),(R Z7123 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2318 u47 47),(R Z7724 u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3533,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4558,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u74 Z1353 74),(R Z7149 u101 101),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7759 u119 119),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3620⟩,⟨⟨(R Z374 u6 6),Z4971,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1535 32),(R Z7374 u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2783,Z3870⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z6743,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u51 Z1782 51),(R (R Z7493 u83 83) u101 101),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u116 Z3093 116),Z4146⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6876,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2150,(R (R Z7607 u83 83) u101 101),Z2150,Z2150⟩,Z3351,Z4346⟩⟩,⟨⟨⟨Z184,Z4624,Z184,Z184⟩,⟨(R (R Z1412 u83 83) u89 89),Z7172,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u113 Z2516 113),Z7779,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5252,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1577 32),Z7404,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z3886⟩,⟨⟨Z767,(R Z6789 u119 119),Z767,Z767⟩,⟨(R u116 Z1860 116),Z7529,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3151,Z4194⟩,⟨⟨(R u21 Z1149 21),Z7066,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2214 u47 47),(R (R Z7629 u83 83) u119 119),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3446,Z4394⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4662,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1450 96),Z7319,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z7808 u101 101) u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3735⟩,⟨⟨Z565,Z6287,Z565,Z565⟩,⟨Z1624,(R (R Z7436 u89 89) u101 101),Z1624,Z1624⟩,Z2984,Z4042⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6813 u83 83),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1981,(R Z7557 u119 119),Z1981,Z1981⟩,(R (R Z3208 u110 110) u128 128),Z4234⟩,⟨⟨(R u32 Z1210 32),(R Z7097 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2253 48),(R Z7703 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3496,Z4454⟩⟩,⟨⟨⟨Z308,Z4718,Z308,Z308⟩,⟨Z1502,(R (R Z7349 u89 89) u119 119),Z1502,Z1502⟩,⟨(R (R (R Z2731 u85 85) u101 101) u119 119),(R Z7844 u119 119),(R (R (R Z2731 u85 85) u101 101) u119 119),(R (R (R Z2731 u85 85) u101 101) u119 119)⟩,Z3829⟩,⟨⟨Z638,Z6589,Z638,Z638⟩,⟨Z1723,(R Z7466 u101 101),Z1723,Z1723⟩,(R u51 Z3017 51),Z4090⟩,⟨⟨Z990,Z6846,Z990,Z990⟩,⟨(R u48 Z2047 48),(R Z7588 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4284⟩,⟨⟨(R u96 Z1247 96),Z7128,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u111 Z2337 111),(R (R Z7728 u89 89) u119 119),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3555,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4568,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1371,(R Z7154 u119 119),Z1371,Z1371⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7764 u119 119),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3639⟩,⟨⟨(R u70 Z380 70),Z5007,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u96 Z1549 96),Z7381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2795,Z3874⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z6764,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R Z1812 u115 115),(R Z7498 u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3109,Z4158⟩,⟨⟨(R u21 Z1100 21),Z6881,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2170,(R (R Z7611 u83 83) u101 101),Z2170,Z2170⟩,Z3394,Z4358⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4632,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z7298,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u113 Z2521 113) u115 115),Z7788,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3697⟩,⟨⟨Z522,Z5537,Z522,Z522⟩,⟨(R u32 Z1581 32),(R (R Z7412 u83 83) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2930 113),Z3982⟩,⟨⟨(R Z771 u80 80),(R Z6793 u83 83),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1896 u33 33) u53 53),Z7534,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3155,Z4210⟩,⟨⟨(R u21 Z1161 21),Z7073,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2229,(R Z7688 u89 89),Z2229,Z2229⟩,Z3454,Z4410⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4674,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u96 Z1457 96),(R (R Z7324 u83 83) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7813 u101 101) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3759⟩,⟨⟨(R u74 Z593 74),(R Z6333 u119 119),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1642 32),(R Z7442 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2993,Z4054⟩,⟨⟨(R Z932 u66 66),(R Z6817 u83 83),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1996,(R Z7562 u119 119),Z1996,Z1996⟩,Z3233,Z4246⟩,⟨⟨(R u32 Z1218 32),(R Z7102 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2261 48),(R (R Z7709 u89 89) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3512,Z4470⟩⟩,⟨⟨⟨Z319,Z4730,Z319,Z319⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7354 u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2754,(R Z7851 u119 119),Z2754,Z2754⟩,Z3842⟩,⟨⟨Z647,(R Z6697 u119 119),Z647,Z647⟩,⟨(R (R Z1733 u33 33) u50 50),Z7472,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3035,Z4100⟩,⟨⟨Z1027,Z6853,Z1027,Z1027⟩,⟨Z2084,(R (R Z7593 u83 83) u119 119),Z2084,Z2084⟩,Z3321,Z4296⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7135,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2350 48),(R Z7732 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3561,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4530,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1325,(R Z7141 u119 119),Z1325,Z1325⟩,⟨(R u48 Z2362 48),Z7740,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3613⟩,⟨⟨Z336,Z4745,Z336,Z336⟩,⟨(R u32 Z1522 32),(R Z7362 u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2768,Z3860⟩,⟨⟨(R Z666 u73 73),Z6734,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1761 u66 66),(R Z7484 u119 119),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R Z3051 u115 115),Z4118⟩,⟨⟨(R u116 Z1034 116),(R (R Z6859 u101 101) u119 119),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z2133 u73 73),(R Z7598 u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3326,Z4314⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4590,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,Z7164,Z1382,Z1382⟩,⟨(R u48 Z2469 48),(R Z7771 u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3660⟩,⟨⟨(R u74 Z497 74),Z5158,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1560 96),(R Z7393 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u51 Z2806 51),Z3879⟩,⟨⟨(R Z748 u47 47),(R Z6775 u119 119),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1820,(R (R Z7518 u89 89) u119 119),Z1820,Z1820⟩,(R (R Z3131 u53 53) u57 57),Z4172⟩,⟨⟨(R u70 Z1137 70),(R Z7055 u83 83),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2189,(R Z7617 u83 83),Z2189,Z2189⟩,Z3428,Z4378⟩⟩,⟨⟨⟨Z194,Z4644,Z194,Z194⟩,⟨(R u32 Z1430 32),Z7306,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2553 113),(R Z7793 u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3706⟩,⟨⟨(R Z538 u9 9),Z5745,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1602 96),(R Z7418 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2959,Z4006⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6804,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1930,(R Z7539 u101 101),Z1930,Z1930⟩,Z3179,Z4220⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z7081,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u111 Z2234 111),(R Z7695 u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3464,Z4430⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4688,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u21 Z1477 21),(R Z7330 u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u116 Z2673 116),(R Z7823 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3787⟩,⟨⟨Z618,(R Z6415 u83 83),Z618,Z618⟩,⟨(R u96 Z1649 96),(R Z7453 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2998,Z4068⟩,⟨⟨(R u51 Z945 51),(R (R Z6835 u89 89) u119 119),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z2026 u101 101) u104 104) u119 119),(R (R (R Z7580 u83 83) u89 89) u101 101),(R (R (R Z2026 u101 101) u104 104) u119 119),(R (R (R Z2026 u101 101) u104 104) u119 119)⟩,Z3250,Z4266⟩,⟨⟨(R u96 Z1235 96),(R Z7118 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2313,(R Z7716 u89 89),Z2313,Z2313⟩,Z3522,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4542,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u74 Z1349 74),(R Z7145 u101 101),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7747 u101 101),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3617⟩,⟨⟨(R Z351 u67 67),Z4929,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1532 32),Z7368,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2780,Z3866⟩,⟨⟨Z671,Z6739,Z671,Z671⟩,⟨Z1770,(R (R Z7490 u83 83) u89 89),Z1770,Z1770⟩,(R Z3077 u52 52),Z4136⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6865 u119 119),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2138,(R Z7603 u83 83),Z2138,Z2138⟩,Z3335,Z4332⟩⟩,⟨⟨⟨Z160,Z4614,Z160,Z160⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7168 u119 119),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u113 Z2509 113),(R Z7775 u101 101),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3668⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5236,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),(R Z7398 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2865 u52 52),Z3883⟩,⟨⟨Z764,(R Z6780 u83 83),Z764,Z764⟩,⟨(R Z1843 u52 52),(R Z7523 u101 101),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3139,Z4184⟩,⟨⟨(R u70 Z1141 70),(R Z7060 u101 101),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2205,(R Z7626 u83 83),Z2205,Z2205⟩,Z3437,Z4388⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4652,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1444 96),(R Z7312 u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2557 113),(R Z7798 u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6153 u119 119),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),(R Z7422 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2968 u50 50) u57 57),Z4026⟩,⟨⟨Z900,(R Z6809 u83 83),Z900,Z900⟩,⟨(R u70 Z1969 70),(R Z7548 u119 119),(R u70 Z1969 70),(R u70 Z1969 70)⟩,Z3184,Z4228⟩,⟨⟨Z1201,(R Z7091 u119 119),Z1201,Z1201⟩,⟨(R u48 Z2247 48),(R Z7700 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3491,Z4446⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4706,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1485,(R (R Z7345 u89 89) u101 101),Z1485,Z1485⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7829 u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3823⟩,⟨⟨Z632,(R Z6441 u83 83),Z632,Z632⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u51 Z3008 51),Z4080⟩,⟨⟨(R u51 Z956 51),(R Z6840 u101 101),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u48 Z2039 48),(R (R Z7585 u83 83) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4278⟩,⟨⟨(R u96 Z1242 96),(R (R Z7124 u89 89) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2319 u47 47),(R Z7725 u89 89),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3536,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4560,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1355 u89 89),(R Z7150 u101 101),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7760,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3632⟩,⟨⟨(R Z377 u6 6),Z4979,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1546 96),(R Z7375 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2784,Z3871⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z6744 u119 119),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u51 Z1784 51),(R Z7494 u83 83),(R u51 Z1784 51),(R u51 Z1784 51)⟩,(R (R Z3101 u108 108) u128 128),Z4150⟩,⟨⟨Z1095,Z6877,Z1095,Z1095⟩,⟨Z2153,(R (R (R Z7608 u83 83) u101 101) u119 119),Z2153,Z2153⟩,Z3384,Z4348⟩⟩,⟨⟨⟨Z185,Z4626,Z185,Z185⟩,⟨Z1413,(R Z7294 u83 83),Z1413,Z1413⟩,⟨(R u113 Z2517 113),Z7780,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3677⟩,⟨⟨Z512,Z5263,Z512,Z512⟩,⟨(R u32 Z1578 32),(R Z7407 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2921 113),Z3974⟩,⟨⟨(R u111 Z768 111),Z6790,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7530,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3152,Z4198⟩,⟨⟨(R u21 Z1151 21),Z7067,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u111 Z2226 111),(R Z7630 u83 83),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3447,Z4398⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4666,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1451 96),(R (R Z7321 u83 83) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7809 u101 101),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3737⟩,⟨⟨(R Z588 u10 10),(R Z6297 u83 83),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1630 32),(R Z7437 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2985,Z4044⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z6814 u83 83) u119 119),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1989,Z7558,Z1989,Z1989⟩,(R (R Z3210 u110 110) u128 128),Z4236⟩,⟨⟨(R u32 Z1212 32),(R Z7098 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2254 48),(R Z7704 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3500,Z4458⟩⟩,⟨⟨⟨Z309,Z4722,Z309,Z309⟩,⟨Z1508,(R Z7350 u89 89),Z1508,Z1508⟩,⟨Z2734,Z7847,Z2734,Z2734⟩,Z3830⟩,⟨⟨(R Z641 u9 9),Z6591,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1725,(R Z7467 u101 101),Z1725,Z1725⟩,Z3018,Z4092⟩,⟨⟨Z992,(R Z6848 u101 101),Z992,Z992⟩,⟨(R u48 Z2048 48),(R (R Z7589 u83 83) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3317,Z4286⟩,⟨⟨Z1255,(R Z7129 u101 101),Z1255,Z1255⟩,⟨Z2340,(R (R Z7729 u89 89) u119 119),Z2340,Z2340⟩,Z3557,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4582,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1374,Z7155,Z1374,Z1374⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7765 u119 119),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3641⟩,⟨⟨(R u70 Z382 70),Z5030,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1556 96),Z7382,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2796,Z3875⟩,⟨⟨Z724,Z6765,Z724,Z724⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7499 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3121,Z4160⟩,⟨⟨(R u21 Z1102 21),Z6882,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u74 Z2171 74),(R Z7613 u83 83),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3395,Z4366⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4634,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),(R Z7299 u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7789,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3699⟩,⟨⟨Z529,Z5592,Z529,Z529⟩,⟨(R u32 Z1582 32),(R Z7413 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2933 113),Z3986⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6795 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7535 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3156,Z4212⟩,⟨⟨(R u21 Z1164 21),(R Z7074 u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2230,(R (R Z7689 u89 89) u101 101),Z2230,Z2230⟩,Z3456,Z4414⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4676,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z1458 96),(R Z7325 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R u51 Z2600 51) u52 52),(R (R Z7814 u101 101) u119 119),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩,Z3760⟩,⟨⟨(R u74 Z594 74),(R Z6335 u119 119),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1643 96),(R Z7443 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2994,Z4058⟩,⟨⟨(R Z933 u66 66),(R Z6829 u89 89),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1998 u47 47),(R Z7563 u119 119),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z3234 u47 47),Z4248⟩,⟨⟨(R u32 Z1219 32),(R (R Z7103 u83 83) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2266,(R (R Z7710 u89 89) u101 101),Z2266,Z2266⟩,Z3515,Z4474⟩⟩,⟨⟨⟨Z320,Z4732,Z320,Z320⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7358 u119 119),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7852,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3847⟩,⟨⟨Z648,(R Z6699 u119 119),Z648,Z648⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7479 u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3044,Z4102⟩,⟨⟨(R u116 Z1028 116),Z6854,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7594 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3322,Z4298⟩,⟨⟨Z1307,Z7136,Z1307,Z1307⟩,⟨(R u48 Z2351 48),(R Z7733 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3566,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4534,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1330 u10 10),Z7142,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2363 48),(R Z7741 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3614⟩,⟨⟨(R Z347 u67 67),Z4768,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1523 32),Z7363,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2774,Z3861⟩,⟨⟨(R Z667 u73 73),(R Z6735 u83 83),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1762 u66 66),(R Z7485 u119 119),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z3052,Z4122⟩,⟨⟨(R u116 Z1035 116),(R Z6860 u101 101),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z2134 u73 73),(R Z7600 u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3327,Z4318⟩⟩,⟨⟨⟨Z141,Z4592,Z141,Z141⟩,⟨Z1385,Z7165,Z1385,Z1385⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7772 u101 101) u119 119),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3661⟩,⟨⟨(R u74 Z498 74),Z5163,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1561 96),(R Z7394 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2807,Z3880⟩,⟨⟨(R Z749 u47 47),Z6776,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1822,(R Z7520 u89 89),Z1822,Z1822⟩,Z3133,Z4174⟩,⟨⟨(R u70 Z1138 70),(R Z7057 u89 89),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2193,(R (R Z7623 u83 83) u119 119),Z2193,Z2193⟩,Z3432,Z4382⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4646,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1431 32),(R Z7307 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2554 113),Z7794,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩,⟨⟨Z544,Z5777,Z544,Z544⟩,⟨(R u96 Z1603 96),(R (R Z7419 u83 83) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2962,Z4010⟩,⟨⟨Z883,Z6805,Z883,Z883⟩,⟨Z1932,(R (R Z7542 u101 101) u119 119),Z1932,Z1932⟩,Z3180,Z4222⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7082 u83 83),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2235,(R Z7696 u89 89),Z2235,Z2235⟩,Z3465,Z4438⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4690,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1478,(R Z7331 u83 83),Z1478,Z1478⟩,⟨(R u116 Z2674 116),Z7825,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3810⟩,⟨⟨Z621,(R (R Z6419 u83 83) u101 101),Z621,Z621⟩,⟨(R u96 Z1652 96),Z7454,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2999,Z4070⟩,⟨⟨(R u51 Z946 51),(R Z6836 u89 89),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u48 Z2032 48),(R (R Z7581 u83 83) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u111 Z3253 111),Z4270⟩,⟨⟨(R u96 Z1236 96),(R Z7119 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2314,(R Z7717 u89 89),Z2314,Z2314⟩,Z3524,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u74 Z1350 74),(R Z7147 u101 101),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7750 u119 119),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3618⟩,⟨⟨(R Z352 u67 67),Z4931,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1533 32),(R Z7370 u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2781,Z3868⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R Z6740 u101 101),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u51 Z1773 51),(R Z7491 u83 83),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u116 Z3080 116),Z4142⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z6866,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2141,(R Z7604 u83 83),Z2141,Z2141⟩,Z3337,Z4338⟩⟩,⟨⟨⟨Z161,Z4616,Z161,Z161⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7169 u119 119),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u113 Z2510 113),Z7777,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3670⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5241,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1575 32),(R Z7400 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2866 u52 52),Z3884⟩,⟨⟨(R u111 Z765 111),(R Z6785 u101 101),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u116 Z1847 116),Z7524,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3141,Z4186⟩,⟨⟨(R Z1143 u85 85),Z7063,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2209,(R (R Z7627 u83 83) u119 119),Z2209,Z2209⟩,Z3439,Z4390⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4656,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1445 96),(R Z7316 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2558 113),(R (R Z7799 u101 101) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3725⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6155 u119 119),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R Z7434 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2970 u50 50) u57 57),Z4032⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6810 u83 83) u101 101),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1971 u101 101) u104 104) u110 110),Z7550,(R (R (R Z1971 u101 101) u104 104) u110 110),(R (R (R Z1971 u101 101) u104 104) u110 110)⟩,Z3189,Z4230⟩,⟨⟨(R u32 Z1203 32),Z7093,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2248 48),(R (R Z7701 u89 89) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3493,Z4450⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4714,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u21 Z1486 21),(R Z7346 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7832,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3826⟩,⟨⟨Z633,(R Z6525 u89 89),Z633,Z633⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3009,Z4082⟩,⟨⟨(R Z957 u17 17),(R Z6844 u119 119),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u48 Z2041 48),(R (R Z7586 u83 83) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4280⟩,⟨⟨(R u96 Z1244 96),(R Z7125 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u111 Z2333 111),(R Z7726 u89 89),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3543,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4564,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R Z7151 u101 101),Z1360,Z1360⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7761,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3635⟩,⟨⟨Z378,Z4985,Z378,Z378⟩,⟨(R u96 Z1547 96),(R Z7376 u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2785,Z3872⟩,⟨⟨(R u74 Z703 74),Z6745,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u51 Z1785 51),(R Z7496 u83 83),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z3105,Z4154⟩,⟨⟨(R u21 Z1096 21),(R Z6878 u119 119),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2159 u10 10),(R (R Z7609 u83 83) u101 101),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3385,Z4352⟩⟩,⟨⟨⟨Z186,Z4628,Z186,Z186⟩,⟨(R u32 Z1414 32),(R Z7296 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2518 113),Z7781,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩,⟨⟨Z518,Z5368,Z518,Z518⟩,⟨(R u32 Z1579 32),Z7409,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2924 113),Z3976⟩,⟨⟨(R u111 Z769 111),Z6791,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨Z1873,(R Z7531 u101 101),Z1873,Z1873⟩,Z3153,Z4202⟩,⟨⟨(R u21 Z1159 21),(R Z7069 u83 83),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u111 Z2227 111),(R Z7631 u83 83),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3449,Z4402⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4668,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1452 96),(R Z7322 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7811 u101 101),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3756⟩,⟨⟨Z590,(R Z6299 u83 83),Z590,Z590⟩,⟨(R u32 Z1632 32),(R (R Z7440 u89 89) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2988,Z4046⟩,⟨⟨Z920,(R Z6815 u83 83),Z920,Z920⟩,⟨Z1990,Z7560,Z1990,Z1990⟩,Z3211,Z4238⟩,⟨⟨(R u32 Z1215 32),(R (R Z7099 u83 83) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2255 48),(R (R Z7705 u89 89) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3505,Z4462⟩⟩,⟨⟨⟨Z310,Z4724,Z310,Z310⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7351 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2748,(R Z7849 u119 119),Z2748,Z2748⟩,Z3831⟩,⟨⟨(R Z643 u9 9),Z6593,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1727,(R Z7470 u119 119),Z1727,Z1727⟩,Z3031,Z4094⟩,⟨⟨(R Z1014 u52 52),Z6851,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2050 48),(R Z7590 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3318,Z4290⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7133 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z7730 u89 89),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,Z3559,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4584,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1375,Z7156,Z1375,Z1375⟩,⟨(R u111 Z2453 111),Z7766,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3644⟩,⟨⟨Z385,Z5060,Z385,Z385⟩,⟨(R u96 Z1557 96),(R Z7388 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2797,Z3876⟩,⟨⟨Z735,(R Z6766 u83 83),Z735,Z735⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7500 u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z3127 u53 53) u57 57),Z4162⟩,⟨⟨(R Z1121 u6 6),Z6883,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u74 Z2172 74),(R (R Z7614 u83 83) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3397,Z4370⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4636,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z7300,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7790,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3701⟩,⟨⟨Z531,Z5603,Z531,Z531⟩,⟨(R u96 Z1599 96),(R Z7414 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2936 113),Z3994⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6798 u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z7536,Z1924,Z1924⟩,Z3157,Z4214⟩,⟨⟨Z1167,Z7075,Z1167,Z1167⟩,⟨Z2231,(R Z7692 u89 89),Z2231,Z2231⟩,Z3460,Z4418⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4678,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1463,(R Z7327 u83 83),Z1463,Z1463⟩,⟨(R u116 Z2668 116),(R Z7815 u101 101),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3761⟩,⟨⟨Z599,(R Z6349 u83 83),Z599,Z599⟩,⟨(R u96 Z1644 96),(R Z7449 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2995,Z4062⟩,⟨⟨(R Z934 u66 66),(R Z6830 u89 89),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1999 u47 47),Z7564,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R Z3235 u47 47),Z4250⟩,⟨⟨(R u32 Z1221 32),(R Z7104 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2295,(R (R Z7711 u89 89) u101 101),Z2295,Z2295⟩,Z3517,Z4476⟩⟩,⟨⟨⟨Z323,Z4734,Z323,Z323⟩,⟨Z1519,Z7359,Z1519,Z1519⟩,(R (R Z2756 u50 50) u53 53),Z3848⟩,⟨⟨Z654,Z6705,Z654,Z654⟩,⟨(R (R Z1736 u33 33) u50 50),Z7480,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R Z3046 u115 115),Z4104⟩,⟨⟨Z1029,Z6855,Z1029,Z1029⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7595 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3323,Z4302⟩,⟨⟨Z1309,(R Z7137 u101 101),Z1309,Z1309⟩,⟨(R u48 Z2359 48),(R Z7737 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3579,Z4522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26498 ok26498)
