import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s11724 : Store4 := (node (node (node (node (node (lf 2113540) (lf 16174948557) (lf 1044909887320309768) (lf 2113540)) (node (lf 103364831715468) (lf 2040039) (lf 78068681359374) (lf 103364831715468)) (node (lf 130304812884133) (lf 3162439) (lf 4966629402) (lf 130304812884133)) (node (lf 12819325103) (lf 918829992434565166) (lf 129749620408370) (lf 12819325103))) (node (node (lf 40134926082057) (lf 1908967) (lf 8707502790911056789516) (lf 40134926082057)) (node (lf 29140078338053) (lf 2105585) (lf 1044913185855422478) (lf 29140078338053)) (node (lf 96768768655502) (lf 3211625) (lf 882795691616272420) (lf 96768768655502)) (node (lf 46734412161093) (lf 1080977171206242382) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 43432789811215) (lf 1941739) (lf 76970780344332) (lf 43432789811215)) (node (lf 8486322024707295297670) (lf 3326223) (lf 4966465558) (lf 8486322024707295297670)) (node (lf 3959857203) (lf 3219847) (lf 1044926379994791974) (lf 3959857203)) (node (lf 114912455598217) (lf 639585917232857096) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 114908697059465) (lf 201218144714798) (lf 1062927584632946702) (lf 114908697059465)) (node (lf 8560081976655523119240) (lf 3309863) (lf 91262820859930) (lf 8560081976655523119240)) (node (lf 16711622825) (lf 1080953531370700830) (lf 107756837699626) (lf 16711622825)) (node (lf 130305886822541) (lf 738665109035188232) (lf 130305886822541) (lf 130305886822541)))) (node (node (node (lf 10872766598) (lf 16174948497) (lf 74771757154312) (lf 10872766598)) (node (lf 12751995039) (lf 2089213) (lf 1044913185855193102) (lf 12751995039)) (node (lf 1062946280693858444) (lf 3293511) (lf 129749620441114) (lf 1062946280693858444)) (node (lf 12819292319) (lf 927840490224205876) (lf 107757106151492) (lf 12819292319))) (node (node (lf 900803498022609030) (lf 62129453998121) (lf 882782497342177292) (lf 900803498022609030)) (node (lf 99517413531813) (lf 3227907) (lf 8707908115977032499214) (lf 99517413531813)) (node (lf 7583703057) (lf 3309933) (lf 90164920107044) (lf 7583703057)) (node (lf 13691846853) (lf 6198817656675055681552) (lf 13691846853) (lf 13691846853))) (node (node (lf 1216014783430770703) (lf 1639378441399271468) (lf 1044912086343630860) (lf 1216014783430770703)) (node (lf 57727112241189) (lf 3326231) (lf 1044942872669356054) (lf 57727112241189)) (node (lf 12416622757) (lf 756694357259911184) (lf 8560172046994641551398) (lf 12416622757)) (node (lf 127556839309448) (lf 8559928836122088685576) (lf 127556839309448) (lf 127556839309448))) (node (node (lf 12147990681) (lf 111225898279994892218925104) (lf 738668407033200654) (lf 12147990681)) (node (lf 163831125213227) (lf 3244331) (lf 1044926379994693658) (lf 163831125213227)) (node (lf 32439015923739) (lf 918826693899681832) (lf 4966629418) (lf 32439015923739)) (node (lf 5302214671) (lf 8560027915313891016712) (lf 5302214671) (lf 5302214671)))) (node (node (node (lf 2483134469) (lf 8523604047) (lf 8560172030501967134728) (lf 2483134469)) (node (lf 1319069) (lf 2072701) (lf 78070292037646) (lf 1319069)) (node (lf 25841409253391) (lf 3244363) (lf 747687702794911780) (lf 25841409253391)) (node (lf 96718788214909369626001440) (lf 918844286085726280) (lf 129749620441158) (lf 96718788214909369626001440))) (node (node (lf 42334217707533) (lf 132506789404873) (lf 738667309669056524) (lf 42334217707533)) (node (lf 1368103) (lf 3326211) (lf 90164651393046) (lf 1368103)) (node (lf 16174686383) (lf 3309935) (lf 882796790993469478) (lf 16174686383)) (node (lf 21878079559) (lf 6051162634893771505672) (lf 21878079559) (lf 21878079559))) (node (node (lf 7600770206283894702214) (lf 1135039063399416012) (lf 8560172032700990390284) (lf 7600770206283894702214)) (node (lf 101716168335525) (lf 3195173) (lf 127550328750102) (lf 101716168335525)) (node (lf 30239992635415) (lf 918823943845543952) (lf 1062940778772873254) (lf 30239992635415)) (node (lf 22146564171) (lf 882780298318888968) (lf 22146564171) (lf 22146564171))) (node (node (lf 30238650343447) (lf 1153054011328954544) (lf 8560027918612425900046) (lf 30238650343447)) (node (lf 24741897609229) (lf 3457325) (lf 4966400026) (lf 24741897609229)) (node (lf 12685107373) (lf 1144006675268616232) (lf 129749620441130) (lf 12685107373)) (node (lf 5436465225) (lf 747672309632122888) (lf 5436465225) (lf 5436465225)))) (node (node (node (lf 11208302727) (lf 1925351) (lf 1062924286098489352) (lf 11208302727)) (node (lf 1368227) (lf 1056895) (lf 882783597256802318) (lf 1368227)) (node (lf 97318524477583) (lf 3318163) (lf 90164919877668) (lf 97318524477583)) (node (lf 1548465) (lf 1144024267454660680) (lf 1548465) (lf 1548465))) (node (node (lf 774704907479523466) (lf 1117024664621465800) (lf 8707610877302113878028) (lf 774704907479523466)) (node (lf 161631833538599) (lf 3178765) (lf 91264431472662) (lf 161631833538599)) (node (lf 16174686377) (lf 3506545) (lf 1062940778772643878) (lf 16174686377)) (node (lf 40136939708425) (lf 8707493781512778776584) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 7600842271574514024582) (lf 8523751503) (lf 1062926485121744908) (lf 7600842271574514024582)) (node (lf 128104447402121) (lf 3162407) (lf 90164919828506) (lf 128104447402121)) (node (lf 12416639157) (lf 774708756708950046) (lf 4698030122) (lf 12416639157)) (node (lf 59928551710733) (lf 882780298318921736) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 101165808427144) (lf 16913465524) (lf 747675608167006222) (lf 101165808427144)) (node (lf 90673421238059478307651596) (lf 3350935) (lf 107756837699610) (lf 90673421238059478307651596)) (node (lf 12684992669) (lf 927836092177694764) (lf 1044942872669356082) (lf 12684992669)) (node (lf 14027448521) (lf 74770146476040) (lf 14027448521) (lf 14027448521))))) (node (node (node (node (lf 1138823) (lf 14027432081) (lf 1062924286098227208) (lf 1138823)) (node (lf 17044242358287) (lf 139654621610166) (lf 882783596853936142) (lf 17044242358287)) (node (lf 130303739076749) (lf 3211591) (lf 127550328717338) (lf 130303739076749)) (node (lf 12819325087) (lf 927837191689322542) (lf 127550328750130) (lf 12819325087))) (node (node (lf 9740205152083657170948) (lf 15638257831) (lf 747674506507763724) (lf 9740205152083657170948)) (node (lf 1315075283132653572) (lf 3162371) (lf 1062927584633339918) (lf 1315075283132653572)) (node (lf 104465350049934) (lf 3309929) (lf 882795691884707876) (lf 104465350049934)) (node (lf 1459208065542299652) (lf 1144027565989544014) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 43433863553039) (lf 1941613) (lf 882782497342373900) (lf 43433863553039)) (node (lf 1384489) (lf 3490065) (lf 127550328553494) (lf 1384489)) (node (lf 3959873587) (lf 3539327) (lf 1062940778772709414) (lf 3959873587)) (node (lf 128106595131529) (lf 7231763262812585050120) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 114908697043081) (lf 201219084238894) (lf 882783596853805070) (lf 114908697043081)) (node (lf 8560118005452542083208) (lf 3326247) (lf 882796790993436698) (lf 8560118005452542083208)) (node (lf 16711622809) (lf 774711505823563816) (lf 107757106135082) (lf 16711622809)) (node (lf 129756131000460) (lf 7231862342004387381256) (lf 129756131000460) (lf 129756131000460)))) (node (node (node (lf 872488965) (lf 8855378520966094717072) (lf 1044909887320375304) (lf 872488965)) (node (lf 270367) (lf 2072811) (lf 1062927584633110542) (lf 270367)) (node (lf 1062952877965025420) (lf 3342663) (lf 1062977062656868378) (lf 1062952877965025420)) (node (lf 12819226783) (lf 900819991971561526) (lf 1044942872669372484) (lf 12819226783))) (node (node (lf 900812294115631238) (lf 66527500509225) (lf 738667307521572876) (lf 900812294115631238)) (node (lf 94569275629730) (lf 3260675) (lf 4697833494) (lf 94569275629730)) (node (lf 11879702701) (lf 3211631) (lf 1044925280483328036) (lf 11879702701)) (node (lf 1638597) (lf 8855364983772758523934) (lf 1638597) (lf 1638597))) (node (node (lf 96217938927759) (lf 132507057873069) (lf 1062926485121548300) (lf 96217938927759)) (node (lf 57727112241161) (lf 3277083) (lf 4966629398) (lf 57727112241161)) (node (lf 12685058213) (lf 774708755769425936) (lf 8707745999584586399782) (lf 12685058213)) (node (lf 127557309112456) (lf 8707502788712033533960) (lf 127557309112456) (lf 127557309112456))) (node (node (lf 1278104) (lf 1153054011597586640) (lf 7231862345302922264590) (lf 1278104)) (node (lf 163831125229611) (lf 3260715) (lf 1062940778772611098) (lf 163831125229611)) (node (lf 12752224443) (lf 927833893154439208) (lf 127550328717354) (lf 12752224443)) (node (lf 5302181903) (lf 8707601867903835865096) (lf 5302181903) (lf 5302181903)))) (node (node (node (lf 4630618117) (lf 8523603999) (lf 1044909887320539144) (lf 4630618117)) (node (lf 1319065) (lf 2072813) (lf 1044913185855258638) (lf 1319065)) (node (lf 3154468903) (lf 3293515) (lf 747687703063347236) (lf 3154468903)) (node (lf 1564861) (lf 927851485340483656) (lf 1564861) (lf 1564861))) (node (node (lf 9887797121271134789636) (lf 136905372803273) (lf 8707601870102859120652) (lf 9887797121271134789636)) (node (lf 30239724216359) (lf 3350935) (lf 90164919828502) (lf 30239724216359)) (node (lf 11879686313) (lf 3342703) (lf 91264163069990) (lf 11879686313)) (node (lf 21878128711) (lf 7231754255613330292744) (lf 21878128711) (lf 21878128711))) (node (node (lf 7600842263877932630150) (lf 1135039063399415980) (lf 8707745985290935238668) (lf 7600842263877932630150)) (node (lf 92919941079177) (lf 3227941) (lf 747687700647411738) (lf 92919941079177)) (node (lf 12416639143) (lf 927831143100301328) (lf 1044926379994988582) (lf 12416639143)) (node (lf 1679437) (lf 74771488489480) (lf 1679437) (lf 1679437))) (node (node (lf 152835740336151) (lf 3031090) (lf 8707601871202370748430) (lf 152835740336151)) (node (lf 59926403964965) (lf 3506477) (lf 127550328487962) (lf 59926403964965)) (node (lf 12685107357) (lf 783720904101576748) (lf 1062977062656868394) (lf 12685107357)) (node (lf 5436448841) (lf 747672309900558344) (lf 5436448841) (lf 5436448841)))) (node (node (node (lf 11208351879) (lf 1892515) (lf 8707908112678497615880) (lf 11208351879)) (node (lf 1351717) (lf 1056881) (lf 8560172033800502018062) (lf 1351717)) (node (lf 105015105872015) (lf 3473761) (lf 882795691481907236) (lf 105015105872015)) (node (lf 1515697) (lf 927853684363739212) (lf 1515697) (lf 1515697))) (node (node (lf 918820095555379338) (lf 1117024664621465768) (lf 76969169731596) (lf 918820095555379338)) (node (lf 8486322024707362447522) (lf 3211535) (lf 4697964566) (lf 8486322024707362447522)) (node (lf 16174686353) (lf 3473779) (lf 882796790993535014) (lf 16174686353)) (node (lf 57729259986953) (lf 6051171642093026263048) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 82209907429036952849072140) (lf 8523751471) (lf 882783596853772302) (lf 82209907429036952849072140)) (node (lf 97318121808009) (lf 3211559) (lf 1044925280483049498) (lf 97318121808009)) (node (lf 12416622761) (lf 783715955963707422) (lf 4966465578) (lf 12416622761)) (node (lf 59928551661581) (lf 74771756957704) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 155035032076315) (lf 2031796) (lf 747675608435441678) (lf 155035032076315)) (node (lf 90673421238059478307602444) (lf 3473729) (lf 107757106135066) (lf 90673421238059478307602444)) (node (lf 16980091053) (lf 1080958479508570156) (lf 1062957271447273522) (lf 16980091053)) (node (lf 16174948559) (lf 882780298319052808) (lf 16174948559) (lf 16174948559))))) (node (node (node (node (lf 1335431) (lf 16174948553) (lf 882780298319118344) (lf 1335431)) (node (lf 86441664369572614550798358) (lf 2040041) (lf 78070023536654) (lf 86441664369572614550798358)) (node (lf 846773498580074636) (lf 3227975) (lf 129749620408346) (lf 846773498580074636)) (node (lf 17114325179) (lf 1080959579020197934) (lf 129749620441138) (lf 17114325179))) (node (node (lf 92919001325703) (lf 1892519) (lf 882782497342144524) (lf 92919001325703)) (node (lf 1315079681179164676) (lf 3195139) (lf 1044913185855455246) (lf 1315079681179164676)) (node (lf 3288702993) (lf 3178861) (lf 8560172045895129923620) (lf 3288702993)) (node (lf 13691846853) (lf 1117024659922944112) (lf 13691846853) (lf 13691846853))) (node (node (lf 43433863667727) (lf 62129722466349) (lf 76970511974412) (lf 43433863667727)) (node (lf 31338833174565) (lf 3277079) (lf 107756837699606) (lf 31338833174565)) (node (lf 1378133375436881971) (lf 734170311808974864) (lf 882796791127900198) (lf 1378133375436881971)) (node (lf 128107132035209) (lf 639585918575034376) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 6493974569610265067656) (lf 1974385) (lf 78070291841038) (lf 6493974569610265067656)) (node (lf 8560118009301034123400) (lf 3162411) (lf 91264163037210) (lf 8560118009301034123400)) (node (lf 1531963) (lf 783718705078321192) (lf 1044942872669356074) (lf 1531963)) (node (lf 5302214727) (lf 738665110377365512) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 2483101701) (lf 5973385289) (lf 882780298453483528) (lf 2483101701)) (node (lf 270353) (lf 1925307) (lf 882783596854001678) (lf 270353)) (node (lf 1062952877763625100) (lf 3162443) (lf 747687700915863588) (lf 1062952877763625100)) (node (lf 17114325167) (lf 927841589735833654) (lf 1062957271447289924) (lf 17114325167))) (node (node (lf 9597722763) (lf 1621357445551554600) (lf 7231862344203410636812) (lf 9597722763)) (node (lf 98967322140834) (lf 3293443) (lf 4966268950) (lf 98967322140834)) (node (lf 11879702697) (lf 3244399) (lf 1062939679261245476) (lf 11879702697)) (node (lf 1671365) (lf 8855355984270085161004) (lf 1671365) (lf 1671365))) (node (node (lf 113810124972175) (lf 139104396091565) (lf 882782497476739084) (lf 113810124972175)) (node (lf 57727112224777) (lf 3522847) (lf 127550328717334) (lf 57727112224777)) (node (lf 1482917) (lf 783715955024183312) (lf 91264431734822) (lf 1482917)) (node (lf 181424653697099) (lf 738665108095549448) (lf 181424653697099) (lf 181424653697099))) (node (node (lf 1474712) (lf 1153054011597586608) (lf 738668408912248846) (lf 1474712)) (node (lf 1417261) (lf 3309867) (lf 107756703268890) (lf 1417261)) (node (lf 4094124077) (lf 92369916166184) (lf 129749620408362) (lf 4094124077)) (node (lf 13960339598) (lf 747672307753074696) (lf 13960339598) (lf 13960339598)))) (node (node (node (lf 4630814725) (lf 106390194915959185433296928) (lf 1062924286098456584) (lf 4630814725)) (node (lf 1319057) (lf 1720445434923302974) (lf 1062927584633176078) (lf 1319057)) (node (lf 3154468879) (lf 3342667) (lf 882795691481841700) (lf 3154468879)) (node (lf 1564857) (lf 1080973872671359048) (lf 1564857) (lf 1564857))) (node (node (lf 95118293049483) (lf 136905372803241) (lf 747674508655378444) (lf 95118293049483)) (node (lf 161631296618535) (lf 3547567) (lf 882796790993436694) (lf 161631296618535)) (node (lf 11879686289) (lf 3457393) (lf 91264431505446) (lf 11879686289)) (node (lf 1646665) (lf 630578719320277000) (lf 1646665) (lf 1646665))) (node (node (lf 7600842271574581174410) (lf 1080994218401956012) (lf 76970780573708) (lf 7600842271574581174410)) (node (lf 128104447402149) (lf 3309861) (lf 882795691481792538) (lf 128104447402149)) (node (lf 12819292327) (lf 1080953530431176720) (lf 1062940778772906022) (lf 12819292327)) (node (lf 59928551710789) (lf 74771756924936) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 152835740385303) (lf 16980582581) (lf 747675606824828942) (lf 152835740385303)) (node (lf 59926403964941) (lf 3277107) (lf 4966465562) (lf 59926403964941)) (node (lf 12685058221) (lf 900814494413422636) (lf 107756837699634) (lf 12685058221)) (node (lf 7583965201) (lf 8560036922513145774088) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 22541666230281) (lf 1925283) (lf 6124958620587021942796) (lf 22541666230281)) (node (lf 29140078370853) (lf 2105597) (lf 8707745986390446866446) (lf 29140078370853)) (node (lf 855780697969049742) (lf 3514795) (lf 90164651507748) (lf 855780697969049742)) (node (lf 9445588753034933305504) (lf 1080976071694614604) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 918828891648401546) (lf 1080992019110232232) (lf 882782497342308364) (lf 918828891648401546)) (node (lf 8486285992611741450374) (lf 3244303) (lf 4966400022) (lf 8486285992611741450374)) (node (lf 32439284441139) (lf 3252619) (lf 91264163135526) (lf 32439284441139)) (node (lf 57729259970569) (lf 6124958618387998687240) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 82209907429036952849055752) (lf 7583948847) (lf 78070023372814) (lf 82209907429036952849055752)) (node (lf 6789194545579406164104) (lf 3227943) (lf 1062939679260966938) (lf 6789194545579406164104)) (node (lf 16711622837) (lf 900809546275553310) (lf 127550328553514) (lf 16711622837)) (node (lf 100344827939109294114897932) (lf 1044909887320178696) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 1286173) (lf 2064564) (lf 8560036925811680657422) (lf 1286173)) (node (lf 97318390243469) (lf 3178821) (lf 1044942872669356058) (lf 97318390243469)) (node (lf 4228309023) (lf 1144008874291871788) (lf 4966629426) (lf 4228309023)) (node (lf 14027448465) (lf 74771488653320) (lf 14027448465) (lf 14027448465))))) (node (node (node (node (lf 1335435) (lf 14027399313) (lf 74771488718856) (lf 1335435)) (node (lf 10738720910) (lf 2039993) (lf 78070291972110) (lf 10738720910)) (node (lf 1062952877965025444) (lf 3260743) (lf 127550328750106) (lf 1062952877965025444)) (node (lf 12819292335) (lf 1144009973803499566) (lf 1062977062656868402) (lf 12819292335))) (node (node (lf 756688309946753158) (lf 66528037642281) (lf 76970511745036) (lf 756688309946753158)) (node (lf 1315079681447600132) (lf 3219847) (lf 1062927584633372686) (lf 1315079681447600132)) (node (lf 7583703085) (lf 3244397) (lf 8707745998485074772004) (lf 7583703085)) (node (lf 13691846853) (lf 1144046257687216240) (lf 13691846853) (lf 13691846853))) (node (node (lf 1216014783430656015) (lf 1639371844329504812) (lf 76970780409868) (lf 1216014783430656015)) (node (lf 22542605918217) (lf 3293463) (lf 107757106135062) (lf 22542605918217)) (node (lf 1482805) (lf 734173610343907344) (lf 882796791396335654) (lf 1482805)) (node (lf 114362699776136) (lf 639585918843469832) (lf 114362699776136) (lf 114362699776136))) (node (node (lf 7674638256168252850312) (lf 7584194665) (lf 6125057700878335901710) (lf 7674638256168252850312)) (node (lf 163830319906859) (lf 3195179) (lf 91264431472666) (lf 163830319906859)) (node (lf 34638576115755) (lf 900812295390167080) (lf 1062957271447273514) (lf 34638576115755)) (node (lf 43435743043599) (lf 738665110645800968) (lf 43435743043599) (lf 43435743043599)))) (node (node (node (lf 4630585349) (lf 6241820749) (lf 882780298721918984) (lf 4630585349)) (node (lf 1319071) (lf 139654890078394) (lf 78070023602190) (lf 1319071)) (node (lf 1433647) (lf 3195211) (lf 7231871364596804927524) (lf 1433647)) (node (lf 17114325151) (lf 927843788759089210) (lf 1062957271447322692) (lf 17114325151))) (node (node (lf 1155085) (lf 136905372803303) (lf 738667309400621068) (lf 1155085)) (node (lf 98967590576290) (lf 3318163) (lf 747687700647411734) (lf 98967590576290)) (node (lf 11879702673) (lf 3285391) (lf 1062939679261278244) (lf 11879702673)) (node (lf 179225630408775) (lf 91270269976614) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 6420178585566483398790) (lf 132507057627309) (lf 882782497745174540) (lf 6420178585566483398790)) (node (lf 97318121824421) (lf 3178789) (lf 129749620408342) (lf 97318121824421)) (node (lf 1499191) (lf 900809545336029200) (lf 1044926379994955814) (lf 1499191)) (node (lf 22146547787) (lf 747672307484508168) (lf 22146547787) (lf 22146547787))) (node (node (lf 1474716) (lf 1153054011597390000) (lf 738668409180684302) (lf 1474716)) (node (lf 33538124898341) (lf 3326251) (lf 4697964570) (lf 33538124898341)) (node (lf 12685107381) (lf 1080956280485314600) (lf 127550328750122) (lf 12685107381)) (node (lf 1695886) (lf 7231871349203642138632) (lf 1695886) (lf 1695886)))) (node (node (node (lf 9597689991) (lf 17181573280) (lf 1044909887320571912) (lf 9597689991)) (node (lf 1351843) (lf 2089151) (lf 882783596988366862) (lf 1351843)) (node (lf 3154436111) (lf 3457357) (lf 90164651442212) (lf 3154436111)) (node (lf 1564849) (lf 1117002669690388552) (lf 1564849) (lf 1564849))) (node (node (lf 112711552868493) (lf 132506789159081) (lf 747674508923813900) (lf 112711552868493)) (node (lf 161631833489447) (lf 3293449) (lf 91264163037206) (lf 161631833489447)) (node (lf 16174686381) (lf 3482023) (lf 1044926379994726438) (lf 16174686381)) (node (lf 57729259987013) (lf 8559919828922833928200) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 7600842271574581174406) (lf 1135037413930401964) (lf 1062926485121712140) (lf 7600842271574581174406)) (node (lf 97318121824393) (lf 3326245) (lf 90164651393050) (lf 97318121824393)) (node (lf 104465954168998) (lf 900809545872900120) (lf 107756703334442) (lf 104465954168998)) (node (lf 42336231399437) (lf 1044909887320145928) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 1253401) (lf 2064632) (lf 7231871352502177021966) (lf 1253401)) (node (lf 59926403915789) (lf 3309875) (lf 127550328553498) (lf 59926403915789)) (node (lf 16980091061) (lf 918828892922937388) (lf 107757106135090) (lf 16980091061)) (node (lf 14027448525) (lf 8707610875103090622472) (lf 14027448525) (lf 14027448525)))) (node (node (node (lf 40134926016521) (lf 15705358498) (lf 639588115719241740) (lf 40134926016521)) (node (lf 24741763391493) (lf 2105593) (lf 78070292201486) (lf 24741763391493)) (node (lf 104465417232550) (lf 3178857) (lf 90164919943204) (lf 104465417232550)) (node (lf 1613893) (lf 1144026466477916236) (lf 1613893) (lf 1613893))) (node (node (lf 1171471) (lf 1117020816129196200) (lf 76970511908876) (lf 1171471)) (node (lf 8486322021408760414342) (lf 3293455) (lf 127550328487958) (lf 8486322021408760414342)) (node (lf 3691421747) (lf 3187075) (lf 91264431570982) (lf 3691421747)) (node (lf 128107132035269) (lf 639585916695986184) (lf 128107132035269) (lf 128107132035269))) (node (node (lf 114908697059469) (lf 8523472943) (lf 78070291808270) (lf 114908697059469)) (node (lf 8560118009301034123428) (lf 3260711) (lf 91262283989018) (lf 8560118009301034123428)) (node (lf 12416524441) (lf 918823944785068062) (lf 129749620244522) (lf 12416524441)) (node (lf 130306155323533) (lf 738665108498317320) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 12684861581) (lf 2089209) (lf 8707610878401625505806) (lf 12684861581)) (node (lf 103915460010125) (lf 3342661) (lf 1062957271447273498) (lf 103915460010125)) (node (lf 12819325111) (lf 900815593925050414) (lf 127550328717362) (lf 12819325111)) (node (lf 14027432137) (lf 74771757088776) (lf 14027432137) (lf 14027432137))))))
set_option maxRecDepth 524288 in
private def p11724 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3a228ac0c90b7110ae21580130a29198e0ed85ec8c4f07ac08b8330875707ac08a862685b3020c1d540a585b20292330c0f3052305a430440a78522029a2d1c00d0b4516c607982d505da0c7e18f85b08bbf0abc17685de8cbf07ac19c461982a2186232ec0f30cb705a40744659836e0fa2169c2d3048d192e0dc81ae84c3098432586208b47168c19342d184ce03cc16842fd848e0abc19442cf836e0b3c17e82a30b62068c122822c8ca304dc09d803c85c706dc18d4249836e1942053c0a704920b4e17182d28caf06dc181417f82fe067232ac019017d194e0f284a68ca306e41e4464f82261882324c1b70361190e18a81ce825302340944231826208c22dcc0110c8508ee04b85b88337088432440e3844208ea070c0e303360382326c0f501cd01e6049807883130624044463f804e18fa2f1c0970bc5068e0db81a282af065c0cd81568c970cb416e411d825604720c8c103015504a609481f50321174e04c85d28c930a1411c423b850a08ea323c1e9022a17da322c1e5035606b40da81d3054d190e07880a28643045413042d1837a0334190822d05630ac416845b783d216da2dcc10906ed09e606a823c83330a1413c415b844a02fa086c221050a08fa02bc15b02b202fa02ac103015d000e02a800300ad04260848199021903fe0f585b881fb03f407f819c8c83075418e463f81a600641118601015a187c14ec0bf030e056414e463d8c7a07a40f5857c8c7b123c0f284908c77099c1234639840a09c231ac0d30c6918de2bf81b90af118d605581750159185e06a80aa83db07dc0f6409581b2184a013c09501260064069802684af086412b8253040209c2164c1ad03e606aa135c20504d506ce03a81b305920c2a137c1d50399092e0a886168463092c10f823104e1092e125826e8c0f086c11d429d853a181a0f9c29d03e5077614e81dc842f0a7410b419d853a0672319c2cf01450d061168341048d18c6016862f812e0022316c1e5054d0c36192830c875b07641d641a3802a068a315c0c7059918a600c80088c4f020c312c0eb057e0122311c1e7054d188606480b48c3f034c05545f78bee073230ec01b017d186e04180488c33032405b4387822e02d2161c36f06e2096c1b2408f870e09641c2405b811e0b0c02d45af8b5e0bb230bc2ad016d185606986128633090418c4613803202f22f0c1b7034617840d7461182f2042a307c13104dd0c0e18181ae8c1b07940e6460b83aa073a304c5c701d10d0607683408c0f05d4095819c8c0b171c073460383b2075422146018446035405e45f78bee0c522ffc2b30665070e0e181aa8bfb168c05141a783a6069a2f6c5ed034517ee0fd826e8bf3099c11642bf857e0bb22fbc2b301cd17d608a80e68be7003415745f1822202e22f7c015001a0fba2f6c2fd0001177e08880e68b4f06ec0d84341818602aa19fc1e7067b169c0e6433b829203440564337819e02f2193c0f30643033400680a2863f039c061810f01790c6e150859b03610c6604b821e85f3079c0d9407982be01e20d0c20f03410a5614c829480bb023402e42a585f20a92164c2f905910b1e18c82c6856f0c6415b4317866e0c5a178c33705e10b8e19e832685630d0419042a3867e0c7a139c33b04e5085618d821480030a8c00042a585620002150c2a500010216045808480b7023402d408f8536177a032c09500c9019e04a8066810302440404089811e0222138c2a104e109be150826e84db0a84136426b854209aa05ec099017902fe04c80be8183026406040bb813202ea055c097015502be04b80ae810f023c0434123812a0b8a090c121032e048a2f5c59b05a10aae155800085830be416042bf86320afa2f4c1b30b360b9a2f3c305065b0cf419645b581720ab600082ad05c10ce60d9830380020c0c1a082a486570d04195433181060af602480010b6a0af218ec261039a0c4c1984079804a01e2171c2090276019a0f9c1ff042d07760fc8216834306840f981dc859b0b8c05b42c386720ad618e82c280b704a40fa805a84d30ad41664191832209a22f2c221043d02b604b80ac8bc7053405745e185fa0c022efc12903ea09a216cc2d9016d170605480de85c70b8c2e081b08bbb05bc0b545db84ce0982177c2ef0b8206ba2ecc1110169175e04b809901b9175612082568ba709042e8c225043d173e120821e865f045429a42cb85960cbc1754335812601e217dc33d05790a9e0d78303054e0c3c0e6419183220cd419b82fa864b0cfc19242c5865e0b122dbc5b703a117362e380ea85530aa400045cb822203aa2e4c0b5014a0b6616782d885670acc17745c785da0abe00082ad855e0ab22d6c1d10b5a03aa2e2c1d1053e06ba2e1c2e303661706159830a85770d0415d430986120c641704311867a0c422dfc015014d0b5e15982d68b4300042d080a68b7b044c07345bb822e02e22dcc1b7035d0b3e19f82ce85730cfc15c42f5865e0bd22dbc001062216d619e82a88b670b6c05a45b1802a028a2d7c31303a116b6176831386320c4a2d5c1e50b5307442d3c1b3053f166c187429d853e0a7413b42fd867e0bf22d2c0a50b4700042d0c2cf067e0a8a00bc02d002e00222cfc02d0011167617680ea8b370d0418142e9867a0ba22ccc1130b2602e42cbc2e705b70d0416d459583ca06ca2c9c11301d5) (ReplayFast.packedGroup 6 0xe9a038c097013206f403880cd018e1522038c099012e00842084003820a000c0fd82168007041433583b5026e0a4c13b815d02ea067403881590306022c0018685030d022e1da829304ee041409b82330c71000e14982410cd60ed40ba827702ba041409b819d003a000c0b28071030a093c12185d10b82022c140821f011a0cd20b2c66b076a05d4149827702ba041409b819d00e206141278243045e08d41468335011602361b4836b06da0d9c1b8802f034101c612082930d1900760c68181051d000e00180c3052619ac1da8175020a093c0468007000a159c015803b00d200740028099000e025c1da8105049e06943358175052609dc0ae8137033a09043428297071a0a3c0b283ab00420bc41c5807106ad00861348020811b0a4c13b82410502087a045c08b011a0ea2082c2930482094433583b502ea05c40ef814d02090eae209840107ba0eac1e44171852609dc1208171076f09fc1474171876a065c0b843b58baa090414982530767080410b415582aa054c0ce4317801e0ae60dc831a853304541e64215837208460f2830280f3004c00a8423095e053408d80ad00da01e4317406f829a01ba107c1b70bf107c62cb85bc80fb04542fa85ff0bb500ce15c803300fa01ba0d0c1f1053208440d041bd841e00840de81b90a55083e1f185250196143a106c3b7076606dc1da41a1841e083410a831703410f5e220845901e610c213dc3fd033e0f7c1d78099080203840e480c9036e0d9a060c14d0bc618ac060827a879f074c2ea41f983f2081c02843458382085a016c1b503550026004802d044a046c2f1814d0c560c64348827c8237178c0a6803500dd00b600a800f00120d141f3802d0776026408d822307ca0cfc0ea85cf07d5046e00a800f07d20f9400a800f00120d141f3802d07ae0eea004c099002a003c1e783e50012006c1dd85a907cd02fe112801b023602fc0ce452d8036046a1f7c22506310f5e0f38538879f053413d816300d90f360f585e6854f07940ea82a682df076419f415982de0562177c5f503d60bba0e5c1ff03950ec60ea8622831f063c044433582160c640824237827208dc31c416382c60cd21a7c3b1069e15b407b843e876314b421780f50a2d0e8e2b582670ad90d3e07980f108ad0b4e13382d2856303341588326868b003c00983b0803b00741a78344871f0e0c1d0825b074509561b4836f0692001c10e803d06c60954018824507710e3604c809707ae0f3406483ce87130e4c1038352869f007c1ab413d871a0e2409e838e852b10140db840684d303241f781b707e100861f2865907c5007600e8021069d084e31b8167837606f42ba408582ce084c0b4808504d20a522ebc0f1002218122e5c21b03fe080411c45c98266175a11dc24301ee076411d424d82f6025c1268137020d170e04c812b023d10b604b842d01e610f40ea8440885b10b40ea84308acf087404b810904a204dc0824527812e149c078857103ae159a293c52703ae14ba2dcc1830bb90e462e180b482630e4410f406b80d604c20acc06b02b116be035868683bf01ac0ef429d80d60a7207ec06b01f90b2603582c883e701ac0f941dd80d6077210bc06b042d0676035819c8a7306dc2e241cd83d20732049c0c30b71024629c85ca80d70244049806a851b0a3410f40bb81aa088c05d45398b2e17c2286c5af01cd058612085e48233044c0f285f68183058409980e4817f02fc09680c081af035c08c861286bb11ec0f28478815302a413e42f186ba00220b9c17302d505fe0998610824f005432b40f9824e0bc408980f882b305640bf4337822602d215bc119066d008e15b802300ee01b2138c00d018e17220c3c20904e104c60c3813103390ebe3498099075e0b2434282170a620a4c28685350a721a56152864383aa190a349c099075e14dc16482170a6214cc171850d8132025c28680150d2606ac29841cf83ae073a349c099012e143400a800d0a6207041f64629813218a2315c14d015917ee0dc862a853708842fd4129853604a2118c2050461174604c85d0804f0064013411b844a046a348c13302f6042a0b8c17102d5195611180d90ca9175614985d48bcf176c2f381ae8d1f0a4c129468d852e0a3a345c517004e0ff2344c1b701920b32343c0ad015e034407e411b82aa046c060429d84460a72342c28504ed1a0e14982508b6716cc15045bb855a16ea340c2ad0be119ae149827c80f7020c03d4635854a07a433542d385a6028a155c1130cf5015e04180570555029e0a380a68bf70a140cd823f027217ea1a1c013055d015e1628074804f009c02b426984d20d0a30ac28504f5164e0b4859280af18d430a80d30c3e02fc056812b030e015c0ce429d8c020354056829d015516660b481510b31171e0f483308b6b044c0a885b48683099c1a045938b8e164a33fc0c90cf119f60b485c70b9509ae15782e104d5012615d80488bdb003c0de85ec8b3b0abc08a859c8c4b020c0b4862483bf077c10b467b81e6039a198c11506610ac615885f88cf30ab41c3424b8192092a33bc197020d19d615686208ce703cc338c1150c0919be0b485928cdb0454075426b82a216ea09dc26d04d604ec09c802a8bfb03242fe45a983ce16a2335c315039919a618a860c8ccf005400984308ccb00440788141855e168417680e98282)) (q (ReplayFast.packedGroup 6 0x8401b81dd042e000c0fb81a9043607ec11e800503fa00ac003803d00760d8c1ba815f069500ee10d823d000a00ac003803d012e0d3c021803b06de0d9c1a4836904aa06ec018805a807706a40c085270075010e0d4821b047a00140158007007a08ac01d818b048a0d5201dc1a9043a086c098815f06a100de01b803980520074010804b000a0264003821b042e000c01c81ff040600ac11e805100a604841b24039800a001c01c805900a207e4082806100be063411381a900760dac1d0839b048a149c0c0403b835200ec1ce8259073d00ee04b834f043608f401d8187048a10b41ca81db00e100ee04b852702e100e604c8121020e0dca01bc029003a008402580050132001c10b8003041204dc102820100a206a40908007007a0d941b9838103160d32014c217000e012c087800500720164117801d0042086c0018029040207fc101823d0056014c0444029800e00a401e8063040e08240d4808e805300ec04c8037005206a40e081bf011a044c0da811d056211fa01cc22f021e0084025800703ba085c001812f03fa07dc01e81a9006d00a604b8469090e122c11d841e803b012c00e810f042e04bc0108003000e00a40ee81fd03ee00f40d4822f006f00ec033803706ee06140ec81db093100de07880f7091500a6026804b003a043c10b812f0042001c01481b5006e07fc01e806704ba0de41c48031073500a6026804b003a043c10b812f0042000c066802901ba0914065810f00860114101835e80530074117804b0042007410b8003009a0334087812f013200a4101839b048a11fc089848a8053012c00e810f042e04bc0028021000601340d58265009e026404b820b0072078c08f80e102ba00a406f806900fe065c0b581570279047e132819a819b09741bc404d809600740878217025e008400180c30132001c08f8123046e07ec10481a9008600f401d804d06ee0de40c2835d00ce044c11d8486809b03341cd804d06a5048e087812f0186001c1b0837b073a048c0ee81fd035200f4026835482470e8402280ca823f043c09781ed0402080c1d0837b0086032e066803a803b008400e83730096085c001812f0196080c10481fd020f0e041c28383048a037606e81eb03d2164206ec097019a11ca065c12f06e6025c06581ed0706010c066846f03ca11b2066c0cd090a03cc25140cd8ca603cc0f2848681970d341b980c30132001c04b803d070201340d481c1037e0382026c0310132025c2168421086610e42298387002a0ab200ec04b000a0264003821d012e0484096804d023e065400e80df0526085c0fc806105360142045c1690b99019e04c822f083a044c20f404d8132025c09680dd032a047a01dc099012e022a010c03b004200de1038216804308cc01d802100c6085a010c021043a170c0c9829300390086119803b006e06a40768099012e086c02681230042033411e822f06fe0e141b281bd045201c40c18164809b012c0978216804300dc0d481350132025c10d812300ce07f4047837f07060d740668365047a01340658020819b026404b821b01c217241438238811f0264046808f019a06e423b81130905033604c847902261212047c39504ba0e4a046c099077e044c1de408b88d2044c233404f811e023201dc04f007605ec12680970116041c09980e281170a4c01d404f807605ec04b804f0266058a027c03b02b2170c01d824d01da04ac02782890115013e0258005000e013c0ee802b042e07dc1448173019a08bc1a6801f06fd05ce0d48005000e013c04c809702ca05cc010839482e708a4106839882cb026404b804d08020fa41fa8411002a177a0acc293032504ae01d817b049a025c0ac812b02c70a4c083415985120b0a08ec09908fa044c24440538132001c00280510242025c02180cd009a0eec06483bc8077014c1198007042e080401d8179042e025c119800704021944001810680a7085c119804b000a026400381590326058c0f981f700a20474029827f0115014e0fb8099012e172c029813302ba037a0b1c23302b2064c003803b046a08740b9828e82b308740ef825080a700140158607000e013c021805302b102260d0836e80a706940264043808608bc1c1404d819a0f22025c08700a6012c02682170412063c04540538312086c029818f0505014e1218053000a026404b828702c600ac044819702c9090e10e806d048609d42dc83b68487062410d8283051209da11ac27f04ed08ce04b80030211014e02981970111062e018842d0301014e0ee8005000e062c0298086831702640c5811e8073001c101803903c508be08b8115075d08ae0c383688327025c0c98676844f0df41bd825906f1083612d837e834b06941d28229072d0696113822b0729068612e836a830f0dbc1228362830b129c24e81d70841060e0dc80c70a9d060604c8097087210cc06383b882e307941eb4165850a037a0afc099012e007c03881bd04d2083413d841308360fd420b80f703b604620aec0050132025c0af802901c1010e0ae835b00860d1a0aec04500820d320acc36f06d609741b24137800a0824102802a825f0014003804f03fa0162082c0050132001c08f8121025e0142066c099012e041406580cd08cd041604c809708e2031c23e408f822a02640898474811b0ebc08b848081170e3c047825f04ba) (q (ReplayFast.packedGroup 6 0x196c059809d000d016e078803d01d2016c2b085930ae9016e039805b07fa0884049806680e7101c039855881e3042401e85610066001422680f1052215d2084c0e9021200f40198005021602541a782908217041c21f410981d200cc0028445020f0a9407bc315039d03a62be803d0b2615a2033c0670829000607b81db000100ce019803c81c70a4c0cc40d1822217340a18680817f09042ea868f03a6099418e40b984ca0c82048c113017101d60dc800d0635015e0f285c48067015c0198075002a020e2d582c9093101d601980b700ea0abc170808305920242041c0030d2a067c15782e1092a020c30c84a880eb02dc03a409188b6123430c849a8107116c34a846080af015c01980150592125a03ac45f094a092c248405780660b2424f84970d2a000c25140338066015c00a800d00ea16a4164840e80eb015c0198015001a0b24206406b8612192a02dc0c700c5015e32f803300b6015c05f83d280b70344019c05b0066024400a80b700ea079c035833d068a069a035c1e701c61324064806a80eb016c04880b7002a0b24262808302a201d42c540e3810605440d9409180b602dc33e826b0cfe12fa019c05b0066005416480910ac5027e16485888067016c04f80b70065027e02b84ca80b7027c071801501d2016c082c2c90aad03a6164857681c7027c2d4809f0c4e130206bc1e70671027e04f80c5802a0b242ba409f81ae070c2be80950aea1a542c0405b83ce044402d409182d202440a884c680b714340e8809f061e0b6c2ec403380b619fc2b740018066000202bc15100ad016e2ef81eb01e6044c2ef80e3054a016c150867f0b7603bc0be8333018a0aec1908129008d038e08882bc81c307ac18140df81e216f203ac61905c20b1c03a40338066168206ec0030b0d00ce0a3803281af15fc24785590192016a068c48f080e02fe00680c70cf101fe00a8011087901de0d681d301a100f606e805f003a038403b807f01c600f411280de807b03a410c82c903ca044c05f803d04c203b406b84fe81d30b2427640e3803a017c06e80e100ee0b2427c407f859213f203bc01501c601fc11284e5000601da071c015014a140a070c01d0b56135a06ec22100bd035e132868e819b06e42e2405f8592017a04cc01b0195025e0e2809680bf017c05b84d5012613fc27e84ed0b460f6427f84d509da03cc27e8099003a099c0208463000a035c0f18429021209b41d6407f83ca195a02fc09900fe0074049805f002a1414052c2a10b36165204cc2c9014a134c06e84e3003a026426f81d509c213940d180cd05fd037605284e909a6037406fc2c909c5037600e809309d6019c26f40a585920292068c2a50cd1033607982d7056603a42df4017822619d2002c005002d032e002859e8177032403140a5816e007405280ba80c70abc2d282e100c50296002821f048201dc27f84f909fa02942764077802a032c0ea80770192033407982d2819b13bc0f285e080ef13cc03b85028197142c28280c383ca049a05fc1f10c9d02ee26a84db012613740ea84d7036e18b2033c0f3002a075403340b7800a17941458684814b099c0f2811304c101ce06380728133024c275407781e60462039c2ad066d01ae0f58117072101861128026803b12b42808099044a0074030802707b600e428385a7060e0b140398077029a01b201cc225004e03541648038803b0294280801d0a0e033426c401d89b2029405d809902a602dc06c802101c6007403540bb817e0292030c099029e032c03080d30032056a030c50107b6032c0a780990176141c2d383010546018427d81ad039606aa030c50101320894065814f09ea050c1f7850909e2083c03080c30c3a119205dc005044a035405d8617050a08fc11880e28197029426c80cb0a0e1404066c1b7002a0c6a065c4d9029e02fe04c8655016f067c01c80c3016e051c30a40b7802a169204cc0a5016e0264283850109ce06dc34482cd09b202f6061862a816f139c05b84f48133026427340b782a212b204cc22101321364053c14d0c29026625684f502a20264052c2c909f5026628080150bf60f6c1428615028e0294061823f038a085a04bc0bd0c1e038a04ac00502c101fe26b82250126137426c807f03a607540d684d4812700142e7408f81e20044304408d811a045c197408d88f6044c243408982ea042a03fc60d053e165203ec0f50cb501ee009866280e3033c06885af02960672034c0f105ae0acc18f40678c2a029c3424063827e02da030c1eb0bd219b202fc0150d29016e08885b280b307a408a85ac80a7024c05e4051857e011a027c67b057e186a026c1150c49012e0b4807a808b03c42fe404381e601f2020c1e900f900f63278597055500ee0aa80be80730a1411080e3047e08140e3403783ae17b2018c167052900ae11182788053006c15b40218446025200ec28504ee05dc30a400782d20512002c0210096001c04b801d006e0014014802b0baa085c1048137040a00f40d48039069e00c401d852707ae06040f3836a80770e6c1af804106a100c604b834f006203dc07a816f0a3100e61ac837900820d2a018c097069e10b41eb81e7073500ae1d980298072001601b803f0052007401080050132001c0ee8217000607f40fd81f7007a00ac090836506e60e041c2834d048a00c40c04037803a) (ReplayFast.packedGroup 6 0x2dc04d803d009e11e423b802d06ba195c23e404f80c607ac2d48555097214d4046804e80c714cc2a284e5002a028200fc01f001e004c062405f802e017c012851c80bf005c012804c80ab009400b801e8083090414980550322040c02f82530292010202fc29301760c6202cc24105260c640c88103015e094a02bc30b05f1012604280488087010c2b04053855e0b8408980c3012101162f1806f008a0404040405184da07bc1054045829a011403740258162009201ac313039d00962f1862b029a029c03780c100da05e40408035004a18ba025c0fd0155010e009843e808304e4072402d800e019a000c001000d008604d8006803f007c026846c803f007c0268516803f013429480590a39001e003804d0042007c00382c90b5601fa010c01f002a001c01082c90b5215da010c01f000e0b242d480150ac6017c2e9858f098e1974165804a803f01040168007003e00842468491044a006431e848101de125406d8493036e015a020c02d000e017c1128093014a121c33084a6805b197c0034021800e01ac0d5401f8082007c1648072803f0104003801f0782124403b80230919007e0218041000e00b4152830b00a2007c010405181ae1022010c1eb0042042406d857a803f03cc2fa82ef00a20b9400f863280a307ac08a80510be9010e0208481000e01041fc802d0aae06e407040418082010c16480628087010400382c90b520362020c05f0082001c02182a905d2197402980690006008c03b849c80d3174c2534053854a0c541e383cb052203b41e7860c8087121c1df802300ee120a020c00700be02841528041062a0c2c021802101fe073420081d501b6100a021c02107fd01062d58563005b00b4070402183d6192a003c021000e1472010c00700a6123c02085750afa010c0108580808700543394041800e123c02980410446010c04985808087070c203800d0ce501060038107000e15f42bf848f00a603cc020400780a6001c23680590a51008612081e9022a02fc07685f50c8e0b9c0e9832b01721a0a003c053000e127c01e80210ba6128a010c2c9013a125a003c053008600f40b480690caa00840a7810f01d60bac17a8007028e038c00c8223012d01a603480528087014c07b803d008601e426640438ba6010a04ec65d0566190a021c1e900f2010c2674069859201a404e40f780a60b242c48015013b04540824011802a00442264069802a003420640538a2e15a41648561002a1a542e9856c8067089401940018002014c0348099087501a62ad80690099014e2d5800100a602642234053844a013400d80110bae0abc029406980220292019c06901ed000600d809d0002032c1648033014900060268225013a006c06584410592158c08580110001042e0498570813b00f402685ab0036032c0b482c9013a0abc176865d0ba6023c22c4109842606ba083c5d30b010416045803c81f318ec186860c81e30a4401e40ef84de0c4c2d840d9802a0034207405385aa043c029405f844a017a04bc0d9012e0432074c14b04f9037e0db82a6809b01342d5851880b3016406ec1690079036e1118092809b16ac16480dd0966036c007809d07ce001423781eb009a147a06dc0db08de07ac198803c81b7147c15c83e7000a10c42da8513007a0a4407a80da81bb0b24291404d88de013401e40db8ba614ba063c1eb06410316217800507c9030e0a185cc8177040c0c880db04ad02d60098106815f04e412b40a98bc618ac14580a881470fcc00782a4814305a42ce409d8cce113c0088522812b12cc00b84b880ff126400a846e80f307a4026407380e6005400783e080e7146c006840480cf119c00a847680c7018c1dd80150785018e006800f08d5016e03c84b4808b02b40bf80ae806701fc21540178136005a011c00f0429005e00b802300b600cc006801500220b2404a4017807a008c0088015002e00cc0228063000a0b242124063802a003402282c907a101160068011002a0114164809c808b054430c82dd05be0ba417a865b0142001a011c023008a016c2b7805b0046011403180030ae61a5418d802d0ac9018e022802300b615aa022c01700c600f2011c0bb002f00cc00b80150022003405a4017802e011403380730192008c0dd85f305aa0b8419183270145008e0118045006602d61648443000a1012039c02301b9019e0828023808a005c02d8033016a019c03980050046030a051c2730146188411680ef01f1008e08980228187030c20440738186111a033c0730b06031c03340b5802e016c2ad80c30ab901160628045016a037602d82c90af1031608280b5802e031405a85150bd61922062c017016a030c2ad40b580b6160c34a80dc813b10f400283fa812b02542284017818a156400b809c816711140028406813b016c2bf4095800a1042039c449000a102a035c1b50635016e164803300b60034008801500d601cc2d5840e80e700cc02d8015002200f4002807f084a1664221406b881a0014226405b859201ac02d8033014a158c15782e100e6001420780c7066d01ce15782ed01be113a035c05b014a016c01e803300d601d415783ff08120bb432e8095083101ae00282af05da01ac089866f0bae111a035c441012a00042b8406783ca01ac19b40238372031c13880b5028e008c1704063855e0bdc176808b00c6)))) (q (q (ReplayFast.packedGroup 5 0x32c008401f81360372007c06d001e10fc05a8568801f001404d806701960082002c033004600fc020800509ca10d41648545006a0bb403e8044800b00cc01f801f0a220104002800f0aa21a54037400f8632088402c4005804600cc01f84e5008200b41648545001e0fc40028062803f00fc019809b0092007c0374049807e010401982a5062a0b242a2860b008b000c2a8403f802e0094019803f003e020201fc0530047008c019c5ab00e201ac020402d806601d40228001007e00cc1ea8045059200b426340458066132a01fc03f006612f201fc033099600fc019804500c201c2022c001009a005c164805a807f00cc01f804b008a000403b8040808b0014022403f822a0a940f582a10b3a0ccc0248262806716ac01984b7004a005c2584033816201cc034803f08ba006c0198099084d00ce25d803300fd01ce039831307de133c305807e80e700fc22e801b0c62109c11284bb05da0ca40398319099d01ce07a81d90c9a18ec0878601099900fe25d811500e603b407382ed007e12dc01285df003e01fa01fc03f000e089401382af001201fa039c07f0976020c25b8025003e01ca041c115007e001c30f8009011612aa040c2c90a4101fe16484c480cb032416783010c9101460f180650392014203bc05300bd01d6038809480e7034402f4071804a0102037c2c90a8901b616485608017002c0ec80f505f901ae00b804c80d312bc00084b080cf006c00340378ac215ac01b843e807b14b401e406380f2012a027c05f0a7901061648547009e018c21b80b70081018e03182c90a8d018e0178055808a013e289854d00aa153429f80150a6a199402781eb0672153202ac0a306160fcc0dc81b0809f10dc002804a8083154c020854d035a074c0f081ab0aaa06d40d8830105460c941a040418a9a154c2a38649036e0c0415180410aaa02f42fc402b84ca00aa025c2c9009e012c003849700c2013c1e280550946012c027849f03aa001c01c85ed0941015602583ef000d013e041804b000e0894013804f062e0f1a027c04b000e089401c802704920024108404b80aa11e423d804b000602dc23f80df08f9012e02a847b08f2191423b4023804614ca01ec33b00e2012a016c02d001e0b8c268402d804a12e431f83d50372009425c80d501560a7425e80ed00360bbc22f401f802a007a011c025002e145a006c02d0136008c01e85330aa20fc4079800d01e100f60318067001a026c01e829101e6013a033c64507e5008e2f780230a661544079829109c9008e03383ed0a62008c29a406780ce03cc2a5807507ed019e2f7814080c7191429a404f8c8a1552016c2c9000a) (q (ReplayFast.packedGroup 4 0x14008800f0026000c000834305c60ca400580a50b09002e00986950016160a008c011000a017c009802f0d2a0152008c00500be000c2a1400f800a004c0078003016a15c2007c6950ab5002629d8005800a002400080a90ba1002e07a81db00f6091c0da802a80130024036800b0012003c164844c801f0b240168005001e00f40088009092e01e427c4011813e0026007800b000a00b4008843f0ad200f40f7848503d2002406980190c7e06441d184ef010e04ec16c4009800a003c005843f007a121400485b68023002c002801108aa006c00486950ba6115a00dc00f00c20012008c011001e001408d862880230014007803d00120aa418880110096003c002802d03d2171c13783ef0a09004624f80a10039003e005800f000a001c03380cb085d002e007800b0036002c0098005002200bc00f8021015a02ac07680890046086401486710095008e2e880048043007c0058005067600bc030819f01aa033c2e8828b042e03a401d8050803f174c002400b800a003c04082c9002208941f780270b1a10342c480390b16099c005401b816a14a2008c02f0592010c2b0800f0a2e00142b481d70c6a121400d829d006e0894345400f801e007c00280210136019c1648011001e0894047802301961134049869508ad008e06584548023) (ReplayFast.packedGroup 3 0x44005800d000215bc01e848903aa0cfa008c005001e017c2a080010016003c01e849303d6045426184f70c360b0402b85828017002c00780050891003e007800d0016001406f8446801f06dc006800f0022000401e80130762012a009c0050ab5004606f8010801f003c006801101be0032008c07100820194026400f800200f402581b705320036001800d000a161a006c003001a00142af400d8016003400781b70136000c002844b007a1254177811501fe07ac18282fb05d20cb4023866d018e04940b681f501f60bcc15a8585019a0172007c025000600142a1400d8016000c0268001002e150c00684388017))) (q (ReplayFast.packedGroup 2 0x142ac800180120004006800b059200141128007000612342bd85790532009c018400185920024006800b0006000401e80050af615e422180f50aee180c07c40098016003c02680250011003e005801700130b24004400d8592002c0028556801700340078011001614dc012804d002a1a542b7400b801e) (q (ReplayFast.packedGroup 1 0xb44059400f80061604133803d091e04542be863d0c81003600480050002000c2c08575088a15fc07a81db0c760ca401a857c80170014000804e8013) (ReplayFast.packedGroup 0 0x5b82c90002000c00280090016003401785810aea15fc007851d000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11724 : (runProg 5 (evenMask 217) (s11724,get4 s11724 0) p11724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h55 h57 h66 h74 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u74 (R u65 Z441 65) 74) 105)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u106 := (R u122 (R u105 (R u74 Z2172 74) 105) 122)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u119 := (R u55 Z2787 55)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u107 := (R (R (R u105 (R (R Z2133 u73 73) u97 97) 105) u106 106) u121 121)
  have u109 := (R (R (R u105 (R (R Z2134 u73 73) u97 97) 105) u106 106) u121 121)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u123 (R u107 (R u105 Z2218 105) 107) 123)
  have u111 := (R u123 (R u107 (R u105 Z2227 105) 107) 123)
  have u99 := (R u123 (R u107 (R u105 Z2229 105) 107) 123)
  have u75 := (R u123 (R u107 (R u105 Z2231 105) 107) 123)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u125 (R u109 (R u105 Z2327 105) 109) 125)
  have u101 := (R u125 (R u109 (R u105 Z2338 105) 109) 125)
  have u77 := (R u125 (R u109 (R u105 Z2340 105) 109) 125)
  have good : Claims4 f s11724 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u112 Z2070 112),(R Z6823 u85 85),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z721 u77 77) u110 110),(R u123 (R u107 Z3033 107) 123),(R (R Z7107 u85 85) u89 89),(R (R Z721 u77 77) u110 110)⟩,⟨Z1139,Z3642,(R (R (R Z7453 u77 77) u99 99) u101 101),Z1139⟩,⟨(R u96 Z1600 96),Z4386,(R (R Z7700 u89 89) u99 99),(R u96 Z1600 96)⟩⟩,⟨⟨Z161,(R u123 (R u113 Z2603 113) 123),Z6896,Z161⟩,⟨Z900,(R u112 (R u96 Z3310 96) 112),(R Z7139 u99 99),Z900⟩,⟨(R (R Z1197 u85 85) u119 119),Z3794,(R Z7522 u99 99),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1723,Z4634,Z1723,Z1723⟩⟩,⟨⟨Z309,(R u125 (R u113 Z2712 113) 125),(R (R Z6974 u85 85) u101 101),Z309⟩,⟨Z988,Z3390,(R (R (R Z7345 u75 75) u89 89) u101 101),Z988⟩,⟨(R u57 Z1261 57),Z3868,(R Z7582 u89 89),(R u57 Z1261 57)⟩,⟨Z1857,(R Z6737 u89 89),Z1857,Z1857⟩⟩,⟨⟨Z386,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7063 u75 75),Z386⟩,⟨Z1038,Z3505,(R (R Z7412 u77 77) u89 89),Z1038⟩,⟨(R u96 Z1457 96),Z4238,(R (R Z7643 u85 85) u99 99),(R u96 Z1457 96)⟩,⟨Z1969,(R Z6795 u89 89),Z1969,Z1969⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u112 Z2076 112),(R (R Z6831 u89 89) u101 101),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R (R (R Z773 u75 75) u77 77) u111 111),(R u125 (R u109 Z3134 109) 125),(R Z7112 u85 85),(R (R (R Z773 u75 75) u77 77) u111 111)⟩,⟨(R Z1144 u85 85),Z3649,(R (R Z7463 u77 77) u101 101),(R Z1144 u85 85)⟩,⟨(R u96 Z1604 96),Z4438,(R (R Z7733 u99 99) u101 101),(R u96 Z1604 96)⟩⟩,⟨⟨(R Z189 u66 66),Z2647,(R Z6936 u77 77),(R Z189 u66 66)⟩,⟨Z920,Z3321,Z7158,Z920⟩,⟨(R u32 Z1221 32),Z3816,(R (R Z7531 u99 99) u101 101),(R u32 Z1221 32)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z4768,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z2759 u50 50) u53 53),(R Z6986 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨Z993,Z3430,(R Z7356 u75 75),Z993⟩,⟨(R u122 Z1348 122),Z3986,Z7591,(R u122 Z1348 122)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6742,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩⟩,⟨⟨(R u74 Z497 74),Z2866,(R Z7083 u85 85),(R u74 Z497 74)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z3521,(R Z7417 u77 77),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1483,Z4278,(R (R (R Z7652 u85 85) u99 99) u101 101),Z1483⟩,⟨(R u55 Z1993 55),Z6800,(R u55 Z1993 55),(R u55 Z1993 55)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u48 Z2409 48),Z6842,(R u1 Z41 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3158,(R (R Z7120 u89 89) u101 101),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1160,Z3665,(R Z7492 u99 99),Z1160⟩,⟨(R u32 Z1642 32),Z4554,(R (R Z7771 u99 99) u101 101),(R u32 Z1642 32)⟩⟩,⟨⟨Z263,Z2660,(R Z6951 u101 101),Z263⟩,⟨Z936,Z3327,(R (R Z7311 u75 75) u99 99),Z936⟩,⟨(R u96 Z1236 96),Z3824,(R Z7568 u85 85),(R u96 Z1236 96)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u43 43) u51 51),Z6717,(R (R (R (R Z1789 u3 3) u33 33) u43 43) u51 51),(R (R (R (R Z1789 u3 3) u33 33) u43 43) u51 51)⟩⟩,⟨⟨Z348,(R Z2781 u114 114),Z6995,Z348⟩,⟨Z1017,Z3489,(R (R Z7371 u75 75) u101 101),Z1017⟩,⟨Z1374,Z4014,(R Z7600 u99 99),Z1374⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u45 45) u53 53),(R Z6769 u75 75),(R (R (R (R Z1897 u5 5) u33 33) u45 45) u53 53),(R (R (R (R Z1897 u5 5) u33 33) u45 45) u53 53)⟩⟩,⟨⟨Z518,(R Z2891 u119 119),Z7089,Z518⟩,⟨Z1101,Z3531,(R (R (R Z7426 u77 77) u85 85) u101 101),Z1101⟩,⟨(R u96 Z1547 96),Z4310,(R (R Z7662 u85 85) u101 101),(R u96 Z1547 96)⟩,⟨(R u48 Z2035 48),(R Z6809 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2511 113),(R Z6858 u101 101),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u48 (R u32 Z3274 32) 48),(R Z7129 u101 101),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1180,Z3756,(R (R Z7504 u85 85) u101 101),Z1180⟩,⟨(R u96 Z1649 96),Z4586,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R Z294 u66 66),(R Z2675 u114 114),Z6966,(R Z294 u66 66)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3372,(R (R Z7324 u75 75) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1245 96),Z3831,(R Z7573 u85 85),(R u96 Z1245 96)⟩,⟨Z1822,Z6726,Z1822,Z1822⟩⟩,⟨⟨Z352,(R u55 Z2795 55),(R Z7011 u101 101),Z352⟩,⟨Z1025,Z3498,(R (R Z7403 u77 77) u101 101),Z1025⟩,⟨(R u96 Z1440 96),Z4194,(R (R (R Z7634 u85 85) u89 89) u99 99),(R u96 Z1440 96)⟩,⟨Z1934,(R Z6783 u77 77),Z1934,Z1934⟩⟩,⟨⟨(R (R Z616 u75 75) u108 108),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7098 u99 99),(R (R Z616 u75 75) u108 108)⟩,⟨Z1119,Z3613,(R (R Z7444 u77 77) u99 99),Z1119⟩,⟨(R u96 Z1559 96),Z4338,(R Z7691 u89 89),(R u96 Z1559 96)⟩,⟨(R u112 Z2061 112),(R (R Z6818 u85 85) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u112 Z2071 112),(R Z6824 u85 85),(R u65 Z24 65)⟩,⟨Z735,(R u123 (R Z3047 u121 121) 123),(R Z7108 u85 85),Z735⟩,⟨Z1140,Z3644,(R (R Z7455 u77 77) u99 99),Z1140⟩,⟨(R u96 Z1601 96),Z4390,(R (R Z7706 u89 89) u101 101),(R u96 Z1601 96)⟩⟩,⟨⟨(R Z165 u3 3),(R u113 Z2605 113),(R Z6919 u75 75),(R Z165 u3 3)⟩,⟨(R (R Z906 u17 17) u50 50),Z3317,(R Z7140 u99 99),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1200 u85 85) u119 119),Z3799,(R Z7523 u101 101),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z1735 u33 33) u50 50),Z4646,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z310,Z2734,(R Z6982 u89 89),Z310⟩,⟨Z989,Z3397,(R (R Z7347 u75 75) u89 89),Z989⟩,⟨(R u57 Z1267 57),Z3886,(R Z7583 u89 89),(R u57 Z1267 57)⟩,⟨Z1860,Z6738,Z1860,Z1860⟩⟩,⟨⟨Z392,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7072 u77 77),Z392⟩,⟨Z1039,Z3506,(R Z7413 u77 77),Z1039⟩,⟨(R u96 Z1458 96),Z4254,(R (R Z7644 u85 85) u101 101),(R u96 Z1458 96)⟩,⟨(R (R Z1975 u101 101) u110 110),Z6796,(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2079,(R Z6833 u89 89),(R u1 Z36 1)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u125 (R u109 Z3139 109) 125),(R Z7113 u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1145 u85 85),Z3651,(R Z7474 u77 77),(R Z1145 u85 85)⟩,⟨(R u96 Z1606 96),Z4474,(R Z7735 u99 99),(R u96 Z1606 96)⟩⟩,⟨⟨(R Z190 u66 66),Z2648,(R Z6947 u85 85),(R Z190 u66 66)⟩,⟨(R (R Z932 u66 66) u114 114),Z3323,(R (R (R Z7298 u75 75) u77 77) u99 99),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1229 96),Z3820,(R Z7533 u99 99),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u106 106) u114 114),Z5288,(R (R (R (R Z1762 u66 66) u97 97) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u106 106) u114 114)⟩⟩,⟨⟨Z334,Z2764,(R Z6987 u89 89),Z334⟩,⟨Z999,Z3446,(R (R (R Z7362 u75 75) u99 99) u101 101),Z999⟩,⟨(R u122 Z1351 122),Z3990,Z7592,(R u122 Z1351 122)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6743,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u106 106),(R Z2887 u119 119),Z7085,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u106 106)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z3522,(R Z7418 u77 77),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4282,(R (R Z7654 u85 85) u99 99),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u55 Z1996 55),Z6801,(R u55 Z1996 55),(R u55 Z1996 55)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u48 Z2411 48),(R Z6850 u99 99),(R u1 Z42 1)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u125 (R u122 Z3189 122) 125),(R Z7122 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u55 Z1161 55),Z3668,(R Z7493 u101 101),(R u55 Z1161 55)⟩,⟨(R u96 Z1643 96),Z4558,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z272 u5 5),Z2671,Z6954,(R Z272 u5 5)⟩,⟨Z941,Z3328,(R (R Z7312 u75 75) u101 101),Z941⟩,⟨(R u96 Z1238 96),Z3825,(R (R Z7569 u85 85) u99 99),(R u96 Z1238 96)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51),Z6721,(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51),(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51)⟩⟩,⟨⟨Z349,(R Z2782 u114 114),Z6996,Z349⟩,⟨Z1018,Z3491,(R Z7398 u77 77),Z1018⟩,⟨(R u123 Z1395 123),Z4018,(R Z7606 u101 101),(R u123 Z1395 123)⟩,⟨Z1924,(R (R Z6770 u75 75) u99 99),Z1924,Z1924⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),Z7090,(R (R (R Z536 u3 3) u9 9) u43 43)⟩,⟨Z1102,Z3533,(R (R Z7428 u77 77) u85 85),Z1102⟩,⟨(R u96 Z1548 96),Z4314,(R Z7673 u85 85),(R u96 Z1548 96)⟩,⟨(R u48 Z2041 48),(R Z6810 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2514 113),Z6869,(R u65 Z126 65)⟩,⟨Z883,(R u48 (R u32 Z3284 32) 48),Z7131,Z883⟩,⟨Z1191,Z3761,(R Z7512 u89 89),Z1191⟩,⟨(R u96 Z1652 96),Z4590,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R Z295 u66 66),(R Z2676 u114 114),(R (R Z6971 u85 85) u89 89),(R Z295 u66 66)⟩,⟨Z984,Z3384,(R (R (R Z7334 u75 75) u85 85) u99 99),Z984⟩,⟨(R u96 Z1247 96),Z3839,(R Z7578 u89 89),(R u96 Z1247 96)⟩,⟨Z1828,Z6734,Z1828,Z1828⟩⟩,⟨⟨Z377,(R u55 Z2796 55),(R Z7058 u75 75),Z377⟩,⟨Z1027,Z3500,(R Z7405 u77 77),Z1027⟩,⟨(R u96 Z1450 96),Z4198,(R (R (R Z7635 u85 85) u89 89) u101 101),(R u96 Z1450 96)⟩,⟨Z1943,(R (R Z6785 u77 77) u101 101),Z1943,Z1943⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R u122 (R (R (R Z2996 u106 106) u114 114) u121 121) 122),(R Z7099 u101 101),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,⟨Z1121,Z3617,(R (R Z7445 u77 77) u101 101),Z1121⟩,⟨(R u96 Z1560 96),Z4354,(R Z7692 u89 89),(R u96 Z1560 96)⟩,⟨(R u112 Z2064 112),(R Z6819 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z2073 112),(R Z6829 u89 89),(R u65 Z26 65)⟩,⟨Z747,(R u123 (R u122 Z3080 122) 123),(R (R Z7109 u85 85) u99 99),Z747⟩,⟨(R Z1142 u85 85),Z3645,(R (R Z7456 u77 77) u99 99),(R Z1142 u85 85)⟩,⟨(R u96 Z1602 96),Z4406,(R (R Z7707 u89 89) u101 101),(R u96 Z1602 96)⟩⟩,⟨⟨Z175,(R u123 (R u113 Z2616 113) 123),(R Z6922 u75 75),Z175⟩,⟨(R (R Z907 u17 17) u50 50),Z3319,(R Z7146 u101 101),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1215 32),Z3810,Z7525,(R u32 Z1215 32)⟩,⟨(R (R (R Z1759 u97 97) u106 106) u114 114),Z4710,(R (R (R Z1759 u97 97) u106 106) u114 114),(R (R (R Z1759 u97 97) u106 106) u114 114)⟩⟩,⟨⟨Z320,Z2750,(R (R Z6983 u89 89) u99 99),Z320⟩,⟨Z991,Z3427,(R (R Z7353 u75 75) u99 99),Z991⟩,⟨(R (R Z1275 u9 9) u17 17),Z3974,(R Z7588 u99 99),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1863,(R Z6739 u99 99),Z1863,Z1863⟩⟩,⟨⟨Z400,Z2840,(R (R Z7074 u77 77) u101 101),Z400⟩,⟨Z1040,Z3517,(R (R Z7414 u77 77) u99 99),Z1040⟩,⟨Z1466,Z4258,(R Z7646 u85 85),Z1466⟩,⟨(R u55 Z1989 55),(R Z6797 u99 99),(R u55 Z1989 55),(R u55 Z1989 55)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u48 Z2253 48),(R Z6839 u99 99),(R u1 Z38 1)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u125 (R u109 Z3151 109) 125),(R Z7118 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1146 u85 85),Z3661,(R Z7489 u85 85),(R Z1146 u85 85)⟩,⟨(R u96 Z1607 96),Z4482,(R Z7736 u99 99),(R u96 Z1607 96)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2651 u50 50) u51 51),Z6949,(R u65 Z221 65)⟩,⟨(R (R Z933 u66 66) u114 114),Z3325,(R (R (R Z7299 u75 75) u77 77) u101 101),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1232 96),Z3821,(R Z7534 u99 99),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z5477,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114)⟩⟩,⟨⟨Z335,Z2775,(R Z6992 u99 99),Z335⟩,⟨Z1005,Z3467,(R (R Z7364 u75 75) u99 99),Z1005⟩,⟨(R u122 (R u74 Z1353 74) 122),Z3994,(R (R Z7597 u99 99) u101 101),(R u122 (R u74 Z1353 74) 122)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6765 u75 75),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u106 106),(R Z2888 u119 119),(R Z7086 u99 99),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u106 106)⟩,⟨Z1095,Z3524,(R (R Z7424 u77 77) u85 85),Z1095⟩,⟨(R u32 Z1521 32),(R Z4286 u106 106),(R (R Z7655 u85 85) u99 99),(R u32 Z1521 32)⟩,⟨(R (R (R Z2027 u101 101) u111 111) u119 119),(R Z6806 u85 85),(R (R (R Z2027 u101 101) u111 111) u119 119),(R (R (R Z2027 u101 101) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u48 Z2471 48),(R Z6851 u99 99),(R u1 Z45 1)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z3234 u59 59) u61 61),(R Z7123 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u55 Z1164 55),Z3670,(R Z7502 u85 85),(R u55 Z1164 55)⟩,⟨(R u96 Z1644 96),Z4574,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨Z281,Z2672,(R Z6962 u99 99),Z281⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3339,(R Z7322 u75 75),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1241 96),Z3829,(R (R Z7570 u85 85) u101 101),(R u96 Z1241 96)⟩,⟨Z1818,(R Z6722 u99 99),Z1818,Z1818⟩⟩,⟨⟨Z350,(R Z2783 u114 114),(R (R Z7001 u99 99) u101 101),Z350⟩,⟨Z1019,Z3495,(R Z7401 u77 77),Z1019⟩,⟨(R u123 Z1404 123),Z4034,(R Z7607 u101 101),(R u123 Z1404 123)⟩,⟨Z1930,(R (R Z6771 u75 75) u101 101),Z1930,Z1930⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R u122 Z2985 122),(R Z7096 u89 89),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,⟨Z1105,Z3559,(R (R (R Z7436 u77 77) u89 89) u101 101),Z1105⟩,⟨(R u96 Z1556 96),Z4330,(R (R Z7688 u89 89) u99 99),(R u96 Z1556 96)⟩,⟨(R u48 Z2050 48),Z6812,(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨Z158,(R u113 Z2517 113),Z6888,Z158⟩,⟨Z894,(R u112 (R u96 Z3306 96) 112),Z7132,Z894⟩,⟨(R Z1195 u85 85),Z3763,(R (R Z7513 u89 89) u99 99),(R Z1195 u85 85)⟩,⟨(R u96 Z1658 96),Z4606,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R Z296 u66 66),(R Z2677 u114 114),(R Z6972 u85 85),(R Z296 u66 66)⟩,⟨Z985,Z3385,(R (R (R Z7335 u75 75) u85 85) u101 101),Z985⟩,⟨Z1255,Z3854,(R (R Z7579 u89 89) u99 99),Z1255⟩,⟨Z1834,Z6735,Z1834,Z1834⟩⟩,⟨⟨Z379,(R u55 Z2797 55),(R (R Z7059 u75 75) u99 99),Z379⟩,⟨Z1036,Z3501,(R Z7406 u77 77),Z1036⟩,⟨(R u96 Z1452 96),Z4214,(R (R Z7637 u85 85) u89 89),(R u96 Z1452 96)⟩,⟨Z1950,(R Z6787 u77 77),Z1950,Z1950⟩⟩,⟨⟨Z671,(R u122 (R (R (R Z2997 u106 106) u114 114) u121 121) 122),Z7101,Z671⟩,⟨Z1133,Z3632,(R Z7447 u77 77),Z1133⟩,⟨(R u32 Z1578 32),Z4366,(R (R (R Z7697 u89 89) u99 99) u101 101),(R u32 Z1578 32)⟩,⟨(R u112 Z2065 112),(R (R Z6820 u85 85) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u112 Z2074 112),(R (R Z6830 u89 89) u99 99),(R u65 Z29 65)⟩,⟨(R (R (R Z772 u75 75) u77 77) u111 111),(R u123 (R u122 Z3082 122) 123),(R (R Z7110 u85 85) u101 101),(R (R (R Z772 u75 75) u77 77) u111 111)⟩,⟨(R Z1143 u85 85),Z3647,(R (R Z7462 u77 77) u101 101),(R Z1143 u85 85)⟩,⟨(R u96 Z1603 96),Z4418,(R Z7718 u89 89),(R u96 Z1603 96)⟩⟩,⟨⟨(R Z188 u66 66),Z2646,(R (R Z6923 u75 75) u99 99),(R Z188 u66 66)⟩,⟨(R (R Z908 u17 17) u50 50),Z3320,(R Z7147 u101 101),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1216 32),Z3813,Z7526,(R u32 Z1216 32)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),Z4718,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R (R Z1760 u66 66) u97 97) u106 106)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z2757 u50 50) u53 53),(R (R Z6984 u89 89) u101 101),(R (R Z323 u3 3) u5 5)⟩,⟨Z992,Z3428,(R (R Z7354 u75 75) u101 101),Z992⟩,⟨Z1307,Z3982,(R Z7589 u101 101),Z1307⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6740 u101 101),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩⟩,⟨⟨Z404,(R u55 Z2841 55),Z7082,Z404⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z3519,(R (R Z7415 u77 77) u101 101),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1477,Z4274,(R Z7647 u85 85),Z1477⟩,⟨Z1990,(R Z6798 u101 101),Z1990,Z1990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u48 Z2359 48),(R Z6840 u101 101),(R u1 Z39 1)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u125 (R Z3153 u121 121) 125),(R (R Z7119 u89 89) u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1148,Z3663,Z7491,Z1148⟩,⟨(R u96 Z1608 96),Z4522,(R Z7743 u101 101),(R u96 Z1608 96)⟩⟩,⟨⟨Z247,Z2659,(R Z6950 u99 99),Z247⟩,⟨(R (R Z934 u66 66) u114 114),Z3326,(R Z7307 u75 75),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1235 96),Z3823,(R Z7541 u101 101),(R u96 Z1235 96)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6402 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z347,Z2776,(R Z6993 u101 101),Z347⟩,⟨Z1016,Z3488,(R (R Z7365 u75 75) u99 99),Z1016⟩,⟨Z1360,Z4010,(R Z7599 u99 99),Z1360⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u45 45) u53 53),(R Z6766 u75 75),(R (R (R (R Z1896 u5 5) u33 33) u45 45) u53 53),(R (R (R (R Z1896 u5 5) u33 33) u45 45) u53 53)⟩⟩,⟨⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u106 106),(R Z2890 u119 119),(R Z7087 u101 101),(R (R u74 (R (R Z510 u66 66) u73 73) 74) u106 106)⟩,⟨Z1100,Z3525,(R (R (R Z7425 u77 77) u85 85) u99 99),Z1100⟩,⟨(R u96 Z1546 96),Z4298,(R (R Z7661 u85 85) u101 101),(R u96 Z1546 96)⟩,⟨(R (R (R (R Z2029 u99 99) u101 101) u111 111) u119 119),Z6808,(R (R (R (R Z2029 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2029 u99 99) u101 101) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112),(R Z6857 u101 101),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u125 (R u123 Z3250 123) 125),(R Z7128 u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u55 Z1167 55),Z3675,(R (R Z7503 u85 85) u99 99),(R u55 Z1167 55)⟩,⟨(R u96 Z1645 96),Z4578,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨Z289,Z2673,(R Z6963 u101 101),Z289⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3357,(R (R Z7323 u75 75) u99 99),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1242 96),Z3830,(R Z7572 u85 85),(R u96 Z1242 96)⟩,⟨Z1821,Z6725,Z1821,Z1821⟩⟩,⟨⟨Z351,(R Z2785 u114 114),(R Z7004 u99 99),Z351⟩,⟨Z1021,Z3496,(R (R Z7402 u77 77) u99 99),Z1021⟩,⟨(R (R Z1407 u75 75) u89 89),Z4082,(R (R Z7633 u85 85) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z1931,(R Z6773 u75 75),Z1931,Z1931⟩⟩,⟨⟨Z565,(R u122 (R (R (R Z2993 u106 106) u114 114) u121 121) 122),Z7097,Z565⟩,⟨Z1114,Z3560,(R (R Z7438 u77 77) u89 89),Z1114⟩,⟨(R u96 Z1558 96),Z4334,(R (R Z7689 u89 89) u101 101),(R u96 Z1558 96)⟩,⟨(R u112 Z2058 112),Z6813,(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩⟩,⟨⟨⟨Z160,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R Z6889 u85 85),Z160⟩,⟨Z895,(R u112 (R u96 Z3309 96) 112),(R (R Z7137 u99 99) u101 101),Z895⟩,⟨(R (R Z1196 u85 85) u119 119),Z3793,(R (R Z7514 u89 89) u101 101),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1712,Z4618,Z1712,Z1712⟩⟩,⟨⟨Z300,(R Z2678 u114 114),(R (R Z6973 u85 85) u99 99),Z300⟩,⟨Z986,Z3388,(R (R Z7337 u75 75) u85 85),Z986⟩,⟨(R u57 Z1258 57),Z3866,(R (R Z7580 u89 89) u101 101),(R u57 Z1258 57)⟩,⟨Z1856,(R Z6736 u85 85),Z1856,Z1856⟩⟩,⟨⟨Z383,(R u55 Z2807 55),(R (R Z7060 u75 75) u101 101),Z383⟩,⟨Z1037,Z3503,(R (R Z7411 u77 77) u85 85),Z1037⟩,⟨(R u96 Z1456 96),Z4218,(R (R Z7638 u85 85) u89 89),(R u96 Z1456 96)⟩,⟨Z1966,(R Z6794 u85 85),Z1966,Z1966⟩⟩,⟨⟨(R u74 Z714 74),(R u123 (R u107 Z3031 107) 123),Z7102,(R u74 Z714 74)⟩,⟨Z1138,Z3641,(R Z7448 u77 77),Z1138⟩,⟨(R u96 Z1599 96),Z4382,(R (R Z7699 u89 89) u99 99),(R u96 Z1599 96)⟩,⟨(R u112 Z2067 112),(R (R Z6821 u85 85) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11724 ok11724)
