import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s25778 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043744270026546003992) (lf 90117) (lf 90117)) (node (lf 11745419407) (lf 1157554856136638478) (lf 11745419407) (lf 11745419407)) (node (lf 133605361361107) (lf 9224038646573628030988) (lf 133605361361107) (lf 133605361361107)) (node (lf 139105067229371) (lf 9076897060438632464434) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 81605370723245044522893318) (lf 9150666011339979096094) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015642841255) (lf 945849391041364010) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 6567806580245934718990) (lf 1794139) (lf 1794139)) (lf 3408145)) (node (node (lf 10330573028833030774806) (lf 9298122883533751631926) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341879) (lf 141304022384744) (lf 8523341879) (lf 8523341879)) (node (lf 8121098345) (lf 9224173758960495902740) (lf 8121098345) (lf 8121098345)) (lf 3162451)) (node (node (lf 3691372583) (lf 10805673996) (lf 3691372583) (lf 3691372583)) (node (lf 1053955576194228362) (lf 129753513033766) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16309182643) (lf 7748434242956652068902) (lf 16309182643) (lf 16309182643)) (lf 6715326490739862650896))) (node (node (node (lf 5033287691) (lf 7895918118056491204636) (lf 5033287691) (lf 5033287691)) (node (lf 16174686353) (lf 945844442366623764) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 9224137725765430362124) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 945866979402203210) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 936845490254913676) (lf 7822230229749414133804) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8120639529) (lf 1157540564901183538) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 882783599270068238) (lf 8389369933) (lf 8389369933)) (lf 3359007)) (node (node (lf 14698373267) (lf 9372026955618059157562) (lf 14698373267) (lf 14698373267)) (node (lf 1564857) (lf 115458116829196) (lf 1564857) (lf 1564857)) (node (lf 16846250155) (lf 1107966880113295380) (lf 16846250155) (lf 16846250155)) (lf 3178861)) (node (node (lf 1342104577880981547) (lf 14094180434) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130305886871693) (lf 134152364916786) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117027414004367540) (lf 9002956955159259398182) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9371846788543219826704))) (node (node (node (lf 24740957921293) (lf 9371864809538799108124) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1157540563022135318) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 8707809035685718540300) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114816735) (lf 9224471030620763357266) (lf 17114816735) (lf 17114816735))) (node (node (lf 99516339626131) (lf 9298140892434703007788) (lf 99516339626131) (lf 99516339626131)) (node (lf 11585104751533025091626) (lf 1157554859760517188) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6375989279) (lf 9224480000436622770190) (lf 6375989279) (lf 6375989279)) (lf 3227955)) (node (node (lf 14832345229) (lf 9150666036628746534988) (lf 14832345229) (lf 14832345229)) (node (lf 46734412128261) (lf 134149948997646) (lf 46734412128261) (lf 46734412128261)) (node (lf 1135039063399415980) (lf 9076563778673043652630) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3449251)) (node (node (lf 1417261) (lf 1157516373094875148) (lf 1417261) (lf 1417261)) (node (lf 1504253957957607498) (lf 129756465823826) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 136905775308983) (lf 9076680883258471776298) (lf 136905775308983) (lf 136905775308983)) (lf 7526974227183351070744))) (node (node (node (lf 112711552966797) (lf 7600878300367170224158) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 1157540564095877158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 666610817155891214) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 30238650327047) (lf 8043744285419708792884) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094009373) (lf 115459526295634) (lf 4094009373) (lf 4094009373)) (node (lf 1826977) (lf 9224119715764967358484) (lf 1826977) (lf 1826977)) (lf 3178821)) (node (node (lf 1318945) (lf 9372062999808240975958) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 93468555034646) (lf 14027399365) (lf 14027399365)) (node (lf 1974385) (lf 9076707893861119770646) (lf 1974385) (lf 1974385)) (lf 3473791)) (node (node (lf 15906218125) (lf 1157560353560641548) (lf 15906218125) (lf 15906218125)) (node (lf 14027448521) (lf 7231763265011608305676) (lf 14027448521) (lf 14027448521)) (node (lf 136905775554777) (lf 7453367409167124955186) (lf 136905775554777) (lf 136905775554777)) (lf 7527055291976643887128)))) (node (node (node (node (lf 1196170) (lf 8855419023669752184856) (lf 1196170) (lf 1196170)) (node (lf 3288702993) (lf 1125988427059118094) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970819895442) (lf 6272640659568023879692) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 138005018534075) (lf 945863680867319876) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 783713206245908618) (lf 9297996775047603634216) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015642742935) (lf 1062942981353209898) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072694859) (lf 765690008958222350) (lf 67626072694859) (lf 67626072694859)) (lf 3277077)) (node (node (lf 972878685320454292) (lf 9372062982216054931510) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325103) (lf 1157560360539963508) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642313) (lf 8707745989688981749780) (lf 66528037642313) (lf 66528037642313)) (lf 3342675)) (node (node (lf 100617059377319) (lf 10805739540) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 97867943788586) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867061) (lf 9224173768856100552742) (lf 68727597867061) (lf 68727597867061)) (lf 9371657637358869921808))) (node (node (node (lf 11476770955) (lf 6641602571436743295004) (lf 11476770955) (lf 11476770955)) (node (lf 168229171789875) (lf 1062938032678469652) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311307415701) (lf 7453367388276404027404) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067180253) (lf 1062960569982451786) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161191059) (lf 9371846803936382615596) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 1157554858552557618) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 909805197034340366) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 981886983952629906) (lf 9298140907827865796680) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 1548465) (lf 135249326424076) (lf 1548465) (lf 1548465)) (node (lf 68727060930605) (lf 9224470996535902896148) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 102816082665643) (lf 15839010924) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306960629957) (lf 13154189380) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523817079) (lf 1098969576328986662) (lf 8523817079) (lf 8523817079)) (lf 9371900831738748370960))) (node (node (node (lf 42334217674757) (lf 9298140883638609985564) (lf 42334217674757) (lf 42334217674757)) (node (lf 11363464596172608782356) (lf 1157559254720086038) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12618104422856315822162) (lf 1098955282677825548) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445881521099733975230) (lf 1108019656671527016) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136348821) (lf 9372062976718496792620) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001394393259) (lf 1157560357318737988) (lf 138001394393259) (lf 138001394393259)) (node (lf 14967070879) (lf 7748308132271480815636) (lf 14967070879) (lf 14967070879)) (lf 3391797)) (node (node (lf 34636696838159) (lf 9372062994310682837068) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246212) (lf 91269397528596) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114734799) (lf 7748434234160559046678) (lf 17114734799) (lf 17114734799)) (lf 3244411)) (node (node (lf 59927477723179) (lf 882794047046451212) (lf 59927477723179) (lf 59927477723179)) (node (lf 14966972619) (lf 15838576744) (lf 14966972619) (lf 14966972619)) (node (lf 140204310192311) (lf 9002920928561263624234) (lf 140204310192311) (lf 140204310192311)) (lf 6346391613663047041048))) (node (node (node (lf 7527046286980976582794) (lf 7896044219945569435678) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 1098969579348983846) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 6272568603073497448462) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 118208171548823) (lf 9371927873127721943092) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 1098993768604794962) (lf 12685107373) (lf 12685107373)) (node (lf 1810593) (lf 7748398204264028389396) (lf 1810593) (lf 1810593)) (lf 3293509)) (node (node (lf 270353) (lf 9372026973210245202010) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 115458787917846) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177937) (lf 1098960780235964438) (lf 16175177937) (lf 16175177937)) (lf 6346364587667236257808)) (node (node (lf 26941189349391) (lf 1157507577135939598) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948553) (lf 9002650696090946486284) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315055288) (lf 909824988243640370) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7527091320773662916632)))) (node (node (node (node (lf 1543626759) (lf 9150666008041444212760) (lf 1543626759) (lf 1543626759)) (node (lf 11879702701) (lf 1157516373631746068) (lf 11879702701) (lf 11879702701)) (node (lf 51132995625029) (lf 8707610877302113878028) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372081034554964132026) (lf 1098986069003403332) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 927837191354310794) (lf 9371909852132142661672) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9076653869361651925158) (lf 1107978977626996778) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569931) (lf 7231925395697705566222) (lf 14698569931) (lf 14698569931)) (lf 3424537)) (node (node (lf 12550643859) (lf 8043699252721969889338) (lf 12550643859) (lf 12550643859)) (node (lf 17114325175) (lf 78074720927756) (lf 17114325175) (lf 17114325175)) (node (lf 1941739) (lf 909808495569223700) (lf 1941739) (lf 1941739)) (lf 3359067)) (node (node (lf 1384489) (lf 17248206870) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 11409358890) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675405039931916340) (lf 8707745999584586399782) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9371720687753653223440))) (node (node (node (lf 13624270987) (lf 7822230220953321111580) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 1157562553120800788) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 9224254819355742208012) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513899808129212) (lf 9076897073632771997770) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1466515) (lf 9150503889449974857772) (lf 1466515) (lf 1466515)) (node (lf 16711622837) (lf 1157560356110778418) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 8707809036785230168078) (lf 16980353229) (lf 16980353229)) (lf 3195179)) (node (node (lf 1286173) (lf 8855392030659290234956) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 91268994875406) (lf 1515681) (lf 1515681)) (node (lf 1639378441600868396) (lf 747680008495218710) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3309941)) (node (node (lf 129205167038635) (lf 16510099574) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 137452107808836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 7748434245155675324458) (lf 8121147447) (lf 8121147447)) (lf 9298140877041540218896))) (node (node (node (lf 95117487743115) (lf 9372062967922403770396) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685058227) (lf 765703206922960934) (lf 12685058227) (lf 12685058227)) (node (lf 14967038163) (lf 9224470992137856385036) (lf 14967038163) (lf 14967038163)) (lf 1056889)) (node (node (lf 954862087519248530) (lf 9372026949020989390894) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16845889723) (lf 141300801011786) (lf 16845889723) (lf 16845889723)) (node (lf 17114587343) (lf 6567788569145960087572) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 10551960966121102950414) (lf 9371909876321398472788) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 14228717765) (lf 111060607123476) (lf 14228717765) (lf 14228717765)) (node (lf 17114685615) (lf 9224173760060007530518) (lf 17114685615) (lf 17114685615)) (lf 3375485)) (node (node (lf 12684992683) (lf 1157540562351046668) (lf 12684992683) (lf 12684992683)) (node (lf 1827023) (lf 134156257230956) (lf 1827023) (lf 1827023)) (node (lf 1144050111280234678) (lf 9002956957358282653738) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7600770210677578252312))) (node (node (node (lf 17043571204107) (lf 8855355976573503766558) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258023) (lf 1125991177113255974) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 9224047654872394416142) (lf 14564384969) (lf 14564384969)) (lf 3449251)) (node (node (lf 118209782145171) (lf 9372080995515052818484) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 1126015366369067090) (lf 16980091061) (lf 16980091061)) (node (lf 2105553) (lf 9076563777573532024852) (lf 2105553) (lf 2105553)) (lf 3195211)) (node (node (lf 1319057) (lf 9298276037806919712880) (lf 1319057) (lf 1319057)) (node (lf 1486237360156401674) (lf 135249997512726) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846332147) (lf 7231889380094826070054) (lf 16846332147) (lf 16846332147)) (lf 9371630615761105649680)) (node (node (lf 11879702695) (lf 882794047180668942) (lf 11879702695) (lf 11879702695)) (node (lf 50033618231379) (lf 6124985642184786214924) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 945853785262669874) (lf 69827377979451) (lf 69827377979451)) (lf 9297978751853001097240)))) (node (node (node (node (lf 1006739467) (lf 6346391615862070296604) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 1157522970701611028) (lf 11879686313) (lf 11879686313)) (node (lf 64327135043605) (lf 7453250294686092181516) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084845) (lf 9076861041537218084932) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035389090458612408332) (lf 9372026945722454507560) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 3825655833) (lf 882803394304573490) (lf 3825655833) (lf 3825655833)) (node (lf 6241869901) (lf 9002812826777043746830) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 14698373277) (lf 9150566947541339553850) (lf 14698373277) (lf 14698373277)) (node (lf 9371806279240076607646) (lf 93467883945996) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2056427) (lf 945837292588253204) (lf 2056427) (lf 2056427)) (lf 3473761)) (node (node (lf 101166882300070) (lf 11946696754) (lf 101166882300070) (lf 101166882300070)) (node (lf 114912724082885) (lf 137450362978346) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905641074869) (lf 7748542329347709157414) (lf 136905641074869) (lf 136905641074869)) (lf 7600878292670588829712))) (node (node (node (lf 1155085) (lf 9371846795140289593372) (lf 1155085) (lf 1155085)) (node (lf 1089971177462849682) (lf 1157518572789252118) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9002984002601856041108) (lf 9002920912068589207564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 115457138711704186634616894) (lf 1108000964973756498) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29139004497941) (lf 9371900847131911159852) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 945863684692525124) (lf 33539064487979) (lf 33539064487979)) (node (lf 8523604059) (lf 1098956382189453326) (lf 8523604059) (lf 8523604059)) (lf 3326251)) (node (node (lf 10537312397) (lf 8855419052257054507084) (lf 10537312397) (lf 10537312397)) (node (lf 2105505) (lf 111060204470286) (lf 2105505) (lf 2105505)) (node (lf 139104396091597) (lf 9224119716864478986262) (lf 139104396091597) (lf 139104396091597)) (lf 3277175)) (node (node (lf 1053944579064430763) (lf 725157614727577612) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707854109071898083468) (lf 134153975529546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826975031351) (lf 7453367404769078444074) (lf 69826975031351) (lf 69826975031351)) (lf 9372080975723843518480))) (node (node (node (lf 112711552835723) (lf 6715425577628246376478) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443187381) (lf 1157532867514368038) (lf 16443187381) (lf 16443187381)) (node (lf 16577716439) (lf 6272559595874242691086) (lf 16577716439) (lf 16577716439)) (lf 2105593)) (node (node (lf 30238650343447) (lf 9371846808334429126708) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845856939) (lf 1107996569813041226) (lf 16845856939) (lf 16845856939)) (node (lf 1827037) (lf 747678908983590932) (lf 1827037) (lf 1827037)) (lf 3473729)) (node (node (lf 10671546511) (lf 9372081013107238862932) (lf 10671546511) (lf 10671546511)) (node (lf 1753288) (lf 134150351650836) (lf 1753288) (lf 1753288)) (node (lf 139654084772014) (lf 9224254824853300346902) (lf 139654084772014) (lf 139654084772014)) (lf 3359103)) (node (node (lf 11879686285) (lf 141296640262156) (lf 11879686285) (lf 11879686285)) (node (lf 7583965261) (lf 137455463252086) (lf 7583965261) (lf 7583965261)) (node (lf 66528305946681) (lf 1125993373519118378) (lf 66528305946681) (lf 66528305946681)) (lf 9371702677753190219800))) (node (node (node (lf 43433863553039) (lf 9371900839435329765406) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107957927) (lf 882798996258062378) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 7748380186566983991310) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 963870386017198226) (lf 9150503894947532996662) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341815) (lf 141303619682408) (lf 4228341815) (lf 4228341815)) (node (lf 1982698) (lf 801722104512135188) (lf 1982698) (lf 1982698)) (lf 3342667)) (node (node (lf 1474728) (lf 141301337702433) (lf 1474728) (lf 1474728)) (node (lf 129207314784459) (lf 107763280150566) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880275) (lf 9076563787469136674854) (lf 16577880275) (lf 16577880275)) (lf 7600761199080276983824)) (node (node (lf 12819226795) (lf 945844441963970574) (lf 12819226795) (lf 12819226795)) (node (lf 185823505596499) (lf 666609717644263436) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702428837122097210) (lf 1098976173398753330) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9150503878454858579992))))) (node (node (node (node (node (lf 90119) (lf 9150548914451132366872) (lf 90119) (lf 90119)) (node (lf 7010555477762724118670) (lf 1098966829294845966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 133605361377491) (lf 7453160222693544607756) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067032763) (lf 909834883848290372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 113810124972175) (lf 9372026940224896368670) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617327796375) (lf 1157540564364312618) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 7231889366900686536718) (lf 51133398278219) (lf 51133398278219)) (lf 3440913)) (node (node (lf 10330573028833030774804) (lf 9298140897932261146678) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228243487) (lf 1157559260491448428) (lf 4228243487) (lf 4228243487)) (node (lf 7584161865) (lf 7453367392674450538516) (lf 7584161865) (lf 7584161865)) (lf 3227987)) (node (node (lf 3154436103) (lf 17248124940) (lf 3154436103) (lf 3154436103)) (node (lf 1053962173263995018) (lf 134151559610406) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9224480056519836713138) (lf 801732000116785190) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7526983229984559317008))) (node (node (node (lf 5033517067) (lf 8043492070646436053020) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 1157540562887917588) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 801717706465624076) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792886373586534460) (lf 9002956974950468698186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10134659219) (lf 9371756731943835041836) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 97867340251186) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 9076680867865308987406) (lf 8389369885) (lf 8389369885)) (lf 3408159)) (node (node (lf 14698373259) (lf 9298276008120105762874) (lf 14698373259) (lf 14698373259)) (node (lf 1564833) (lf 9396092940) (lf 1564833) (lf 1564833)) (node (lf 15772246187) (lf 1125981278891212820) (lf 15772246187) (lf 15772246187)) (lf 3244397)) (node (node (lf 1342097980676988938) (lf 17248698450) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 130306155323589) (lf 135251876560946) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135041812513849524) (lf 9076743931454231822374) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7600977371862391160848))) (node (node (node (lf 42333143965709) (lf 9371900838335818137628) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 88520753217558) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426915254295) (lf 9002956940865608237068) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114816703) (lf 1099008059235991656) (lf 17114816703) (lf 17114816703))) (node (node (lf 117110136283283) (lf 9371927868729675431980) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399648939) (lf 1098986072023400516) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967070935) (lf 6124994653782087483412) (lf 14967070935) (lf 14967070935)) (lf 3277107)) (node (node (lf 103914386137229) (lf 9298239989218691383372) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463857270853) (lf 135249460641806) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1080994218401956012) (lf 9224137731262988501014) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506553)) (node (node (lf 26941055131661) (lf 765700456734605324) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 134154512400466) (lf 14027448523) (lf 14027448523)) (node (lf 140204310421719) (lf 9224254835848416624682) (lf 140204310421719) (lf 140204310421719)) (lf 7895909108658213191704))) (node (node (node (lf 774704907479523466) (lf 8043600158137004769310) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 91270270484518) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 9002677718788222386190) (lf 5973401685) (lf 5973401685)) (lf 3260675)) (node (node (lf 47832447049751) (lf 9371909858729212428340) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 141301337882706) (lf 8389107757) (lf 8389107757)) (node (lf 1810649) (lf 6567806583544469602324) (lf 1810649) (lf 1810649)) (lf 3195205)) (node (node (lf 270367) (lf 9372081014206750490710) (lf 270367) (lf 270367)) (node (lf 14564270277) (lf 97866601611286) (lf 14564270277) (lf 14564270277)) (node (lf 62129722499121) (lf 945838392099880982) (lf 62129722499121) (lf 62129722499121)) (lf 3506559)) (node (node (lf 8707709976289488486540) (lf 1125988426924900364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948559) (lf 7453124193896525578252) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554745) (lf 882803390479368242) (lf 136905775554745) (lf 136905775554745)) (lf 8043564126041450856472)))) (node (node (node (node (lf 1409392645) (lf 9150566928849641881624) (lf 1409392645) (lf 1409392645)) (node (lf 3288670225) (lf 1157562552718147598) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954113170) (lf 7231871351402665394188) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 138004481663163) (lf 8707809066472044118084) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 927828394321764490) (lf 9371783751342576058408) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322663) (lf 1157554858015686698) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844770185290) (lf 8707628892800135020558) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3326229)) (node (node (lf 10671595667) (lf 8043681238323460374586) (lf 10671595667) (lf 10671595667)) (node (lf 12819325087) (lf 1157562559563251828) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642281) (lf 9002893894868871446548) (lf 66528037642281) (lf 66528037642281)) (lf 3391829)) (node (node (lf 11678318759) (lf 9933168660) (lf 11678318759) (lf 11678318759)) (node (lf 59928551710789) (lf 107763548586026) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528305913909) (lf 7453367402570055188518) (lf 66528305913909) (lf 66528305913909)) (lf 6420241635954756255760))) (node (node (node (lf 13624254603) (lf 9371720694350722990108) (lf 13624254603) (lf 13624254603)) (node (lf 168229171806259) (lf 1157559254585868308) (lf 168229171806259) (lf 168229171806259)) (node (lf 134705007206597) (lf 7748515293456293724172) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067180221) (lf 1098989367538286666) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237139) (lf 7600977387255553949740) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 1098976176418750514) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 8707773007988211138574) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 981886983952629898) (lf 9371927884122838220872) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 1548449) (lf 137448349712396) (lf 1548449) (lf 1548449)) (node (lf 62129722466349) (lf 6272640665065582018582) (lf 62129722466349) (lf 62129722466349)) (lf 3506545)) (node (node (lf 96218878664843) (lf 17248911468) (lf 96218878664843) (lf 96218878664843)) (node (lf 121509793800333) (lf 129755526299716) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827109511255) (lf 9076861025044543668262) (lf 69827109511255) (lf 69827109511255)) (lf 8043744265628499492880))) (node (node (node (lf 42334217805837) (lf 9371927859933582409756) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 1107974029086474262) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856315822102) (lf 1107962482066784268) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2105473) (lf 1126034055449444456) (lf 2105473) (lf 2105473))) (node (node (lf 810733705035423890) (lf 9372080991117006307372) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16845873339) (lf 1126007669787672644) (lf 16845873339) (lf 16845873339)) (node (lf 14967038159) (lf 675621314945531924) (lf 14967038159) (lf 14967038159)) (lf 3424565)) (node (node (lf 52228882882575) (lf 9372081008709192351820) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 93468420816916) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114734767) (lf 801723204023762966) (lf 17114734767) (lf 17114734767)) (lf 3277179)) (node (node (lf 59926403964941) (lf 1157532865769537548) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695947) (lf 16375513192) (lf 1695947) (lf 1695947)) (node (lf 1144050661371822294) (lf 9076707904856236048426) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 6641539518842936737816))) (node (node (node (lf 918828892453707914) (lf 9371846796239801221150) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638307680279) (lf 1157559255793827878) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973286937) (lf 7453160223793056235534) (lf 5973286937) (lf 5973286937)) (lf 3326211)) (node (node (lf 118209782161559) (lf 9150666023434607001652) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091067) (lf 1157559258746617938) (lf 16980091067) (lf 16980091067)) (node (lf 1777873) (lf 765693307493105684) (lf 1777873) (lf 1777873)) (lf 3342661)) (node (node (lf 1319071) (lf 9298276025712291807322) (lf 1319071) (lf 1319071)) (node (lf 1486237360290627659) (lf 10067181590) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175177905) (lf 1125982378402840598) (lf 16175177905) (lf 16175177905)) (lf 7526956208386795044880)) (node (node (lf 25841409253391) (lf 747686058359308302) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399313) (lf 9076437672385918910476) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410180837560) (lf 8707773027779420438578) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7896026202248525037592)))) (node (node (node (node (lf 2617368583) (lf 9372026936926361485336) (lf 2617368583) (lf 2617368583)) (node (lf 11879702697) (lf 765700457271476244) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 9076545758776975998988) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298289549712696230074) (lf 1107993268392362052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187857) (lf 9298140890235679752232) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1157560355573907498) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119123) (lf 7453286324582622838798) (lf 16846119123) (lf 16846119123)) (lf 3473689)) (node (node (lf 14698127507) (lf 9298077849736501100602) (lf 14698127507) (lf 14698127507)) (node (lf 12819226783) (lf 81373255860236) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 9002920916466635718676) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 1333096279248805926) (lf 11141390374) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 59928551661581) (lf 129753781469226) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675407238955171892) (lf 9002893904764476096550) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7527055287578597376016))) (node (node (node (lf 1400971) (lf 7527091322972686172188) (lf 1400971) (lf 1400971)) (node (lf 133603213631667) (lf 747686058896179222) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 7748542315054057996300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 9224471026222716846154) (lf 2089087) (lf 2089087))) (node (node (lf 1728659) (lf 9298077842039919706156) (lf 1728659) (lf 1728659)) (node (lf 12416524441) (lf 1125997774183022642) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 9002956941965119864846) (lf 14832738461) (lf 14832738461)) (lf 3244331)) (node (node (lf 10478164998020239958036) (lf 9150539935839179931724) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105529) (lf 93468018163726) (lf 2105529) (lf 2105529)) (node (lf 1639371844329504812) (lf 8707610882799672016918) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3342709)) (node (node (lf 129204227498123) (lf 17248993398) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707800064226900869260) (lf 115462277578826) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528440148023) (lf 9002812842170206535722) (lf 66528440148023) (lf 66528440148023)) (lf 9150666003643397701648))) (node (node (node (lf 112709673787531) (lf 9372080982320913285148) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170901) (lf 801732003941990438) (lf 12148170901) (lf 12148170901)) (node (lf 16577650899) (lf 9224479999337111142412) (lf 16577650899) (lf 16577650899)) (lf 1056881)) (node (node (lf 954862087519273109) (lf 9298276001523035996206) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12550824107) (lf 1062960573539254346) (lf 12550824107) (lf 12550824107)) (node (lf 14966972575) (lf 7231871355800711905300) (lf 14966972575) (lf 14966972575)) (lf 3375425)) (node (node (lf 10551960982613844549654) (lf 9150666041026793046100) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 14228750533) (lf 115458653700116) (lf 14228750533) (lf 14228750533)) (node (lf 15772278959) (lf 7748515298953851863062) (lf 15772278959) (lf 15772278959)) (lf 3391869)) (node (node (lf 11611234445) (lf 76972793536524) (lf 11611234445) (lf 11611234445)) (node (lf 14966972559) (lf 135255768875116) (lf 14966972559) (lf 14966972559)) (node (lf 66528440393833) (lf 9076743933653255077930) (lf 66528440393833) (lf 66528440393833)) (lf 8043492068447412797464))) (node (node (node (lf 43431850270731) (lf 9150503881753393463326) (lf 43431850270731) (lf 43431850270731)) (node (lf 65424633258007) (lf 1157562554328760358) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885015) (lf 6272640660667535507470) (lf 16711885015) (lf 16711885015)) (lf 3482023)) (node (node (lf 118209782210711) (lf 8043618185729653817398) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1157562557281550418) (lf 12684992669) (lf 12684992669)) (node (lf 1712289) (lf 9224137730163476873236) (lf 1712289) (lf 1712289)) (lf 3244363)) (node (node (lf 12148121769) (lf 9372063014101892137072) (lf 12148121769) (lf 12148121769)) (node (lf 1486237360290619402) (lf 137449020801046) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16443662547) (lf 7453250308979743342630) (lf 16443662547) (lf 16443662547)) (lf 5829873768000938803216)) (node (node (lf 105015105904807) (lf 1157532865903755278) (lf 105015105904807) (lf 105015105904807)) (node (lf 1522266157846528083) (lf 6272559594774731063308) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727731871803) (lf 8707809056576439468082) (lf 68727731871803) (lf 68727731871803)) (lf 8043681219631762702360)))) (node (node (node (node (lf 2885787659) (lf 6715326497336932417564) (lf 2885787659) (lf 2885787659)) (node (lf 11879686289) (lf 882794047583322132) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 765688909446594572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732019261) (lf 9076897070334237114436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 792721505079378060) (lf 9372062974519473537064) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8120639543) (lf 909824992068845618) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 9076599803072016171022) (lf 8389369947) (lf 8389369947)) (lf 3440925)) (node (node (lf 12550660243) (lf 9298140900131284402234) (lf 12550660243) (lf 12550660243)) (node (lf 516153) (lf 97865930522636) (lf 516153) (lf 516153)) (node (lf 1925323) (lf 8707809040083765051412) (lf 1925323) (lf 1925323)) (lf 3490145)) (node (node (lf 1400875) (lf 17248436274) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 107764085456946) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104664330421) (lf 8707773021182350671910) (lf 139104664330421) (lf 139104664330421)) (lf 9150404794865009737744))) (node (node (node (lf 15944059559947) (lf 7600977378459460927516) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376486105234) (lf 1157522970835828758) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9003002017000365523092) (lf 9076707888363561631756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093889002893577273406) (lf 1126015363751673938) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 46731190542357) (lf 8043744281021662281772) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 107762944901188) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087583) (lf 1107963581578412046) (lf 6376087583) (lf 6376087583)) (lf 3391789)) (node (node (lf 12684861589) (lf 9150566957436944203852) (lf 12684861589) (lf 12684861589)) (node (lf 9445588753034933305504) (lf 115458251046926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132507057627309) (lf 6567806584643981230102) (lf 132507057627309) (lf 132507057627309)) (lf 3342711)) (node (node (lf 1053937981860438154) (lf 725160913262510092) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 135253487173706) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7748515309948968140842) (lf 7986667575) (lf 7986667575)) (lf 5829873772398985314328))) (node (node (node (lf 95118293082253) (lf 7822230222052832739358) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685058197) (lf 909818394999078950) (lf 12685058197) (lf 12685058197)) (node (lf 14967038103) (lf 6567707501054132387854) (lf 14967038103) (lf 14967038103)) (lf 2105585)) (node (node (lf 47830836387863) (lf 7822338320538517733428) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150620029098) (lf 1157560357721391178) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827033) (lf 8707610881700160389140) (lf 1827033) (lf 1827033)) (lf 3506497)) (node (node (lf 12819095695) (lf 9150666042126304673878) (lf 12819095695) (lf 12819095695)) (node (lf 1753294) (lf 135249863294996) (lf 1753294) (lf 1753294)) (node (lf 131957100495022) (lf 7748542320551616135190) (lf 131957100495022) (lf 131957100495022)) (lf 3383707)) (node (node (lf 15906250925) (lf 1062938032141598732) (lf 15906250925) (lf 15906250925)) (node (lf 5436416017) (lf 6124958620587021942796) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950812216) (lf 9076897056040585953322) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6641602569237720039448))) (node (node (node (lf 43432789794827) (lf 8043744273325080887326) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107957911) (lf 1157532867782803498) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368537) (lf 747675610448707598) (lf 14564368537) (lf 14564368537)) (lf 3178765)) (node (node (lf 963870386419851410) (lf 9150512902146787754038) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341807) (lf 135247849914401) (lf 4228341807) (lf 4228341807)) (node (lf 974953) (lf 8707664924895688933396) (lf 974953) (lf 974953)) (lf 3391821)) (node (node (lf 1474732) (lf 17247830049) (lf 1474732) (lf 1474732)) (node (lf 129207314800843) (lf 111061815083046) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 9224137740059081523238) (lf 16577880243) (lf 16577880243)) (lf 7895909104260166680592)) (node (node (lf 11745452175) (lf 88520216346638) (lf 11745452175) (lf 11745452175)) (node (lf 120410953392339) (lf 8707529812508821061644) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936633724986) (lf 1107983372787712050) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9371864807339775852568))))) (node (node (node (node (node (lf 141837671120900) (lf 9298122867041077215256) (lf 141837671120900) (lf 141837671120900)) (node (lf 3288719405) (lf 1157559254183215118) (lf 3288719405) (lf 3288719405)) (node (lf 981902380739747986) (lf 675616916899020812) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204578857179) (lf 9002920942854914785348) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 113811198713999) (lf 9372080983420424912926) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968418983) (lf 93469293740074) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232909905995) (lf 7453250295785603809294) (lf 52232909905995) (lf 52232909905995)) (lf 3457297)) (node (node (lf 7969822190145161576596) (lf 9150666024534118629430) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341855) (lf 1157560360003092588) (lf 8523341855) (lf 8523341855)) (node (lf 8121032777) (lf 7748515297854340235284) (lf 8121032777) (lf 8121032777)) (lf 3277139)) (node (node (lf 3691307015) (lf 10805690382) (lf 3691307015) (lf 3691307015)) (node (lf 1053962173398212746) (lf 135251071254566) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007157) (lf 8707664934791293583398) (lf 2007157) (lf 2007157)) (lf 7895918111459421437968))) (node (node (node (lf 9597722763) (lf 9371657643955939688476) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 88520618999828) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 8707664920497642422284) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245805) (lf 9076743951245441122378) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220755) (lf 7527109346167288709164) (lf 1220755) (lf 1220755)) (node (lf 12416639157) (lf 141299190399026) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 9224254820455253835790) (lf 14832853205) (lf 14832853205)) (lf 3490079)) (node (node (lf 837756402579685514) (lf 9372062984415078187066) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 2105535) (lf 129751768203276) (lf 2105535) (lf 2105535)) (node (lf 1941613) (lf 9003074038853966594068) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 1342104577746755594) (lf 1319016) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 114912724033677) (lf 111063828348996) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135043461982617780) (lf 9224317884044176670758) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8855355968876922372112))) (node (node (node (lf 42334217707533) (lf 8043744272225569259548) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 141297311350806) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232641470487) (lf 9076743917160580661260) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578693311) (lf 1108015258624950376) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 99516339658901) (lf 9150666019036560490540) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107379) (lf 1157559257807093828) (lf 12685107379) (lf 12685107379)) (node (lf 14967070927) (lf 6567716511551922028564) (lf 14967070927) (lf 14967070927)) (lf 3309875)) (node (node (lf 121508719730829) (lf 9372026965513663807564) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459208065542299652) (lf 137448483930126) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1135037413930401964) (lf 7231925400095752077334) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3187075)) (node (node (lf 59926672416811) (lf 1157518572118163468) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712335) (lf 135254024044626) (lf 1712335) (lf 1712335)) (node (lf 140204310421687) (lf 909820590197129258) (lf 140204310421687) (lf 140204310421687)) (lf 8043483061248158040088))) (node (node (node (lf 918820095555379338) (lf 9150404802561591132190) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772796951) (lf 141298385092646) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901719) (lf 9076464695083194810382) (lf 8120901719) (lf 8120901719)) (lf 3285391)) (node (node (lf 10256632915856673923078) (lf 9150566944242804670516) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107741) (lf 1062964971585765458) (lf 8389107741) (lf 8389107741)) (node (lf 1810641) (lf 7231889370199221420052) (lf 1810641) (lf 1810641)) (lf 3227973)) (node (node (lf 270365) (lf 9150666044325327929434) (lf 270365) (lf 270365)) (node (lf 118761216090308) (lf 107762206408726) (lf 118761216090308) (lf 118761216090308)) (node (lf 13577380161132188794928) (lf 9002956946363166375958) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 5756068777307456864272)) (node (node (lf 1433647) (lf 1157562552583929868) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 639588119879991308) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315284696) (lf 9076680887656518287410) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 6715425574329711493144)))) (node (node (node (node (lf 4630618117) (lf 9298140881439586730008) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 1157507577538592788) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 7453232280287582666764) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501134042) (lf 9076743947946906239044) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 927837190414786698) (lf 9371864816135868874792) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135801968320663) (lf 1098971778372239402) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070931) (lf 9076563774274997141518) (lf 14967070931) (lf 14967070931)) (lf 3211543)) (node (node (lf 12550660253) (lf 9298059835337991585850) (lf 12550660253) (lf 12550660253)) (node (lf 12819292335) (lf 1126035157578367094) (lf 12819292335) (lf 12819292335)) (node (lf 62129453998121) (lf 9076680871163843870740) (lf 62129453998121) (lf 62129453998121)) (lf 3424599)) (node (node (lf 12215189671) (lf 17248190484) (lf 12215189671) (lf 12215189671)) (node (lf 42336231399437) (lf 111062083518506) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329169461) (lf 7748515307749944885286) (lf 68727329169461) (lf 68727329169461)) (lf 7527046280379342618640))) (node (node (node (lf 1171595) (lf 7527055294175667142684) (lf 1171595) (lf 1171595)) (node (lf 102816619602099) (lf 1107974028952256532) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330671253) (lf 882782499758440460) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664395965) (lf 1107996566927245386) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013723795) (lf 8043699245025388494892) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 1157559256599134258) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 9002920913168100835342) (lf 16980353237) (lf 16980353237)) (lf 3457321)) (node (node (lf 981886983818330250) (lf 9372026963314640552008) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 2105533) (lf 81373390077966) (lf 2105533) (lf 2105533)) (node (lf 68726792233005) (lf 6567788570245471715350) (lf 68726792233005) (lf 68726792233005)) (lf 3178869)) (node (node (lf 129204361732267) (lf 16375881844) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 134153572876356) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827109511223) (lf 9224471006431507546150) (lf 69827109511223) (lf 69827109511223)) (lf 9371909838938003128336))) (node (node (node (lf 81000834017446539126980612) (lf 9150666010240467468316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950966136852) (lf 1157560354231730198) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564384979) (lf 1125976880844701708) (lf 14564384979) (lf 14564384979)) (node (lf 1056895) (lf 1126035154961088616) (lf 1056895) (lf 1056895))) (node (node (lf 954848893111279762) (lf 7896044228741662457902) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819325099) (lf 945866983227408458) (lf 12819325099) (lf 12819325099)) (node (lf 17114587351) (lf 9002686729286012026900) (lf 17114587351) (lf 17114587351)) (lf 3424567)) (node (node (lf 52231030431767) (lf 9372026966613175435342) (lf 52231030431767) (lf 52231030431767)) (node (lf 116561924391109) (lf 97866467393556) (lf 116561924391109) (lf 116561924391109)) (node (lf 16174932143) (lf 8707664925995200561174) (lf 16174932143) (lf 16174932143)) (lf 3309947)) (node (node (lf 11068532865974057410572) (lf 909815644810723340) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13893197967) (lf 16509747304) (lf 13893197967) (lf 13893197967)) (node (lf 1144050661371822262) (lf 945849387216158762) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6862900447727854010392))) (node (node (node (lf 918828892453732493) (lf 7600977379558972555294) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161715) (lf 1107976778603741222) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901657) (lf 675618016410648590) (lf 8120901657) (lf 8120901657)) (lf 3350935)) (node (node (lf 100615985488019) (lf 9372026952319524274228) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 1108000967859552338) (lf 12685058221) (lf 12685058221)) (node (lf 2105561) (lf 8707628896098669903892) (lf 2105561) (lf 2105561)) (lf 3539273)) (node (node (lf 1319069) (lf 9372063002007264231514) (lf 1319069) (lf 1319069)) (node (lf 12175256455500821782538) (lf 129752439291926) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1153054011597390000) (lf 9076861016248450646038) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 7895891089861657165840)) (node (node (lf 97318524510375) (lf 765700456868823054) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948497) (lf 9224011624975863758860) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 9002920932959310135346) (lf 2056315) (lf 2056315)) (lf 8043600154838469885976)))) (node (node (node (node (lf 2617434119) (lf 9372062965723380514840) (lf 2617434119) (lf 2617434119)) (node (lf 11879702673) (lf 1157518572655034388) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 6567806579146423091212) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372076526007534436538) (lf 1126007667170279492) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 44531361898509) (lf 9371927866530652176424) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 1125993376136511530) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16846119115) (lf 801718805977251854) (lf 16846119115) (lf 16846119115)) (lf 3490073)) (node (node (lf 12550643851) (lf 9371864826031473524794) (lf 12550643851) (lf 12550643851)) (node (lf 17114325167) (lf 82472767504396) (lf 17114325167) (lf 17114325167)) (node (lf 15906726091) (lf 9076707892761608142868) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 11879653543) (lf 11409825834) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 134151828045866) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664576181) (lf 9076680881059448520742) (lf 139104664576181) (lf 139104664576181)) (lf 7822230214356251344912))) (node (node (node (lf 1663115) (lf 7896026204447548293148) (lf 1663115) (lf 1663115)) (node (lf 133602945163411) (lf 1157516373765963798) (lf 133602945163411) (lf 133602945163411)) (node (lf 8117540287063797563540) (lf 909804097522712588) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093889002893577470046) (lf 1062964968028962898) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 14161436819) (lf 9371864818334892130348) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 1157562555134066738) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 9076743918260092289038) (lf 16980353181) (lf 16980353181)) (lf 3260715)) (node (node (lf 10478164998020239958028) (lf 9371900864724097204300) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 97866064740366) (lf 1450145) (lf 1450145)) (node (lf 1639378441399271468) (lf 9002758787979561713686) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3211639)) (node (node (lf 129205167055019) (lf 16778535034) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132620) (lf 13556842570) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 9076599818465178959914) (lf 8523800663) (lf 8523800663)) (lf 9372026932528314974224))) (node (node (node (lf 95118293049483) (lf 7527046288075924013086) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443154611) (lf 1157522971909570598) (lf 16443154611) (lf 16443154611)) (node (lf 14430134423) (lf 5534689832924518449166) (lf 14430134423) (lf 14430134423)) (lf 2105599)) (node (node (lf 1237015) (lf 7896026217641687826484) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1098989370558283850) (lf 138001260109995) (lf 138001260109995)) (node (lf 17114587295) (lf 7453232284685629177876) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 10551960982613844549646) (lf 9372026969911710318676) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14430101705) (lf 9932963860) (lf 14430101705) (lf 14430101705)) (node (lf 17114456239) (lf 9002893895968383074326) (lf 17114456239) (lf 17114456239)) (lf 3416479)) (node (node (lf 15906218155) (lf 88520082128908) (lf 15906218155) (lf 15906218155)) (node (lf 1695887) (lf 135256305746036) (lf 1695887) (lf 1695887)) (node (lf 66528440393817) (lf 1062942977796407338) (lf 66528440393817) (lf 66528440393817)) (lf 9297870665461944008728))) (node (node (node (lf 25840603766799) (lf 9371864810638310735902) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 801734202965245994) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 6567788565847425204238) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 819742003801809042) (lf 9297996782744185028662) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091053) (lf 141303082745960) (lf 16980091053) (lf 16980091053)) (node (lf 9445732885817342951584) (lf 7231925398996240449556) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260747)) (node (node (lf 12081004712) (lf 9372081028500401651824) (lf 12081004712) (lf 12081004712)) (node (lf 120410416455883) (lf 93469628776486) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 7748398214159633039398) (lf 16443662515) (lf 16443662515)) (lf 6420169578360718196752)) (node (node (lf 96218744414351) (lf 909815644944941070) (lf 96218744414351) (lf 96218744414351)) (node (lf 185823237144659) (lf 7453151215494289850380) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243499579) (lf 9076743938051301589042) (lf 69827243499579) (lf 69827243499579)) (lf 9371846792941266337816)))) (node (node (node (node (lf 5033271307) (lf 7526983236581629083676) (lf 5033271307) (lf 5033271307)) (node (lf 11879653521) (lf 909815645347594260) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 8707628891700623392780) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329366109) (lf 9224471022924181962820) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7674638256168252850316) (lf 9372080988917983051816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 1157536166854606898) (lf 8120639541) (lf 8120639541)) (node (lf 6241820749) (lf 9224173755661961019406) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 14698143891) (lf 9150666026733141884986) (lf 14698143891) (lf 14698143891)) (node (lf 96718788214909369626001440) (lf 107761535320076) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925291) (lf 1062930883168501780) (lf 1925291) (lf 1925291)) (lf 3514795)) (node (node (lf 32438747504683) (lf 13154656324) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871749) (lf 115460666966066) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135043461982863572) (lf 945847188192903206) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7527109330774125920272))) (node (node (node (lf 15944059559941) (lf 7822338307344378200092) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376620322962) (lf 1157532866440626198) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9003002018649834291348) (lf 9224281840953506480140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093889002893308837950) (lf 9003074072938827055186) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 46732801155093) (lf 9371909854331165917228) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450035) (lf 141300398358596) (lf 67624193450035) (lf 67624193450035)) (node (lf 8523604055) (lf 1125977980356329486) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 14832345237) (lf 9298140910026889052236) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 9530310670) (lf 1613893) (lf 1613893)) (node (lf 139104127393965) (lf 7453250300183650320406) (lf 139104127393965) (lf 139104127393965)) (lf 3408249)) (node (node (lf 1053944578930204810) (lf 1157507577001721868) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535523139599) (lf 137452510462026) (lf 44535523139599) (lf 44535523139599)) (node (lf 13798732086666477617206) (lf 882798992432857130) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 6346382606463792283672))) (node (node (node (lf 112710479126669) (lf 7896017198347805163550) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443220149) (lf 1157536166049300518) (lf 16443220149) (lf 16443220149)) (node (lf 16577650839) (lf 7453151216593801478158) (lf 16577650839) (lf 16577650839)) (lf 3162371)) (node (node (lf 30238247673863) (lf 9371864822732938641460) (lf 30238247673863) (lf 30238247673863)) (node (lf 4094124085) (lf 1126010968322555978) (lf 4094124085) (lf 4094124085)) (node (lf 1827025) (lf 9002758786880050085908) (lf 1827025) (lf 1827025)) (lf 3522881)) (node (node (lf 14966579343) (lf 9372026971011221946454) (lf 14966579343) (lf 14966579343)) (node (lf 1646665) (lf 137448886583316) (lf 1646665) (lf 1646665)) (node (lf 139654084542638) (lf 909809595080851478) (lf 139654084542638) (lf 139654084542638)) (lf 3408255)) (node (node (lf 12684992653) (lf 1157554856002420748) (lf 12684992653) (lf 12684992653)) (node (lf 7583965201) (lf 6272532573176966791180) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445145505848) (lf 9224471008630530801706) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7527046284777389129752))) (node (node (node (lf 43433863536647) (lf 9150548917749667250206) (lf 43433863536647) (lf 43433863536647)) (node (lf 101717107859607) (lf 909820594022334506) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 8707610878401625505806) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 1253401) (lf 8043744286519220420662) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 135250735710312) (lf 4228341791) (lf 4228341791)) (node (lf 860199) (lf 9002812830075578630164) (lf 860199) (lf 860199)) (lf 3490125)) (node (node (lf 1368103) (lf 141303753916449) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 115459861659686) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 7231925408891845099558) (lf 16846315731) (lf 16846315731)) (lf 9371648630159615164432)) (node (node (lf 105015105872015) (lf 141296774479886) (lf 105015105872015) (lf 105015105872015)) (node (lf 133605092925651) (lf 9002677717688710758412) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204713140467) (lf 1125997771565629490) (lf 140204713140467) (lf 140204713140467)) (lf 8043708241229526974488))))) (node (node (node (node (node (lf 1204363) (lf 9371909843336049639448) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 1107974028549603342) (lf 7583703087) (lf 7583703087)) (node (lf 1089988771796639890) (lf 9224047653772882788364) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204578857147) (lf 9076707919149887209540) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 113811198828687) (lf 8043618178033072422952) (lf 113811198828687) (lf 113811198828687)) (node (lf 135801968418967) (lf 141298653528106) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626341195859) (lf 7748398200965493506062) (lf 67626341195859) (lf 67626341195859)) (lf 3522833)) (node (node (lf 972878685320454294) (lf 9372026953419035902006) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325111) (lf 1157562559026380908) (lf 12819325111) (lf 12819325111)) (node (lf 7047028777) (lf 882786897804951572) (lf 7047028777) (lf 7047028777)) (lf 3293523)) (node (node (lf 10846928735012546469894) (lf 9932382228) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679437) (lf 137450094542886) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 9076599816266155704358) (lf 68727597867093) (lf 68727597867093)) (lf 8043492064049366286352))) (node (node (node (lf 1155211) (lf 9371702679952213475356) (lf 1155211) (lf 1155211)) (node (lf 168228903354419) (lf 141297177133076) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704738771141) (lf 9076599801972504543244) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067245757) (lf 9224317903835385970762) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013707411) (lf 8043618180232095678508) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 1062947379399721010) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 7748542316153569624078) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 981871590655541386) (lf 9371909869724328706120) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1548473) (lf 134149814779916) (lf 1548473) (lf 1548473)) (node (lf 68727060930637) (lf 9076897043945958047764) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 1342104577880973322) (lf 2105448) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 130306155323533) (lf 115461874925636) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 1062940778773151782) (lf 2023543) (lf 2023543)) (lf 9371864802941729341456))) (node (node (node (lf 42333143932933) (lf 9371909845535072895004) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325524299797) (lf 1157554856673509398) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003799) (lf 9224317869750525509644) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783935) (lf 1126029657402867816) (lf 17114783935) (lf 17114783935))) (node (node (lf 117110136316053) (lf 9372026947921477763116) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107371) (lf 1107993271278157892) (lf 12685107371) (lf 12685107371)) (node (lf 17114587355) (lf 7231799298206673846292) (lf 17114587355) (lf 17114587355)) (lf 3326259)) (node (node (lf 8117414157133615890572) (lf 9298276018015710412876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459212463588810756) (lf 82473304375316) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1135039063399170220) (lf 7453286328980669349910) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3219847)) (node (node (lf 33538124898317) (lf 801729253753634828) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448463) (lf 137453047332946) (lf 14027448463) (lf 14027448463)) (node (lf 135805995245751) (lf 8707773023381373927466) (lf 135805995245751) (lf 135805995245751)) (lf 9371648634557661675544))) (node (node (node (lf 918828891648401546) (lf 9297978755151535980574) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508531) (lf 1157554857747251238) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901717) (lf 9224038647673139658766) (lf 8120901717) (lf 8120901717)) (lf 3293443)) (node (node (lf 100615985504407) (lf 9298140896832749518900) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 1157554860700041298) (lf 12685107381) (lf 12685107381)) (node (lf 2105565) (lf 7453250299084138692628) (lf 2105565) (lf 2105565)) (lf 3260741)) (node (node (lf 270361) (lf 9298239996915272777818) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 111060741341206) (lf 1663051) (lf 1663051)) (node (lf 13577380161131920359472) (lf 1062931982680129558) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 5829855753602429288464)) (node (node (lf 26941189349415) (lf 725160913396727822) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432081) (lf 8707502790911056789516) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315284664) (lf 7748542335944778924082) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 7896017195049270280216)))) (node (node (node (node (lf 4630683653) (lf 9371927857734559154200) (lf 4630683653) (lf 4630683653)) (node (lf 7583703057) (lf 747686058761961492) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 747674510937079820) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372081034555501134010) (lf 1062957271447568452) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 927837191354318991) (lf 9371900844932887904296) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7010591510958326464662) (lf 1157559256062263338) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16846151899) (lf 9224137726864941989902) (lf 16846151899) (lf 16846151899)) (lf 3408153)) (node (node (lf 14698143901) (lf 9371846811632964010042) (lf 14698143901) (lf 14698143901)) (node (lf 12819292319) (lf 1157562559697469558) (lf 12819292319) (lf 12819292319)) (node (lf 66527500509225) (lf 9224254823753788719124) (lf 66527500509225) (lf 66527500509225)) (lf 3490135)) (node (node (lf 12215238823) (lf 10805755926) (lf 12215238823) (lf 12215238823)) (node (lf 59929625469003) (lf 115460130095146) (lf 59929625469003) (lf 59929625469003)) (node (lf 1675407239156768852) (lf 882796793409601574) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7600833256674315042832))) (node (node (node (lf 11476787339) (lf 7600842270470639566876) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 1157560354097512468) (lf 100617462112403) (lf 100617462112403)) (node (lf 134705007206549) (lf 9002893890470824935436) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345000124) (lf 1126010965705162826) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 8855355984270085161004) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1107983375673507890) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 9076707889463073259534) (lf 14832803997) (lf 14832803997)) (lf 3162411)) (node (node (lf 981886983952547978) (lf 9372081006510169096264) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1515697) (lf 82472901722126) (lf 1515697) (lf 1515697)) (node (lf 1639378441600868428) (lf 7748380190965030502422) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3277173)) (node (node (lf 102815948431499) (lf 17248977012) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132676) (lf 135253084520516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 7453286339975785627690) (lf 8121147479) (lf 8121147479)) (lf 9150566924451595370512))) (node (node (node (lf 81000834017453136196747268) (lf 9372026939125384740892) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622771) (lf 1157562553255018518) (lf 12416622771) (lf 12416622771)) (node (lf 16577667287) (lf 9076897039547911536652) (lf 16577667287) (lf 16577667287)) (node (lf 1056893) (lf 9224480056511715786868) (lf 1056893) (lf 1056893))) (node (node (lf 954862087250813074) (lf 9150666020136072118318) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001528610987) (lf 1157540566511796298) (lf 138001528610987) (lf 138001528610987)) (node (lf 14967038111) (lf 6272640663966070390804) (lf 14967038111) (lf 14967038111)) (lf 3506491)) (node (node (lf 10551816850933027094542) (lf 9372081009808703979598) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 13691846853) (lf 107762072190996) (lf 13691846853) (lf 13691846853)) (node (lf 17114685647) (lf 9076599807470062682134) (lf 17114685647) (lf 17114685647)) (lf 3342715)) (node (node (lf 11879686315) (lf 945844441829752844) (lf 11879686315) (lf 11879686315)) (node (lf 13893197967) (lf 16778215528) (lf 13893197967) (lf 13893197967)) (node (lf 1144050661371592886) (lf 8707809052178392956970) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7526983234382605828120))) (node (node (node (lf 1171471) (lf 7896125284738862252062) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 1157560355305472038) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 9076473702282449567758) (lf 14564384981) (lf 14564384981)) (lf 3416479)) (node (node (lf 118208171532435) (lf 9372062981116543303732) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 1157560358258262098) (lf 12685058205) (lf 12685058205)) (node (lf 1777825) (lf 9002776801278559600660) (lf 1777825) (lf 1777825)) (lf 3162443)) (node (node (lf 1319065) (lf 9372081016405773746266) (lf 1319065) (lf 1319065)) (node (lf 1486230763086635018) (lf 134150485868566) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577896691) (lf 9224470997635414523926) (lf 16577896691) (lf 16577896691)) (lf 8043465042451602014224)) (node (node (lf 11879702699) (lf 801729253887852558) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 5534689831825006821388) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 9076707909254282559538) (lf 69827377979483) (lf 69827377979483)) (lf 9150404799263056248856)))) (node (node (node (node (lf 1138699) (lf 9372080980121890029592) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 801729254290505748) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 7231889365801174908940) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 9003074065242245660740) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072140) (lf 9150666016837537234984) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 1157562554597195818) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675210) (lf 8707664921597154050062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375389)) (node (node (lf 14698127499) (lf 8855419042361449857082) (lf 14698127499) (lf 14698127499)) (node (lf 17114325151) (lf 91268860657676) (lf 17114325151) (lf 17114325151)) (node (lf 15906726059) (lf 9224281845351552991252) (lf 15906726059) (lf 15906726059)) (lf 3440993)) (node (node (lf 12416524455) (lf 17248370730) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 135251339690026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 134706483601589) (lf 9224254833649393369126) (lf 134706483601589) (lf 134706483601589)) (lf 7527091316375616405520))) (node (node (node (lf 13624500363) (lf 7527109337371195686940) (lf 13624500363) (lf 13624500363)) (node (lf 837769598330101906) (lf 765700457405693974) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9003002018649834406036) (lf 8707773006888699510796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093889002893577470014) (lf 1098993765584797778) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1220629) (lf 9371873825534146887724) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 909834887673495620) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 1062927584633618446) (lf 6376087631) (lf 6376087631)) (lf 3309867)) (node (node (lf 85837127663781805736230924) (lf 9150548943038434689100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 107761669537806) (lf 2105521) (lf 2105521)) (node (lf 130307900154029) (lf 9076545764274534137878) (lf 130307900154029) (lf 130307900154029)) (lf 3252619)) (node (node (lf 837765199746654346) (lf 17249026170) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854107422429315212) (lf 129755928952906) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 9224173771055123808298) (lf 8523800631) (lf 8523800631)) (lf 9372062961325334003728))) (node (node (node (lf 112710479093899) (lf 9371720695450234617886) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622741) (lf 882796797234806822) (lf 12416622741) (lf 12416622741)) (node (lf 135804116164759) (lf 6124985643284297842702) (lf 135804116164759) (lf 135804116164759)) (lf 2105597)) (node (node (lf 17044108140551) (lf 7822257255745224917044) (lf 17044108140551) (lf 17044108140551)) (node (lf 16845856947) (lf 1157559258209747018) (lf 16845856947) (lf 16845856947)) (node (lf 106390194915959185433296928) (lf 7748380189865518874644) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440961)) (node (node (lf 86441664369572614550765582) (lf 9372062998708729348180) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1687752) (lf 129752305074196) (lf 1687752) (lf 1687752)) (node (lf 139654084772046) (lf 9076680872263355498518) (lf 139654084772046) (lf 139654084772046)) (lf 3506557)) (node (node (lf 130303739125901) (lf 76974471839756) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465229) (lf 137455329034356) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393785) (lf 1107978974741200938) (lf 66528440393785) (lf 66528440393785)) (lf 9371657641756916432920))) (node (node (node (lf 43432789811215) (lf 7896134291938117009438) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 1157522972178006058) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 7453232281387094294542) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 963857191877664914) (lf 7896125297933001785398) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091037) (lf 134148204068897) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 7453286327881157722132) (lf 1990891) (lf 1990891)) (lf 3293515)) (node (node (lf 1409192) (lf 9372081032898448162936) (lf 1409192) (lf 1409192)) (node (lf 129206509478091) (lf 97867675353126) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846348531) (lf 765703203097755686) (lf 16846348531) (lf 16846348531)) (lf 6715317483540607893520)) (node (node (lf 11745452199) (lf 1157536164438687758) (lf 11745452199) (lf 11745452199)) (node (lf 185823505580115) (lf 7748299120674179547148) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702429936701104186) (lf 1062947375842918450) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 7822338305145354944536)))) (node (node (node (node (lf 2885804043) (lf 7600770212876601507868) (lf 2885804043) (lf 2885804043)) (node (lf 16174686377) (lf 1157536164841340948) (lf 16174686377) (lf 16174686377)) (node (lf 121510330785941) (lf 9076563773175485513740) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366077) (lf 9224480030123436720196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 936845490254913678) (lf 7527055302971760164908) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825541145) (lf 945853789087875122) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 7453367389375915655182) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 14698143883) (lf 9298239979323086733370) (lf 14698143883) (lf 14698143883)) (node (lf 1564861) (lf 111060070252556) (lf 1564861) (lf 1564861)) (node (lf 16846250187) (lf 1098959680724336660) (lf 16846250187) (lf 16846250187)) (lf 3539297)) (node (node (lf 32438747488267) (lf 13557309514) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713566560397) (lf 11946229810) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135043461982863540) (lf 8707809049979369701414) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7896044212248988041232))) (node (node (node (lf 42332338626565) (lf 9150503880653881835548) (lf 42332338626565) (lf 42332338626565)) (node (lf 1482805) (lf 909815645481811990) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 945832894541742092) (lf 1761367) (lf 1761367)) (node (lf 17114816759) (lf 9224435001823744327762) (lf 17114816759) (lf 17114816759))) (node (node (lf 10182981059645284720644) (lf 8855419034664868462636) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 67623924949035) (lf 1062957275004371012) (lf 67623924949035) (lf 67623924949035)) (node (lf 6376054815) (lf 9224470993237368012814) (lf 6376054815) (lf 6376054815)) (lf 3162419)) (node (node (lf 12684861581) (lf 9371927886321861476428) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 129751902421006) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135039063399416012) (lf 765694407004733462) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3424633)) (node (node (lf 1053944579064422538) (lf 747686058225090572) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 52232104534031) (lf 14093713490) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905775538391) (lf 9002893906963499352106) (lf 136905775538391) (lf 136905775538391)) (lf 6715317487938654404632))) (node (node (node (lf 112711552868493) (lf 7527091324072197799966) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443154581) (lf 945847192018108454) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571222) (lf 7748299121773691174926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 47832447000599) (lf 9298113875234985246772) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107765) (lf 1157562556744679498) (lf 8389107765) (lf 8389107765)) (node (lf 2105567) (lf 9076545763175022510100) (lf 2105567) (lf 2105567)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 9298276023513268551766) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101532535098593321028) (lf 91269531746326) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 139653681889454) (lf 9002920917566147346454) (lf 139653681889454) (lf 139653681889454)) (lf 3441023)) (node (node (lf 15906349229) (lf 1107974028415385612) (lf 15906349229) (lf 15906349229)) (node (lf 14027448525) (lf 6567680478356856487948) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955257345633878072) (lf 9224480015829785559082) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9371720692151699734552))) (node (node (node (lf 43433863667727) (lf 9298122870339612098590) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 1157536166317735978) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 9076545759876487626766) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 84628054252200188107210772) (lf 9150548930943806783542) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 141303753916520) (lf 4228309023) (lf 4228309023)) (node (lf 974887) (lf 9076599806370551054356) (lf 974887) (lf 974887)) (lf 3457359)) (node (node (lf 30239724199943) (lf 141304022384673) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982156300426) (lf 11140923430) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846315699) (lf 7453286337776762372134) (lf 16846315699) (lf 16846315699)) (lf 6346391609265000529936)) (node (node (lf 12819226791) (lf 1062938032275816462) (lf 12819226791) (lf 12819226791)) (node (lf 118211795902611) (lf 9076464693983683182604) (lf 118211795902611) (lf 118211795902611)) (node (lf 139105067229403) (lf 9076861031641613434930) (lf 139105067229403) (lf 139105067229403)) (lf 9371900836136794882072))))))
set_option maxRecDepth 524288 in
private def p25778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b3a02dc61b1e52195432b894b0cb6251402d88b50a5226aa049c61b01263bac32a81690c3600e432c89490cae252c27683390666237416f829d021a1fec08480b7049a1b2c338869b02723cfc420410d8cb219544a4829d0cae252c16f865b128a083c0b4861b0c960ccc192846d160602e442080271eb619bc36487530496088c086831d0dae19c439f85db0b4e3c440048915015608941498712821b195432b894b0c963d8c43a810d021e245449f82bd093618827b1c65505fa3d8a7adc6590caa252414e865712960b7c32d8945041e05a432586d5063a3c44004891502160bf443a4b038cb219544a4846d053a195c4a582df0cb625141ee820f02d2186c01c864b09be0ce4192824d0d9219bc340868f0daa025c07f831d00de03540a4815f10e9186e79486590caa252432d8945066e0ccc196861b0a16223458181e30332394628e8e5096073d6c32a865b128a2af43d38f290cae252c2738339065a22d429489dd160601044208e91028d3d6e32a86591292196c4a2861b0a16223455e87a71e52195c4a584e706720cb42c4858711ba24d40b988b51eb621040648146957b13c419c833701411c16533829104e21c4a30dc32d1e520cdc32a865b128a195c4a58af50a5222d40f1861b15f2186458085211d5615dc57f84ff1ca2299232fc6c30e0a089c2d983f48c370cb479483370caa196c4a2865712962bd429488b503c6147427c85850caa195c4a58f2915ea276432c894909da139c19c8333065a15c42b98b011ece186c46e85a50cbe10c40a38a2710821b8605c81090ff5197e206829d15c6192c27684e7086a2af405b800d0692093437086c90cbe19bc380873d07ea11942ef4f678ae62b8c32a825f144e165c1a98935082a2af27b2c88d0a162be27b1cf1112293d8632d86590cae167c27b853e9ebf1a643aa868e8e4f19cc3934f5d88da3d0a7adc131038214a4020806d13b93d6632c86550b993d5e0f085409eab15ec2e64f53816600227a8c52915e93d3e27684f106c93d3605580089e9700ac0044f49806a00227a3c1730b493d16081868f0cde1a640994f4385ca128c2ef862312131cf4483c7550ea51c4e48389a68dd31c4c37449078caa1964484865b0a02241a7a0ca2f0ba6289a79fc4a3026d3cf65858a8f057e2ab279dc0b100113ce674d873c9e6f139c19c832d014a051a79ac03300113cce28c86109e6315fc16b80b104793cbe010836e9cc715d47314f2d857e39da795c02d025d3ca632d86570a2214fa793c3f91e4b001438287250cc53a7e32d86551d3d3c8e16b81249e431acc3814f1f89f62bd278ec45506b53c6e0598f19805a002278bc48907ed044608880089e2b0acc157817880cf009c0334eeb804e3baa37ec4d70dfa106a789c11300113c460888f0f822a0022786c4311e1702940674f0986a20ec2783c57109f13c1610881e29e070294780c027001104ae23b8436825304ac00381289dff117c1ad43e98cb60fa24e5c9c913960cea77ec34b09560ec277dc0a50011289651684fb144915b632d856c9df313147778ef7894a129c1a94ef5814a032a779c51d0ab13bc636a831c9ddf0f841b184f49ddb3ac423a847f06b13bae0b980669dd315bc2e64ee78af608ea772c51707693b8e01380629dc315dc2e54edf857e08aa76ec6770e3d3b6e0b5815f0eb7134c267835a8eb3062414746d386021b4a38dc6710e7d092617c82488dfb1c543aa870a8d7b19d438d84d6872f0b8c250852d039a0e5c35e871d0df91b4e14b85b9063a18f4369868d8eb61d6216ec7470d19092616e8297044a0c7412486c90eaa1b5276cc47d0bd10fa61f4856c9daf144c2a24ed58a26150a769c53709f13b460b78eb109da0cea767c137049a1a6c3a086ca9d9b15dc27c4ecb80b20022764c47707ca0d2c1b24ec78a2613e2508ca0f14220cea762ca7714ea0cea761c6430ab1095e12b8ec1832e05e275fc2b31d753af639286b49d7711ec7584eb984a6032a75bca13142a0cea75ac36f1cc339840d24eb382de11fc0834eb182de041a33fc67f0e8e1bc2757c3f706e23ab637987029d57148427c4ea98aee3a82753c51d09f13a9629183849d4715fc750c51909f10e5631f85d086d30da41ca4e9f8a32155a31ec64d0c793a7632784a3063a04dc36a8e9b8eaa1a6274cc6530ace0c7439387290db13a5e32786530a613a5638187498e6e1d22749c02903a6018a383c57b09f119a61fb87070b2619a439847218e8a1c82748c25f02f5115e2bc84569d1f399c1b946618cc20012746c02306e63a2e73081a68d73007c0f581a68cdb19b435c4e898d6e199e00286690ccd1aae33686aa9d0f1d1c33f46f38e6e1bca742c6e10e8a1afa741ce5d0e0139e632d86571cf13a062c485871cff08a473a83f69cfb1c4c3834e7b8e4a1c1273cc1d50a8139de1fc822b1ceb1c1c38986c49ce72c242098ac89ce309c473644578cb2195419983250b96173422b828e9cdf02f451541af801206bc0bd4e6d84de293233dc7450cf539ae39286c29cd30dc4733c0050de61cdc3304e6580460dc2731c6590cae09542cf4e5f9cbe0d12730c6b70def1c4c37b4e5f8dde39763a286e09cb7196432a84530b95396605a823c9caf02b40044e55804a0022359c7370d65394e295852d12cd1a9e3a386a69ca3196c32a81f70ab1) (q (ReplayFast.packedGroup 6 0x11b401c80c30012154c0288059129a1ed402d83d704163dda181c6570caa196c4ba8a491ee21874523420581463c020e6c6550cb603b4441824b0cb225cc3408813054611b40b3865712ea192c3fd80b702e6231c17181cd01aa028c07f80f50d22062433888d10dae0c0c102831c839b195432d8f7302e6231c3fd80ed11061a04409865712ea19644b981cd07b6255424f85871ee21aec7bc43db8cae195432d8975118e0b8c05b86811026059c01c80c301920024427809300a6128c09b834b0f6a1a6449682090eaa0f6a79cc333064a0a4c38980d9149229142e98a4c839b195432d88c70cae25d432c897309e213b42738333064a0d940e6858712aa0d641ab84331e72114c1494f7384be1fee32a865b01da220c340881306660cb413081730b0a231c0e686bb0e2603647af8ee90ff63da605580f49dd3196432a8ee88ff7195432c865b12e613b426f8a4d08be1fea7afc6590cae10842b9859c8d77195c32a865b12ea0b8c0768883049619644b9868110260a8c23681670c960ccc192818911a20c0c102831d0dae19c439f85db0b4e3dbc14941cd8cae195432d8975118e0b8c0768883049619644b9868110260a8c23681670072192c27884ed06660c941b2835706b23ce40c488d10606081418e86d50dae19bc33886bb0e7e07342ed86650b4e016c1498f6901e2002279cc6570caa196c4ba82e301da220c125865912e61a0440982a308da059c3258713031e036417f80850f6a0824077c31d02021b5c3a08690810b13c419c8337010a027a076c0271e76009c199832501de3ce414980ed00113ce601380090caa196c0138efb0b4e19644b9868110260a8c23681670072195c4ba864b021602cc427861b09460b942c281351e72176a077c0270caa196c34088130cb203bc2e6856f0af23bec30dc6570caa196c4ba865912e613b42738333065a098421b861a81df1c4c01380ef00110a5642784a301722ab47af80fe81df195432c865b12e613b426f82950b66257407780b308bd0a5632a865b0d02204c27684df015602cc526845f1ef5092e7b786550cb61a044098333065a26440138009014a092c14a8f598162098214ac65b0cb2195c32a84ed09be0ccc1928e63052a0a3c2ce871301be25741ff8f5908bd092e32d86590cae1954476824b052a167a125c6570caa196c4ba865912e61624058824a852b196c32a84ed09be0ccc192856f0ae60a5422f8f729ef7037c4ae4f7981b21c4a30dc9550c3623b2779c65b0caa3bca250c4a109ad3dde0b3810301321a443a086829eeb255406488ec9ee7257406f87129ee302dc32a86590cb625cc3408813054611b40b380390cae25d452480ff0b0e1624347895511da19bc0648699155a213a340c6811edf02ac7804f6d8cae195432d89750cb225cc2c3858912aa031c4764f6b84061562340c02700120ce419984ed014a04121edc3db02ca1a0404c4f69804e3a7627884e71d393d9e15185db02061d0c38e86949ecb14442a0450d8a1a269a7b1c65b0caa14442ab4f5b814a3c627a8c0eb1d613cfe1c38f28955b0b9409b424b955a29ac199832514920a3c1254f1f8cb6196432b859d09ee1502775c50b134d1a1605280cc8ce719cc3424ecf8c461d5c33a869f02653a7601a83b08e8f14442ac47358e8e1cd2737c25f0b4924d632f89349cdb196432b86550ade172c2e6859f087e098c11f8b0387ea39d41134aa9948e2aa4199832505262c14139871292f73c7c58246c989da137c22f86c90ced210632c865506660c9414782910ade11742e546c98cb6196432a88408ccb196c32b86550cca1b244ba494989123cb2382caa9160a0ccc1928704927f02843da493589e213b41b28f29126a24fc4a2c25f02f124fe19b8325065a0ccc76880a30332097c0bd800906b203ac0c781ab1e02078a49ac4f109da0d9432c865709be0cdc196825f02f616942cf8359084a15bc22f80a30012032c02a803303c5245640a85b3100d237632b86550cb225dc32d897509e213b445ac365111b24bc43ac509134d2106370852712e61fee2d9895c8dc3196432b865512ee16cc4b146c98a56232a332c65b0caa1992287c65b0cb219544b98899125a143c4d34677956239b453746658a4e14b4463465f88620d4a30dc5891cdd0af614685ce849709bc389420d8cee1a1a02dcf290caa19644a486571296196c4a2805b111a142c1068f511169083632c86551292196c4a2805b111a142c30d81d3041a398c1258aa5150e1954196832516020b6c15f89148497196432a89490cb6251402d888d0a1608341258f671d410836125861b03a6070411f86590caa252432d894500b62234285820d054200e4794865712960ccc19682bd0b0e24d45438af512f6186430f8b010d92146427c857f0aee15f41308aa515fe2b8c05b80c90cbe21043328e9d0d6a0aec0d046c98a32079432a865b0ab10af632c86551292196c4a2805b1ec9092e02d8178821f196432b84ed09ce167c2d285730869016e30d86550cb2252432b894b09da139c199832d00b616142c4858711ba24d40b98093019210dc130810d804e02d4004409389e20ce419b806d00d6009404f405b8c3600e432c86551292195c4a584f109da0ce419b833301261e9c04f802500b6210403584a305ca05cc46e829d021a02dc370410d82ca) (ReplayFast.packedGroup 6 0x4062cb8ed281db139c27883b507623d7c1968339010a051c2c286590cae195427684df06660c942d28f1f0b3a05cc2b885750212125c16d80ed020225dc4ab889b102a128c172846901760a7c102410186720ccc27681090202014432b86550c961ffc3ec881708ce0a842858f428203014432b86551dd62254447889d111617cc05d8a3081db014432c865510a23bac41340858cb2195c27884e7126a0ec42188e6e80a304044d7810d00a2195432d8085109e3cdc19684e70672051c32b8659026603b42d241338caa196c042884f065a0144273833904be051a086c32d00a2139c19c86550cb602144278147126a26bc080c32d00a2139c19c86550cb6021442781470cae25d432c89730b0e16247ba408580a2195432d84f106720cdc05087b5021a195432c865b12e60cdc278833900a202843da81330cae25d404285870b1225544768efd0a1e04044c14085935e13c4028813309ce0ec41da85250caa196432d8973066e0c941968333010a03547688813054611b432b897505ca128c32584ed09be16147af86230ea619bc39e85db0b4e117c4ae8209888e268a099c65b0caa04cc4b48035010a035402884f106720cdc199832d064a028476887b510263d24058811d1106036406d871312ba0a4c2e384f90a2a148c1bd837903c62534045805b0cca01dc5004133810a035432a865b09be0ce41928133096e12ec4a68883079a057a099c481006a04c432b86550cb625d41048921025a17cc0588132841300d41058f3b006a0cb419282db0a4608bc77d808501aa196c32a84ed06720ccc0828209102508be04280d50cb61954276833906660cb405b8105102602e405d88ed12aa09842cb84f882670d9c32b86550cb625d417284a302ca19644b9864b06660cb424587110cf21a5c3a881330c4202dc2c2858904c223b2105c48106ce021406a86570caa196c4ba82e50946059427684df06720ccc19285ed05ae147c245860d0e2215dc2be86790526117c34b871312ba04cc06f80b7020a204a104c6550cb2196c4b982a308da195c4ba82e5094608160b28f4482af0b94251862102a324242ed414f806e002207fc165026903ae29284f109ce0cdc1968033006a078c1da866500b502560168f4c810b196c32a80850cde02544aa84f1066e0ce402880a10f6a1a6427680ff01d60d941a5810d80b6010c4c140eb8caa196c19c833309da02dc0848813017223b4278833700a202843da850f01d604060b98041118d03fe32a865b0cae25d417284a302ca04ca04ac6550cb613c419b833900a202843da87530e161a6432b897505ca128c0b2865912e6192c273858708ce188c2928095155a106c021833d0772016a04ac65b0caa13b419c8333016e02ec04a40eb80a2260a04ac1091025021632a865b02ca19644b9868f010a204c23682a30201021632a865b010a23b42768339066602540828f6d04be292204ac0510caa196c2788339066e24fc32a86590cb625cc075895d08ca1c54351865712ea128c0b280510c9603fc18d829b0e26039c44184bf09ae055c04a898281ff1cf432a865b0cb225cc075895d08ca014432580ff1eda176c086898281ff0ce419984ed021103ae32a865b0daa195c4ba82e502ca19644b9864b01d203ac441871305360bfc18e86550cb6021447686a302ca01442788339066e03fc3da809d00de053a07fc65b0caa082c104889902e6231a076c43101fd021632a865b0cb225cc3478085102613b419c833301da02dc084410d8e2a1a8c32b86550cb625d4251816500a219644b9864b09e20ce419b85b30e26039c44184bf09ae05440378095013a1ed207fce9d001103b632a86590cb625cc14e865712ea162417284a302ca093436586710d3604ca042c29d02ca11b405c80fe80a3195c32a865b12ea19644b980390d02204c0b3846d054601444768085052a021432a865b01da220c340881302ce009c788810d001224843a8811305fa19e44b486a10976054a086c6570caa196c4ba865912e60144476858905be192c0138f11001224840898969093617cc31040858cae195432d89750cb225cc02888ed0b1203b4441868110260a8c23680390c960ccc19280d501b603644ae8713010a0a4c2d385c70bb61cf43378699021a213c0138139001202cc2cf861a821b059c25180b91559021632d86550d02204c076888301b6257406a824b09da137c0c9810d08bd01460288e6300a2195432d80ed11061a044098085004e0024056822f1ef22922042c051010a195432d865712ea19644b984ed09ce161c4aa810d086d07367a08a2a8327196432a82851ea9021612980518caa196c0e680ed11061a04409865912e60ccc196808504c208140bb80511e710216125865b0caa0734287818b031a0c0c44c80ed110619644b9868110260a8c23681670cae25d43258333064a161404282930b4e15bc2e585db0b3a0d5439f834b129a19c402d84c107ae1c5c2504085849605f432a86590cb625cc3408813054611b40b380d5010a1ed4105810103261a4c39486ac810b13c419c8337013e021472a80f106b50c0e0e68f4f0a1d0146125865b0caa06342d380b701da220c32c89730d02204c23681670cae25d432581e10606036c4ae85c709f201444aa85871ecd0146125865b0caa062c05b88990cb225cc34088130546))) (q (ReplayFast.packedGroup 6 0x269c28585d3113a26cc0cc845d0579025e02886550cae13c419b8339013e1ee41ee820f012e02dc32c897701fa3ddc4d385090a16237449780d31139081628b8e78835b00cc77d40978cae195419c84f1066e025c04f87b8812f06b404b898c839b021451586570caa19644bb84ed09ce0cdc199832d039a06640c9826111e2162c4ac843701d715e472d40978cae195401c809701d624ba04bc6550cae0ce419984ed0212205c042865912ee014408189af012e26320d6c6550cae0ce419984ed0212205c042805109ce0cb40a3898d10a602ec05c895911e210f44c180410086232c4a58173069606b20a8c39f00560192081c46d07ba083c0b4850901320d7c34386df0dd903ae04286570caa0ce427684e706660cb405b8109102e009c00480b3016204ac13080bd92b202f447840d3807201441ee86570caa19644bb881708da0a8c0b380850c96040c34a871d0e5615940758853040a010c465894b02e60d2c47880d312b2162c51540eb9e6e03ac00440d3819e3cdc0694097810a195c32a84ed09ce0cf420c8096821f0a3c2bd85ca812f10f44ac4093841e0f7404b40858cae195432c897700a2223432b86550cb225dc19c833302a213b4084881708da0a8c19684e7010a051c01c80270b0a014432584f106ca0cf47af80090216044c05580b1110a25bc08785a70ade176c2ce85cb0e7a0d2c1aa87551296253c37d83d909320da2042c6550cae19644bb805109e213b445a86550cae021449780510cae195432c887512ed021632a8657049623c442981510cb225dc028833909da0ccc0848817010a093404981731dd62272126cf5f02a2196432b865509ce137c1a5839f12b2167405d8571144628c450f8497091225ba125c6570caa214c0a8833909da0ccc1258109102d092e32c865702a219544bb8051017214045134249804e3d4a0d6c89d0a1a24ba0a8cf030109043e32b86550cb225dc27684df06660c9422f829312c61c4c2d980e3149902160428efb010a3d34087413588aa03da087c4e709e2043c0a881350e260ccc1928085035a3cec149856f09f2196432b859d06960d5c1bb85110769081602886570caa14a4020885282a3196c32b805b0a8e19944d54135821e098c77481351ebe06b402d86650cae196c0a881ad89e2139c1d883b90a2a08120a8c5471cc62aa209ac2631dd20ce419984ed020a0cb42738147021e161402886590caa137c22f8151035a092c294813510a20924423424b8cb2195446488bd049316cc124413584c63ba427684df08be1614087832d09ce0ce40a38333020a05440d681670cb6196432b86550c9604d416f89610176037c4ab8a47086a092c2a341ad8cae1954370824912c504d6236829902ce014432a864b09da139c16f84a305ca0a5405d86230a121d4c3ab866f0cea1cf434f85db026a16cc45e8951124e01040258435157a0d2c3d3415180a2196432b86550c961f7c3e38815102e201c14f82e309460a6c294846502a2188a087c0850b0a196432b86550c9613b427384df06720cdc199832d035a078c2928efb028e002405580b3021e041417f87c7102a205c25182e50c461d4c337873d049a1c4c774829b08be201c14f84650bb5093632a8339066602141968337035a3bec2768009015604142738147021e0bfc3e381650cae205c25182e503c614942c2864b0c461d5c33a869f026a398c2788325052615bc27c80a10a6e1dc4021805a821f02140d68efb001202cc0558e630cb2195c19983251476290418d832d066e398c51d81e309da137c1318ee908be39c451a818d02e63d84126810e85ff0cb419b81ad1cc6021477d8009015602cc17f84e70672051c0f185250b0a014432c86570caa192c27684df06f61c4c77480df08be258c4b08847052a02e428588e302e622421bdce630cb2195c1998325052615bc2ce840d134639b44cd42ff8cb2195c19983251432283451182ff06371c4c14983038ade39b4206859c85ff098c1398ee9145d06b60428efb03590b7e25182e51d9d0a8638e869e852b0a8c7ae422f8ade13e20d6c08509e213b427384df06720ccc73181d5035a21043898ee90e0a002405580b3045e041433b845f00b60ee41268173053e0a5406f8990853f196432a8914852b014432c865512c23bac448424d8cb2195c2d2824b86960d62117c0ab01661b220d6c08503aa398c32c8657045e016c00480ab0166092c2b7859f09f205cc0d6818a8497014432b865509da137c19c8333064a117c55481050526149c38986e112c6205c124c0df149908be0ea8e630cb2195c27884ed09ce137c199832507720ed47af8523001213e4055856f08be0a4c1ac818d06963d1a105c0ab08bd081632d86570a81043632d865700b6151c332810c8267014432c8655124a142c44540ed8cb619542ab408589e2139c19c8337065a03ac01a802d00660274042814701da016c794810d8caa0cdc19689dd03c60406080877d00961e42080c043008a20aa076c32d09ce0ce401a8033010a051c2788337005a027407580510cb6196432b865509da137c19283b507623d7c0768efd0a2215040808e630b3e15c42b78359092e0b6c22f812901d203cc38989a7021a14244bb88ef10a2205425182e501720a5c2358204821b014432a864b0f4220e43fa890f11b205a410780b90491) (q (ReplayFast.packedGroup 6 0xeec1e283d107aa11ac1b787170b7511ae0e086f51cd60bde113823f02f50a760c7818b032e0a4a123c4b505ee051a0f4c0e70e2a008c0f482630b6216dc0c7818d03ca07fc100819703461adc35786f71cfa091c7988b9e852b0eec1e2829d06dd091e2d386bb0bce09cc136826707ea0fe4240840d0d7614641b383ef048e0d6c1ab871d06ba0fa47b780ab0c0a155c1b0835309f20ed4259860702520a540668bcb082e2d52123c3bb078a15542a6836f013e23244b987b7070e0e441c4817302d2083c1a98e9911de1b2c12386d683d3039c38a83ef0b4e11ac38e83bb078a0f540f486bb0a32008c1f7829d0ace0dbc17f87030dde12fc15b83f507f21c8424085350c2e161c309857f1bf10a7635d8715070e0e441c5829d0e173a8c611429d804e3c0c004870b0162378a0f4c5a707de1c54235871d01ce07a414e471d8a320d6c1ab847107d2117c38cc6410aad07a6011859705720aec35d85190bda0eec1e283d50e2e159c1b786c10e061bbc37c81e9097d1c5e78183ef070e0e2c3858e110daa1b5a385c02706a60d3c23b8437013e0504032446b88d6146427c857f173d12fe37c84bf0cda0adc0d2446b81ce1c547b7829c88cf0fd42c58226853b008c2cb82b90d7614642f6870b06ae0fa42ad846b03ca068c35b86af0d6a39f43908e6b07ea0fe4113858b08ce120c14e8c490bbe1a8439e89070c411c2e1ea870a8e2b07c4388c19503151c2e011859705720aec15b86bb0a3217b41dd83d10b760dbc2b386ef0df212fc360870303d31c843368651044e0fd41fc829d0b16120c57b81e9197116ee1c38391071627644ea8c49185a1b541a98bf9069e10b477740e78d7616ec22385af01ce072c3858d69180a1c447518d4a8e233c0c6658417048a089c2c8870f8c921afa385c70b01cd1c361d583528e173dbc364c1cb1645039e21f835b07761b240738b6a8d93008c17f83910b2e1b22073c43f06b60eec0118f6f01ce1bdc1b783911645039e15b843f06b60f1428c802303361adc36281a303ca063c0c581950ada156414186bb0a322e7c07382268c0b39745e58ba90716104c1a140e7847e02ac7b784f902f618140f182f30252039c0658bcb048a2d52382c23f04511bfe1f1821f0ad91a8e1c584150d451bee131818e8ddb0dcc370c43f07760d6a36fcead1cc91b7637983728d931b246a58c050db702c478046c99ede1b2461146d98402062a2b3c0230d661bcc32e81a306de14cc0f285668daf0e441c58c2d1e06341a36ac417048a2c0a368c1e5031d1b361ae83bb06ad1b2e6b48f6f18911a6620a869888d7156c2ab81e50c66068c2de846b0d6912fe37886ef0dea1be439a87211cf619b42de83f9034618cc24081e5097d1b261418f308d8f08a40d286c3847e07040bd46bb8a323c1a356c2e903c51a9612a869e8d47003c1a446a183960e4429a469f8afe0b5c3444699801e0fd474183488d2b16341144693804e029409c812c8d230e441b741e9834607a477889070c4214d2347c4fb16fd1a2e33b86f88d1302c411d468789f6369a0abc64f02ad05960b28aac8d030a9c3ac45df8ca2177a2eec6510bb918e632686388c77193431d46358c9a18d231bc64d0c6d176e32885da813305a404c46218c9e188233ec71d0e1d19e638e86a48c371b4430d46778da21b1a33ac6d10d1519c639486fe8cdf1d04386466b8e821b32332c7250e5d198e39286888cbb1cdc39146538e6e19f2324c7450e59135e38f84d68c631c6426b462f8e2a135a18ec6db0639188e36c831c800b1974002461b8cd600120a9c16302a505560b18154852b133c14a424d8cae0932308c6591db1092e174824a812705a404940a182e2028204dc1710135027e0b8809e813b05c404e415f82d6057a084c16f021104160b781048bd719642f545e98cb217a22f3c6590bcd179632c85e48beb195432445f38cae18c22d9c6570c5d12de01484b68b3700dc75245978456143c0d245678ac20eec2ad4565863a135c76e86dc8a6f08ac0d3850f9d7a1b0a286c159011513061ea835a897f146430886170a6215842ac44bb8156056479542d58a420b5225bc51703ae06f2250c6630009025e32b8655012d126e01780908933120415b8e7685ab195c32a857f05a9122e43280770f3511ae392873888d31c943a542d585aa183a232c6590caa01444b6850b1129106e27384df07b702cc24b435f86be0ce432b871306be17c4481437b8cb6195c02889670be2245a13ac275146a19dc1398a5486ef17ec74a83f884eb19dc138827514750da65848aef1ebe2b221afc6570e2623cc2f788f4867317d42f980848637195c02d89130bde244217fc0231d690b8e45385f111810b864f28391160d0b7e3c987a300fe1e0a15ec93d127214a4456429f87ca129c27a429b8ca6159a14ac16f01d2057a126c59b095a18ba0a3c16d028d092e0d48f04839b136426e83b4826f11c426583e109e9041e288855e81fb14f41a940d382ca0b840208136817b15cc05484250811025e2bb860e810b025c32b86550cb225dc02889a70a1622740698f19010a195c32a833909da139c199832d000e02ac77d80b3020a07341308437017a205a069c0b11e32025e32b86550cb225dc19c84ed0666034c083881708da0a8c04b40d3810a26bc32b86550cb225dc02883370666) (ReplayFast.packedGroup 6 0x13fc7288a64812f0814493891109ce137c496851108ca253404b833915be29fc56b89350343088c48887470cb219540d08acf0af2115c2c5c1890b99068604b891115be0afc3a381e50cb6196432b8655113a173c21f85410382068435b86b51cfa39ac1fa82290b1a162c491489d92221d1c0c4835f89fa297219cc9270a2211944a6809704461d1c0f28337064a24bc19c835f113a2544099489d84c624a454b435f929a025c496865b0cb2195c32a85cd0b9e15e421f85410a7e07041c38955038204cc0b9835f15d62274547435f92220d7c4a588c886bf196432b8489116a24642c4891a867324bc493851108ca253404b8223125a196c32c86570caa3cf44a785cd0af2150429f81c1070e255415f833906be2a0c11288b502e604ca45ac6590cae195447288e7116a23a24aac74703ca2a5c01181a30d6e1bdc4a5836e929f119411189270a2225344978747066e0c94131894f12a3062434084bb0405253e23289270a22253404b892f02662a5c0118a970e8e0794287492f924e1444232894d012e244427384df125d253611189110e8e079432c86570caa0cb419282b705b615dc30685cb0b9a1204249843f04c639dc5678a831253008c29b44658a22249c196832508ca253449482da929b195c32a85770c1a0b5c24082b712221d1c0f2833706660cb41928a9d1d8a008c0d386b70dee0dcc4a5c3bb1ec524fe196832512523b3416d4465924e144404b894b127e24443a386590caa139c26f8f6308ca03ac0c48193092e2a842e78a9d09120d54485494b92522ad249fc0971222139c26f8935826624be24b857909f124b6288822e9257196432b856f0b3a10345418e6d14ed24a60c98464924f222448b45bd804616f248fc4fb161d224e16b860e911324443a381e50cb6195c32a84fb0a22155c7948adb0a820eec443c387004607042dec5bd06dd142e1bd8501124d04ce285813288cb1d1c32d8655066e0c94101851107aa155a099c13306721192285c65b0cb2195c44383390bde247c491850b1111221e32b837b124e142c44985f1110d249e32c865712d617c448c492589da137c05a80ad08bd248619683251135245e27d84fd152639445374915922a196c32b8f56922b244432d865709e2139c1d8853e921f144427c490d8672195c32a890c9217195c32a890b125617c4494490d921e17bc48649139d12069a488c5151213196c32a83cb0aad240e23486b491eb1b1411548f38a2e075c01481ba91e302d420548ef81d6125a476c4f1066e3c0404e48e3887e252246ec48907f1229e2e388a691b3008c1b748d180660b640df48cb85a606fa464cacf05fe2a0a463c3bb06d522d62f88e80914f13b426f8333064a0a4c2c0845e913b1224313489b81620b6a44cc19305b522562898f069123145401583a10701223e00d81a2911b006c15f85968e8f196c32a8746911714541c04215842a3dbc04e488585e6078a441c2b3021121d64f889f309e9214e048808b042a028237dc1e50df521461b284dd08bd213e5228a430675211e07a884188ea0422413c9071de1205e74481a48e0b1c140bd4815801a1c5a409c13b0251201e0cb827903191ffe10c81e28ff7004438b40e781ce1fd628c87d98afa13e23dcc2ed04220cea138c23f04e11ede5fb841918851ed64e889cf06751e9e28c81ff1d851e8674481a28f37104c2c9427184e2089a3c9c41319b91d661c8838b18151cee0b784e902da13bc21980cc8d9f1cec37286f306de0eec367835a8eab001472e87368a1f05e40bb823f0382089c28781a28ea70f8c1ab47518de60dc23a5c2ad03311d1612a82388e8310fc1ad44b5801e12d4351473f814a337239ec00f08321cda15dc44705751cee1a1835d06b21b3e21f86ce809b072c026473987ea1a3e1ae843f06b1039e27d85250d1e039c5df468f89fe1a3a2dec5bd0df11cde1c583488e6b07940d347178cc2185437987168e5f08ac73584a08e5b0f142dd472b84e608aa394c0b50475181e1ab860706b11c960d287238a1e08a238fc4b506911c7635b86e90dee0d1438bc6cd06dd1c2e27f86df89f6363a36bc4fb1b391b3e1fa87030e021bcc72e836f0d9a0d0a365c35d06ad189e36f83f88c2b12d41a2461386e63ab41fb460787a2117a302c12702da050427a45e7882e0fd22ebcead06e5175679283f48b7b19b40d145bb86c20d5a2dbc48106e516c633c86ce8acf0e1c25fc40d06a512d672e800488d707ac0d140e789f6039a168c5d30b2109b60b4826c857709cc36a42958cce1b141134169859605a2136c5710a32185430986430c4e0cea12cc2591d81099e122822683d30f9c04f416985a20cea073c0230b4e039c0f481cb02d21aec38a83ef0e163dbc133871d07ea0f54756829484cf009c7818009016237e420b8cf882d307a40e481cb038a039c35d871507de169c15d82630b6216dc1368267031e063410081970bce05a438e84679ede2c8a17bc25b02f505a61e285550a9a027c4b987b702d20f7474c42bb8392072c0e281c10d761c5428c802307de169c23583570e3a0fa47b7855b0aae275c4e98c4903ca0804319853717ca0aec23382f70b7a17542eb84b5077a0efc2b28483071e399225ac36f06e60e3c1c484850ac90bde39d867705ed119e37886f50e6a39ac73d84670b7911ae35d87150046)))) (q (q (ReplayFast.packedGroup 6 0x10fc206813315f2105c51383390146043a099c6590cae15bc2ba85a515fe09c455240c5821a025c062874715150316062819309ce17b426f8497021a03b404b86590cae1954278836915061224468813306f6242c29586190a4e14a4547831b075e0d2c2d2817305c6230a1b4c4e70bda137c24b836909fa245c29586191ca214741178a6a8a57196c32c865711010c0e32c86570605142e01086dc86d303b42448e5109fa29820c9c4e70bda137c24b810d012e064c1b48a8b0e8e2bd21b4c09709e2139c1da810d01da0da454389d907220af418d824b1de50da604b84f109ce0ed4076865b0cb213f41b489c51ca2270225fce7d07ed0da61c8884c8327025c27884e7076a03b432d86590cae0cdc199832d064a12245718ae70f6a0e44408805a821b043407684891346269c27d810d0336025c32b84f109ce0cdc19680eb016612fc12483b503c6064c02d85ef116504364d385ed09ce137c086841b092e03ac1b484bf81da025c27d8b0507223c044f04369812e03ac1f780c501da008c1b886ef1cba1c8427d8b05097e0da430c8f010d42278225fc0eb068a003412489e0821b269c04b865b0cb213c4273810d075e213408689a7033603b432c8655097e22d4370420586e60eec102835a897f066c112838b0bda0cb419284fd09f6142c52c8899159104364d3819b0bda03b404b84f109ce0cdc196832511920e1c25f80eb11a6078c050852b12420b6c2c08409084623940a388c5021923961c884fb13c114ae19b84f111920e1c46980a103360cb404b81e3097e195c273837b06a6108c0a3810d0a562312464c19b0bda025c19b832d1192231447282bd063623440f148e5812e13c427383b511a723244d3819b0bda142c468c9211e0123264d386590caa1b8225fc9a70cb2195425f86e180a214044b6452d8dc20fca25fc387134e231425f852c918b269c0cd88b58bda025c196832509fa13ec2858a6711322c12296c19b0a5a17b4196832509fa13ec2858a6111322bba296c0ed004622d41f9843f06b60eec1b986f50df211a4336850b056e14b245ac703116a0adc28548b58e921acc296c1a50a5a17e21afc339150d064e04b8b0503962782076cad10cb6195407685590a322b7c27b835f031e098c2ae8e5114fe19641968325018a13ec56d80eb0326172c5678a9d05b610fc1aa890d1e5903b61af8e5114fe08044fb801f15a203140f286590caa139c26f832d064a13ec56d80eb03262b3c54e8ea915be125c16d82bf0266069c0c486b70b9e173473e843f09ee0fe4076835512191436016850c91631484468410f8cb219541998325021e173a148c45d052104be01980b1025d225e15f853686bf0d7c568489388aa102a444c2d3047922064b5850112cd0c6e32b805b127a17c418d452b8a560b8a426c93b0a0224e2408c5ef128614044a342bd8cb6195c15e4747812e39443a347b3866e0ccc19683250f660e444e5838b0f67025c560838d13b91b2e14180f48d03196432b89470a5222c2335c6cb068d162e01185079cc2399215cce7b07e50a6609c8297814a034213bc65d0a65089602885270109085601b81be8343196c32b86550a323a8479985590aee0adc0f281a71525034e2bf86570caa224a062c1a101a6031407588b4818b034c0d080c509fa22d40c98a72818b06840698af309ce137c24b8adf0a0a2ad404b8b0706ba196c32c865709be0cdc196832509f6140c28384fd116a01444b88965112e29cc242848306ae394431a83d506b22a5c16d875d087e117448e8907149e057c15c8881025218842c280c5120a1b543408a3111923c0c0ce81e31189031632d865906660cb411280d911d62044062826081a714140d0835d0cb6196432a84ed09be22243fa85191d421564076857f0ae215dc1ea88d30b160d6422f84fb0a06141c069889703122412069c263031a03540be865b0cb2195c2788333065a2c24281805112e20854180861d0f6618dc3ae875f1d3619ac13b8297053223ac408826102e602dc06288c501a62132469cea10aee066c48b48cf83a605da464c65b0cb2195c46988cf0a4e14a41ab83bb0b79222604b84fb1d522c123a3c4fd14cd162e32d86550a32155c32d8655066e0c941ea85191ed510062bb845e834317b428180510b1617bc0d08505012e196c32c84f109ce25944a0841b067f3c041da41a18342162c30c850300a217bc2f885ed06ba196c32c83870a5a14144b2891d118a0d3c27384df092e0cb4192833f09f206c416d8e630e8d0cfe32d8659080215cc4a9833f1589162e281865b0cb2195c2c548879d3603fa3a3cad707162b120d0c5030cb6196432b81a10b1714144b841a18a0601442f685ef0341081621f83f88343025c32d865909ce137c27d8505160a23bc4b24097840a24444438ad1012e1d1c32d86590caa13ec28285030a0e13f40d08adb112e162c52e41a189ee24444438a7f15a2025c32d86590a0a140c2838889112e15ec2b7893f153a068456b4887910e08144cb48b5923e2c02443c5111ec60eec3a381e50cb6195c79488870a8122761998325124a0a4a04bc205116a3d8c1dd8097075a3ca204bc097150e2764464874703ca196c32b86f90cda227444748c99222025c5688a871e7e236245ac511122922760e08f6488cb0d1472e86ae88af075c1d8433995fe) (q (ReplayFast.packedGroup 6 0x14432d865912821a0419b832d012e024c02981e301aa13b426f806106b23aa4124845e80c3043c02d865b0cb2250432b894706ba01840078681066e0cb404b81e3007203b40628e9f07760d541b789370dde16d425e8e5d0c6a0d0c3ae875f093e118c74d866f02ca112441f83f100aa3c4c49d406181da0d1437286f306de0eec74f405380a2035432c8333064a0b547558577052623e4728827480a3014c085809d00c2020c004810d00a2014c085809d029a018404180ed021e3c0c05881a101ce3aa4276833301aa04140288053021602740a68061010600e4062865709be0c9422f811105262ac45178133060209c415080ff100a036443f42a1904203643e140ff818a0b9425180ff0d2e1a3431b4271860212f407180df0c721f543dd875d05ca128c4434133829a00e4085805300a2031432b8133097a0a84138886701b61fc2150c81b01b61efa138c0c505ca128c07f86970d1a18d2099c901106a1fac36a8132834328540d0820d8b522a4a0d0c325065a0ccc19b8ec51506196432a8577125617342e58a8f02af098c21f86d48107055c004406180a2031403080eb0106058e2be8eaa80c3058c03080998aee3aaa030c163013a00240a680390216014c028810f018a13b42738333065a106c57980991e0602c40948a31156a0adc1818b0b04c210dc0308417048a187c740861d01fe216c25c8697060a1a3431d419381620a4a0b1c051018a020c04e814d0a420b640e981bc829b027402980d501da025c27884ed09ce137c1998325076a00240a6809305aa3aac2b8857d0aee117c1498e5104ea0294082843706a61ecc3f4885f01b623da0a6c10b013a0024029814d02af106c4908128829b0cdc196809703c602740048333016202947508571023b09840bd410d8166124c093409d8216014c00b8027013a00cc086848102520adc16b80ed0cb6195419b8333065a0c9408a8e9f0a3215641dd81e506de1bd437c8e6b0cda06840d3872b1d8904360298027013a0cdc19680970066078c27884e7076a005c076810f021a124c08a83710dea39ec7548ea1022215c41fb83f9081a111c1a98e72822b043c0768391138a039c75489e0822303b40878aef01ce2a0a085c0930216045c32b8655022a3cca085c0930cae195478981111e65027608780c501da025c27884e7066e0cb40198027005a2a5c0f183b5013a0b844f28a0b0207072c42a878d018701dc03a85bc8133014408780c501da025c32b84f109ce0cdc1968099001200cc0138a9703c60ed417089e5039622ca04cc65709da139c199832d014a02cc0588a3115e62ad404c83031616098421b8245082e237a04ccaf301aa195c27684df06660c9422f8b0f0526111c2d68900812703144db40858a420b640de40838b522c3a030c4ed09ce10dc58585870b1220c202ec6570caa047408d8f3280a7035426f832502be00b406280090cae195408e811b1e6626da028c0d509be0c9404280c300ba057c02882e500a5014604b84f109ce043c02d83b500de0ebc19e803900a2021429480c501da195c32a864b010601843e380990326059c236811d023602cc1ee81030126212c7998157041a2bcc24284d681071954415810b1ca9014e04b84f109ce043c02d83b5029a01bc01c808500a2031409884a301fe1a7415086730eae024c31085850b0e058c02f80830e82014a0b1c65509da139c3d48249086d053604b84f109ce043c02d8f030769030e19b8333065a0c9476840999d9620aa02ec09709e2139c087805b076a00e402880850a52031432a864b00ba02643eb87c70fbe058c17284a301fe017c34e82a11d361dc43398757041e0f7404986210292052c18e85d90c5d026602e809709e2139c087805b076a00e41d78051010a14a406286550c96059c151846d018605340a4814b0132064c17284a301fe0a8474d831d0ac618ba0c9c82b00be1df204cc14b08da059c27884e7012e043c02d83af067a0ed401c808500a21954325820f07ba040c0ab86310ce602620abc4a3093e20e41a58842829b0cf401c8857104a017c17284a30f1203fc08182a110d61d5c1a586210b0e21e2061c05d012e13c4273810f00b60ed401c8051010a14a432a80c310ae209402f82e509461e2407f80930ce61a72061c46d0546059c27884e7012e043c02d83b50072014404280d50c96036406d871300a6016402f80c3041e0f7404986830ce61c6c0a685df09f6176a0a6c61f0c3a188c0a68630818711b415184f109ce025c087805b076a00e402880850caa1eb43be82e50946002407f889d0d36169c38d85010bb9014e27884e7012e043c02d83b5007201440428529018a1954276882b117a0b9425180ff0d3a0a843398757012618843c885850b0e162402988b9114600241ff80c3086d017627884e7012e043c02d83af067a0ed401c8051010a14a406a86590cae195402b806100ba215c3ef879101b2036c0818713117a22a445383550696167445b808b117201dc2c38a0482670a8c2368156821f025c4bd80c5012e3aa4583405b844a016a086c65b0cae043445688c10a4e22fa086c1c10cb6195c72982bc818b043406280eb122e0314075810d06bd031607680c515c6122432a865b021a2a1c28e855707763bcc0fd89fd00420dcc37a8e7b1cd613e47288a65032600a400483f907ee) (ReplayFast.packedGroup 6 0x7c501463789de138427984e910ea007c53c463580020b82318c6190cd118be00d801913d9187605281248bb709bc36a45b9802e16e430f85b90c3a00642ed461d8c3a18c42dc462382e205ac045461f82e205ac1e742e581620b9230ec17102da3a4c2dc817102d605b400b86230c3a187c00d862f0c630cc41958335064612443da461f8c3e16e2317c06506ea022a311c5b9003e187e2488a808c3b16e42edc49113f116e62dc85db0c0b1814011802113d9181653e801f13e9176e2dc85db003a00842ef89b88bdf27ac27e89fa8bbf05c40b68e928bb716e40b8816d13ea006474989cc8bb307dc2b6855a8b7317642da85b90046092454045b984922b322dac5b90b6917660b8801702d617260fd8088826b05ac0b780af026916e6011801b139916d64e1801d14f901a60b883a100d10f3e1e7808a8b5b05ac0b681248b570ab4152818c8b5313dc17682f10a8916760f0817a8b0f0174162829289530494254814687bb1e1406c876c85370a940bc420f841e0f7414d456388ee11bc1ac455d83be076c02e41d983b2077402e453d87ea3a0c1a343c7878e0f4c04b806106c60d62126c2f1049913d601884f4812f0d5404b834f09560d42295c35b0ab6157428c816487d30fa43a9856c8a530d5c1ad847106c903f607e85a48a4f146c27ac3cf070113c6144818e89db103406644e78552063226fc36506b107ce0de81bf03a2073c0f9805c8217074c08543e387c615340dd81cf03aa15b2085c1bb037a042c20d42e188260b8226bc47d08f20d4210bc5570abe085c2b64097812e132c1a8846f00c112e61a98383069e11dc26284a507c20182251c35706b6031626180c4893f07542a2441b83a6233c1fc841b02f511262448612888700cc0de441f837a06ec0bb817b07f60b9c20f441b85ce106a220c51d0375107e184841b84260172200c4b3028d0ffe257814687f705ec156817687f3074c46782ad02f50fc6100818e876f12ac030411584b604521d9c17705da05e21c7c45d01f10e2601b838086f70edc27283b286d317342e884730bd50d7e17a805c868707dc0dd433f8a3a06f2062c47101890cee1b983399d5a0fe219bc6e50de63cba196c4a70761075e0c5832d037d01a60eb84b7023201a2199c39b06c60182196c1bb060e0c9615382e881e70c3c07984cf02bd0c7633f80808637134c26a855e85d30864174805c860b0a9c02e430388320d1a180c16b02de1b2a172c16b02da0b4c09242e382da05bc0538eb885c30af41a441f583ea022216ac01f0c350af674183f685570b6c09242a18b02101a14fc2f10a7209341a942758a82150c17884b10b6509c60fb818e84db18fc2e542258ab2157c37f818a84430e2c46c420d855617aa104c4730bd1068623783fb08bd05a615a85ea82cb13340b2408d805a02320b2c3110b9217d20a6c39d1115050e17a853d0be504de11080a0826711c423f80f8822b050c065411188ba0d6a087c3ad069d042e01481bb061206f2082c06b00ca086c04f4103883e03fe06880cd055e3ac2028c0510f7103b6028826c81d7014430240d380a205a2062c051053d025e02881368127014477c408380a23bba030c05109e90176028833a80b70bbc7ac405180a2016c27b890880b7014428d84f880a706440bc40518126014c004801700c2043c02e805b00a203b404b865b0cb2195419b832d1d3e14642ac8ea91ede078c04180c50722250445781cb04190316076810f138a039c4f040838776020c0308337065a025c0f181e5021e0174076836f0d021be43368501021e2764543809d8396223a041c11500c3014c79a405d80a613c42738097067d014602980090066014451c810f01da025c27884e709be0cdc1968325004e00b41da89bd03c6057c47689e90722040a029c05101da043c04b84f109da139c02983b5015626f40588391147602cc0528a4100c20d4c21b857106063aac02e8a4c80c301445068a41021e016c32c84ed09ce10d451e8699082a10fc49980830b56293202ec0e71471014e751805300a202ac51c8a3b00a203b408786590caa09247818a41141a039c52685770b9a020c1818263087e1b54524405380a23aac2bb80ab149a394427f8a3480a3014402986590cae0354049805d00c2257a029c09300ba043c029805101aa196c32c852712b601860308ea080bb03144db810f00a6089404e85b90886111c2d384bd01da0e3c1c8838900a2035406286590c960cdc199832d064a1fd407387b512f22a0c35e82d50ec601741498865060a18ea04ec43f018a027422080d301d61fd458740d395e6020c577409d818a10fc04e810f00a6089425e80ed071e0e2432586bd0ec618d204ec97f010625f2029c0930fea014c21f80831366024c3fa820900a5020e32c86551dc1014e06a8093012e13c42738053076a0174028865909da137c19983250a323aa4069845f052621f447f80d91d62200a030c4ed09be15f4200405d89be0c940af805d1ca9014e0498e9f0cb2014406a84ed0666018475887f9069e043c32d89410d020cdc19680970126014c0f18f0106aa24dc06d805d10e50186028809300a60184087865b0cb225043408337065a025c0f180ed09da139c1998325004629ec1248f03150610d475b841512650186049805300c229ec076810f01ce3aa45644061821e))) (q (q (ReplayFast.packedGroup 6 0x338a460c3d518e51d463a88348817f091405f80dd044d22fe30d8886917b116445cc3d106b50e0e24a83828a0b029467e4347868e14142c8449b882a003c24d452d8a5a0daa45bc11b193922d627e8de89167008425a48038cce200a457c39300321c7a456c0150e3d0f3600383cc91530e2c36741fb871607ea453c3cb10e5228e27e873e89370f5429e41fb80461b3a08dc3ed03f60f5408d849a8ff700843fd47b9801e1a641a486eb0cea19dc3dc489d814a335244cc0a518b9224e0528d12879b187c1e64891800e0f2c3a9888b89e614a21dcc00707961d4c1c084e909e605b40b88e930771221e38486eb0e71220e05f80df07e9220600882d489eb057c09444a3889e0d621e6c4f5079a128a3fcc0a50ff121fe20b83f690fb003c20c871e909f02c44274879815634ea43bc0ab1a9521d60558d4690e702c40528cf690d702ac0528cc290cf02946734861857e069a414c0a5105121760528d1090b702cc6e748598156359a42bc0a519d5213e0558d44909b079404e484b816233e2421c0ab1a9920fe006800b19c920e641c800d0016343a41ccc31001e3002410c415104120de20a84131a4920d620a84131a3d20ae20a841317f920a60558cca904b098c1384821882633ba408c0190ccd201627e8e368e8712541c2467d8cfa1d0a401c6b708d51fe60558cc48fe30a340c647eb848a02fa3f3c6770e9d1f9620c8e3c84ef09dc37247518ea21b923efc6e91cfa1ce639c8346858711541ac41e985860bb40de406b80c607a403542b1856217aa3edc16d02e2018a3e5c2ef05da1f2c19482ef05da027c0314631891218c23ebc6190bf1044e089806a8fab0a2c3e8c1ff031d1f2e03583e700c51d76183805c8eab1d543ae47c7860e1f0e184818e8f73089c06f80be8c1b18fc30647b391aa216406d87e48f5b1eb442e80d90fcd1eb607180df0f951e16203878508151ea6189815e8f330f142b4852a8f2305bc0b680ca8f13325427d8c9a8f0b129421e470f8e1e164a3c0c0a7050a08e23bec285016208e23b8c77109fe13ec63d477198fe13f465d475f8ebe0d6a3b6cc7709fa32a221dc2d30d1110e621d84e308711d7e2aa85d08ebb317c20c8cb28eaf032c75d80d08eab104c20a8c628ea70f2c1c084a389460e123a3c3cb0a7901a603486968e530e1c1ae86148e233c941fb46d38c9a1b4a077c16701dd161e183858681d7009c075441b8612106a199c3610665075e0eb818e897312e41c0404d8036013214dc2a705350c16058830480d300ac03440c183da1c4202dc0c100b506e628b81b88cb7145432d465988620d422ccc58111e1135605788928343130c0d04301815a0c020fac02f03e90e562bb839484db15dc136412f85a604ba258c033119500de291803688f311e42cc43ed805e196218bc31709a90b9601982e482d311f40b4413787da04da042c03301090a8605a82a0828712c40a142158a46085238dc47f11051c4e2c08e588dff16043944037806e0e0a2f9c2f5095a17ca370c1f1031d1b76146818e8d9715d42d046bd8422080a175c2eb0c0216ca350c1e102ed1a76109830d0312080a34dc45d06b111b6006871e81df11b415180ee837307540dc46978a2a00ac1d083828d1b010441b468382d605b4094461f8062187a19cc33906e11a060b5832b09e613a419a83b503c6215233fc4f3066a15b229ec35706b60d7421f853c8ce702c4162823a89bf195c26f446b803e11aa063c2af018e19be23d81088713148c1c44599856216642f5421b84360282213c4270856018232dc39d0705196628e81fb037d195e1ac83e106b5195601187548a0f006c0e583910a0d0a7e0f0859d075a150c14f85448c97108c1a9430585a600cc1298237047613dc46581bd02f2084418681d1060918ee20680d089ab13542fa463984aa15d42d14325860e05ec19281788b630d8c1a842fd882a0fda160c45306b5055617e82c10b620552039c5df00e518de53684fd15f918760588f228bbf005c2ecc17102d60f5404545b989e613a41d7829080e701cc30285df06f30de400c802113990de64fa801d13710dde0b6816f0fb602ec4144073879601ca148c17102da019203dc33102d60c8c0b780f5052203da039c17102d6005c045837909e60cd4039837713f600644ea88910ada005c172863715460cc419583350646298c27f8afd02220a3c427826f00f50dde039801706f20e041c385b9066205c40b5816d065613cc19a8323090213f431d80190bb226fc0a88891092a295c2b68a710aae18cc3a080170d320ddc50882b70c39176627983350bb20e0431b81f70c7118ee279833513d618dc0fb856d0c7314ec0dd463783ee156a039c01706f20e041c385b902e205b4240862f02a218dc31c801f00e62a1231cc4810b72005c1bc8381070e05c40b6862f02a218dc4fd807389f613e42b7807286f305c40b680170a460de431180650c5f18bc4e1801f13710f762238e7680e70fbc0b5816d02de005c3118a07003e2a441728aaf0c72005c00f8a9105ca13bc270833102e205ac191816f08be0a4c525807b0c9618ec03983dd01be1d9a325c17102d605bc03880e307b918ee0b5816f0fa2037c43b407b82e205ac03d879900e2218203dc17102d601cc03d87808c7302ac09282b701ea03dc131843f1ced18de31b8635151a) (ReplayFast.packedGroup 6 0x147413884f9046a14b22eec0ab1a5d090e43c80ad0485159608d85648b5f02c449745658162029462d452d800e09c40fb81d7090a171433f8558882302ac2084485800e075c49182708907004c394446187aa2262225c01f1005111630b85f88823029462a440f815602c46a742078162081a17dc9eb02162f6a072c90901c909960e882f6842335dc4408c7a81cb0394485826505f6103c10882a38156120a108c38b0a4a001c19e84150d461b9437386f31cf614b424284110422065415144118716105435186e50de61b9c73d852d090a149419e80c105471a6421f865706b20fa426f84e308c2158c23e847f075e24cc49887f70b5e1404151844b0cfa1772207c90b01ca0bec1c58265081e21ac20a86cf004602ac695440f9216039417d838b04ca22dc43542fb84ca02ac5b3426b815634f2132c525000e0cf441c88f9115e1cfc108819507d202c439f80a5169a0e2c5a589871316008c48886cf165a1044209840f00222d6435d8b5d09120afc17d8e650c4e162c131826504d6038c3788445038a07240c785651d0e07941de80808e7f02c4497838b014a333c01186cf08261cfc35d891919c215bc24482fb09f2189c131843f127717442a7835a925f029466848af91f220e44578007014a26240eb48af8716147445784f908261cfc2b78918924b111c7934919814a237e46f8cd891f320e435548c7800e075c0528a1c90731494003833d10720e2c46388f9042206541f4838b082a1a8c37286f30dce39ec296848912221b3c34c80230042111c6468ea9191d23e605880d50a4a001c19e891903ae09c40fb851d032e0c8c473c293044a171427c48c7916e105431086cf07aa230e011802118e522de20a88af800e245408d86cf10bb008400e8bda9073188441c885d171a003c1ea83b9167121760038857933e075a41cc621082a003c1ea8c77002220e41dc8d729073001c48a88af1819209e0588d888dc702c46bf43b9910223ba0ebc1f70a3a075a072c90b07de05f407283b901561b8a3dcc2d511dd1b8e00385228c43003c20a853c85bb02ac16e450f83d6199c28786a90322061a291c3cb0a361d4c1ad84f906460cd427084ef0c3e080c22f85c30abd0ee6292833d0a460ee2299c4130a7904160a08104833f0eec08840e581ca242c0cf84fd1051120e0528b46833f067c05586a30dca1bcc1c584150dce39ec2968489001e24ec29e86cf09fe008c47c8483023631c2241c09905b20fb463742dd81623542121c0b11a75067e20a800f11de14f4055800707aa31ac00982d5115e34f448a8c0281cb242c072819f01620294473419f9216067c072838b04de13fc27e824300461b3c20982dd05f6029469142fb89120afc46342dd814a3aa435d8d268487242c00a819f01ca13f427f824310ae02941c5890b000e147408d891509f20bec24484830ade319416e8bfe8907120c000800d10561b3a241c7171276007431a8be885f70cf441c893b18cd0b76006893a84870294120cea91a41081e0528cfe82cf02c40528d0082ab02c446140e5833e0e2c00a800f082a1a8c45986550dc61b9437586e705ba1a9c379865d0cee39ec29684890906121429e84ff01ca217475488b7124a0f5464d40e5882a005413789430f7208ac11f8243048205e40bd81550322070407281870a6a14cc74b816705f618841038826916f02c46da485d816222dc6db419f833e13f442e46ab814a2d420cfc92f09fa014c0588de880a7003c00a826f11de1aac33b861b0456089c0cf823f00a6061a497c015000e24bc43384ff0a3a046c48a84f9129615bc4498413014a2fd462e894d801a22ba4a5c0a51a2924be058892e928f15ec753492f89fa24bc6f4894384de23bc33b8266925f13fc27e892f1bda250c6f7492f89fe13f400a800704de23bc35586770456089c15b823f02f206440c381e5128e24bc6e44947800e250c4978dca928715bc27c851d1b89245648a8916928313f46e2493f89fe372a463c22b1cee1b1421f86f7118e0d6a49ec0a5144124ee01080130e2d24e608883d5194d24de27f8e38921702cc4858bbe926b001c3a987290c3e00444fc4729800e0f2c28d838506ae1ca41c0492f8a3a06fa495c6b70d8a1b1a494c6c30451249e2d085f38be6167a492c57f1d55248e1918331052524861f28528923f16ac028491d8a423c1a485c90b0166246e0528b529233062c0fb8210922f1474085490b9212242a445c3cb111524560e987da921702cc0078525000e0cf427e84fb12162df4108819507d22ecc1c58911122e24540558b68922f008c0108c86922b1c5c0088b3a92230f54100852b07e1242e0078525000e242c28e827103ee13e411281d70b8a2bb2486c25d02f5242e6cc80ab02360e2c69787fb18f108460bc8177076606340c585ab0422078c18685b903b1242619e851b11211d4e28d8752920f1be473249058c2e08fc2d147f981621fe2480c45d0981200e00988028ca302c443a40ef8ca203ba47cc3d518d11d1e00784150e8d23de74486b891e30adc11548ef801e105444348ed848a23ae137829491d313f46e648e789fa33e2472c26f0e5d237e27d8cde91ab360c27d8d8691a7190c30748d189fa3882467c41919d10e160038753079601cc1c248cb887e23261e5835a87a711641e9835a918b13f468c48c3814a)) (q (ReplayFast.packedGroup 6 0x472108c2070742055416e83670421081e0b38053040e1fe406a8155090a13fc2d7416782aa251c0b3800d02aa014c034c505083e084403489c68a0b00340728007184a2a9c48b43a18c42014c1e5865082cf05541d0851709f215ec117805302ce02dc08e440f8042219a0b3c51709f215ec117809902ce1414209853d114e14cc0108564874305544a382dd80a6039416e805302aa03941d08d85081e005429180210236325a291c0e50c3623bc378440f81ca210a1d0c05301ca2a9c33f815581620552121c4130a65044e34b83a103c2044a04fc21d013d0556029800702aa090c6d78a750ea5090e029815504861aac0aa824301aa014c00385231afe103c43946ab81ca0b7419e82fd0d56003c35f46ab81ca0b7435584130a7a0f2c43983b919251aae35583b90e7d055612180530dae0554007862111de0f5464080110042186a36bc24300a61b5a39fcc99125a1e22378c0a519f51b5e01186bf001e105431088ef0a660f544408c9d1d521e2235fc0a516991aae052884b19fa13ec496820685fb0f5426083f104020d5c238879906c9090e058805305fa18841e5824310e9103e007862111de0f2c1ea8daf068e324a121c8770c420eec27d82431d52103a17ec0530ff10b760038aa70ea637aa121c24305fa0b721bbc37711411a1e36b8da282ff374c27d8dcc80a705fc5df84fb02fe014c5e2459589f6368a296c4ff1ba5126e06a848484173a14133417f82fe014c105426584ca095c02e43cd89c213bc22f84de8417001c3a983cb09c213bc105835a868f004c16a43438d0e36aa108c0a5067a001c28b841f03aa047427c84e909e605ec3ed83b10b2a15120bfc05302fe08441a180e5179223bc3108343001e1aac44083d516790d0e00780e509f618844778bd317760f54288849b168608d6008861a842308440528b548423014c05284fb16b505fe029817f09f602ac5b5417f81562dc2029c17f079a003c0298935079a1d1c02940bf8a2e08ba029c0531766014c05f8343042220a41e680b7044624b408e88e884230d0c496802302fe0f340078ea9068e0afc11a8da1048a10641088bbe868f3694720801511d90d0e072817f079a003c7548e3f1b3e005411a885b01ca001c08d8915196231040108802846b008c15f8556817f014c1e680e5017e2f04003892d178e08d45c782fb8a2207541a14235801e0afc5df8bc3048a1064108c2290d8a1afc3748649068d02fe1358bc080a73aa40bf83cd00a608d405f8511125a188410886f10a590846007862111de0f54440876c817f144405f802300420074355800709fa18841ea82fb118102fe49680bf0a22003c39f862111de250c1ea86f104211cfe6d488791c9502fe20a800f09fa23bc29986750cee186c05f8dac8e53006c5f1411d883e07541958331023908d60298ea9079a08d40bf46ab9722269420f4235800e144449682350c420f5424d88571672007c5c6449b8046008439f8b32846b105400788ef046a19d433b861b017e2ee211ac415001e23bc29986750cee186c05f8bd680a70f340bf82350d5603940038053112203940038021003a1ca4072849b191522465698dc7122e046c61b801919551ca608d87288d57003c072862111de186c1ea86aa90f30054435423581aa003c07282350e2a0fa448888ef1726220459f48678c3623ba029c0e50046014c6cd48399c6a13f46cf4825904a08aa414ca5f1aea107e28b841e90070e3438b43cd879a246a378c0070de11cfe4c2841e8e5324545f346ab802a004463e45c389fa391a2abc01511c90f361e68803044613e42b7873f014a155c0068007162607842ce83fb0f9609822abc73f09f20cf426083d5089e170c1ab85570ad20d921e6c0a5079914ce309853c8a17104c44343cd90060f340bf4461871a1b3a1e6c00708c20f3439487530022279a230c4f90aee15bc5ae84611a2220d4244853d07ee0eec1ea87030a163182230c4f90aee15bc5ae88390d56118429984fd10511aae43386ab10d71224376486780222cb2376c61b0dd920e62b783d5098214f42e3841307e2228a414c89d0042315a299c007118e075c01089e688c311844338821004214f41ea8c5888c3008c00f889308c214ca39fc0a50e7d200e05288028ddb3c9c37c86ec9007144439fc0e516ad1a8e20987388547008c15f872e82ff05fc00782a28cfb122415f8e8c8bbb106471145d789fa35a20bfc0ab02fd0bf624480230bae0bf2241c02306e505fe2ee817f09fa358a20fc00703aa107a135c5771d8d05fe75485dd0d4613e42b7817f0e8e09aa208c013057e007c47b426b879a120c208417f89fa35ac41488ef0cee19f40bf80071abe091411482b7057e1cfc135417f8cda12240bf82fd0e02397420a8007148634fc0858349071a3012351c5dd09ee13f4487867c82ff19dc01182bf0c3608ac0bf81a68cff001c0eb45dd8cfe13e42b78ea901ca001c05586a30bba34cc4358d351a7223bc122867704520adc15f8d2b0e7f07540de46a3867a224435184f88de30f8c0ea827502f51a8e055856f067a1bc45b480ab054623bc3518b608de3001c0eb827109de171c26f46a38cee19b45b982bf045208ac12282631abe063c01187348cff02ac33f4699882a1884309c4890776184a33fc0e50a222db233ec0e510b114b64a08d72846b) (ReplayFast.packedGroup 6 0x1de223cc45306b6101c2a784790b950ff62bd855a857715cc15d83fd0ab60cac19a890f0492078a2b9c2bb07fa3aa4460455b8af215dc460453f82d605bc055845d01ed0ff630482bb0af60a140c681730ef90aee30482bb005a22121e6ca9b143a091456a42eb89c205ac0b684e91182125c05882d1805a049a15dc609038213bc270832b09d20cd415d830105a2117c1ad83bb079a1a0c15b8ea3115e078c119890f0a22063c2ba82eb0a9a14fc1c3899f05fe26521e6c4e109d23a8c24b42d18576160405a889100110aee1688f4d05a220bc30481c109de138419884e906460a4c0c781e50a321aec3ec845f079a3bec1ad843707760d4c1c383fd0ab616f454d8ad9159a2b5415d8a1c8ab729d45488a81151a0aec50943fd947e16f451b42d18c120cc419182d107fa100e149818e87fb182416885b7000e05ac195833502de03d407b8263087e100c1fe81350316009c4608acd02e6078c44a879115aa1b5450e440382de05ac00380f7087e182407a826306560cd409a818b004e2304540817303c622543c88a8d0daa284a1fec16f02d6001c07b843f0c1203d413182d10b6e18140e084ef065613cc2748335026a009c46081e3112a144c0c581730f2210dc1fe85290776100c29dcaed09f62b82201c597056e1a0c240833a87fb0d441a983550a76156a168c99503ca18140e081a30646100c003833102d605bc46382930d3a03dc168817906620cac13088910ae215cc46042d1887e1abc32486b71cfa001c0b6816f113a1e44066823f081a0fd416883fd11210b465768ae905a22b82463c16b02de03d44c745b7955e13ec551440386620c8c06a8293133226c406a8605038213bc27082730b6e117c4ca8597056e0afc34189b508063a822dbc6090c0a267c13981c1031e0d6c0f283bb132a165c0d182b70d6e1a0c37b85b68c6f13fc31b489186560cd4487802703c520be15588c0903f02ac09346bd82d605b44178075103d184e2be8ec68c1305ac195833502de233c17180b10d7a22440f185b50a22243c75187070b0215d4119860901ea00b445389f513ce28244fc8613140522460e084ef09c205c40b5816d09e6009c72a806501d604944f688e513e91af646780b1038213bc270817102d605b419584f3066a0c8c03786050d7a224452d8a51118e078c013806511d603aa463c32305c60cac19a833114221384288890f1d461c1c2c085750bea29c452f8a69020e184e20b8612846713842748ea3121e125c11986829123233c46380b10af62654448899e8b730cac19a81e3004e16e2448c1c102e205ac0b6832b066a3aa448781e3004e019444888eb824a23961c38481056e162a467c1c106560cd446781350556009c0f1851109f215e42be88c714a2294c5368a71137e28cc139888c919f230475488c714da13ec53148c789fa13fc57e48c189c20cac274832305b6125c34148b7805a0222304c4e102d605b42748127092e182476348af89c213a424b8890855705ac0b6832b064602cc08682aa914f13bc27085811dfd228e0b8816d000e0192450ca030832279a22bc4e102d605b42748127024a0b6424b43af89e613a422b83ae8c1b15dc306489d84be1e4244cc00f001a26ea449c00301ca2b92448c68309de13840b5832b09e60c8c448405980b2078419e888b0b71224616d80b101d522160b8816b10f30804044460989c205ac0b684e9092e18240924877804621d673388d890e7000c0598acc840b39f437b820490b7215c38685b100c1215e214842d00c1212e2bd823890870ad4414c21903311d162ba8744904f065c0c6435f82f205ec0ca835e8f03135c2f446cb8dc2063c189805c8ba3095436545cd871a1d42239c17905d205ea158c57b0b9a174423982b0843b15ec3c040a1843a02822b6c92d0ad911be23784ad00c1204617885b2900702c478c47f98052074c0db43958aea09541ca47b3802620423d6c21911091e6625784368f270e8c1a7474385521d0a3aec2a50eb91d1e0ff84f0823700bc08d80088e8711d47a841f98f5a1eca0f7c1f903dd1cfe2c080b50811127e28b849e8ba315ec14285d08e6f1c646c68d93082e334a38cc7190f26335a38cc419082a3682378c45f08e20d5a371c1d104a205ea1cac325047509b61e88718841b09b41068394884315cc21084068c1b146430646d7894a11bc26180608da700741c6837086170b6c1858126876f0d441a7846f076d1afe20988ce8d5707ac2258187038206440ba4697802e002225ec4bd0da50e1628d8384870700d41c14523806a148a33fc139024915660f5853687c7157c1f1855883df07bc02e42fd92221b6417e8669843e0fa2328c21905ea078a327cd7909f635da326c4fd1c59188627e8e4c821700a408545af805224522b2c01511d514f630b86688a3f189476b4113800e044a1c1c51f0705148e28f87428a0b0754042449b8d6639ac363448582f205ec0cb81d8857b122415e441f8c9a193c2fb43dd89120e2c2c542bd857a1cda1d0c51b045d0b762b78ea6842315bc103ce6b08d208a448285f882cf09cc1ee41558aa2063a034c5110a89000e1f780b102aa014c001800d00d1000e0b3815500a60b7410382110e8e0e8420a88ef0236126c0018def09fe1b8a001c0030c36008464d84ff18e9000e00180150a66209a1d0c0b7123a))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc0b5816f0aae29c4023816106e21be430d80dd81ba03843e7416182d605b42408489024e02cc52f404787e605ac0b7822b10be1fa436280d70ccd00f6066803307e601ec198817102da0c8c54c8161156e059c1478a5704de070c10382b70aae01944e480470f2e00f4419404782e205b4023803f0eed081e270816b02da13a434183db0249070e0b5816d00e6007409388a31391059e06681f702c22adc0b880cd02d607d44f8802115962a6427084e9031e098c0b3849715721a0c24482b7040a23d20b3c0331ea5058606683cb0711033606681c30ef20cac19182db02d605b409284950556009c4c08161001a2672066c1c306560c8c16d8a9902ce1a0c039848102da05bc24a87011536271c066800d071a10343a841679532059c55581c3065613bc19884e904c210f450b84190b9212543808a9b071a271a0e1c16701660cac19182db09de0cc42748433038e02941308207158629e45658ab914360afc20b81c2840f000c5748af1150224f415f84190387091446b416786560c8c16d8331066a070c3bc88c1114602940e381670f6a000c4e4416789d213bc21a8167001a002c50d4167800e05c40b583cf0d0601cc0b381c100a60fcc53c8acb13e20afc008881682cf1a0c039848107e6081c53c8acb13e22ae415f801102ce12841088ac6840f1a0c039848107e6000c4fc8af11502004444082bf09421d3c2fc85d3040e185c57284f70a89071e15c8a9883870cac19182db0d0601cc24083f302d605b40598125092a0aac01382bb0c4e1a440b08a9914ea2a6c4f7838d0022399c732416185761a0c039848107e6058453c8a7d13da0e340088e6882c30fcc341848102c22b2c56e8a09071a2204483416182e205b415f816113e227d41c688a50d1a1e720b0c2bf07e61a0c039848102c2004433386610d6e1b143a686f3034a069c76f872b045217ec0e181c703ca12f43ec830108a62b62348c00d00163a4450d462786560c8c16d868300e60fcc4dc89c71392278c4e180110c4e227444c4627857e0fcc33386268c6f1bec76f46278d6e1b142ab81a71dbe1bec4df45d38726072c452429180560a42245c0b3091511060fb8440893f05c40b684f309d23a4c1d8849e8a7f02a429f449582d605b401a8495024d122e0b5816d091517260b6816f11b620f405c87f6892305ac0b684908ae70aec7714491805a0492245c491006a049a1f9c07b131d0b460a88ee31d260aea0a7c0990c6e01ec19882e506460a3c27785eb029e05c40b5816f1466298c5348a53013229b413985d309161fbc43288fb01b60d5447f414f86b201ec27784e10132053a0b1c1d502ed053e0b1845e826b0074348407b80f604d4055814e8573000c54f4135815601ec019813508ad00be0b8816b005e17220abc16b02da0b4203dc3f3057605ec0bb80ab05721a0c0ab816b02de03d41168aa3012a1a7403d86dd09f62aba1f9c2b902d605b401a881e860305c40b588cd10d201d43cf42b98efa0ae40568f4885bf05c40b5816d0ae60b7c180889f008220b2180c07500f221b215cc77d015a0c04039848109c205ac0b684e9066a0c8c0b782bb026a125c30e8f31005a009c14380f7040610fc3c78627081a0fcc27f8aed1522281c4ef87d905721bd23ecc07309021f621f9c3350646080c52f89eb14a226fc1f987030de61f62313c4810c6e297c52889bf0c4e0e1c1c6835314ad1f667328373077615ca3c7cad909fe296a3bec1571331180e7838260892b124424a87788b7313a42798701067a0ec454d82bb138e29d4240816b02da049441782b70c0616e42838545154d1c06013805982e205b43ed805900c9055e09a8156855700b4155466b8a361474417460b857601b224cc16b02da00cc09341b1836a06c424c45b986560c8c30582da88130cac1918683081215f416d453f82da05bc21180cc8a770e741a7449982e205b427984e91dc63b940dd437d9e4e199c24086c511e21a0a0abc0ab02ae14ec0b5816f01ea03dc29f8263087e1f64442837d158e13ec55d437d82ae088c29d877d02d605bc07a853f01ee10fc13187d9110a12643c5889511221054007878f07ea08fc38087091cba19dc11582b70d0616e41be866a8b7300cc2dc817a9123088c3c58a2d14523d2450e80e70066284a24cc26302d605b424c4885844605ac0b68f01110a12660928499024d221627984e90f1600d41a9889507691f660b7816b01ee10fc07a82630446055c29d816d081a0fd4384867704560adc09286bb0f151df629d80a30fb21df20abc53b02da05bc0ab80a3019a1f663c8840d047e1e3e0b5816f01ea03dc131843f1605055e0ab853f1449055e29d89ad015605ac0b780f502ae03da2cdc3cb0b351e2e01987788efb05b40b780cc8a7714fc29d477982d605b4195832311820b6c158c035024905560aa8f3b056111e61c6887c85630554754882e82ab0ff415d817b09f211e412a86bd050a0554158468189d213cc1da82bb02e20e441b786f90eea072c3c680c30d011dd6509800b0c351af615d817706620cd40cc4609802622ca2dbcad5143a21f455b44799d520ff415d84f902f6001c23c88c08ae705c40b585730b6e1824025877f00fe1e2a304c17102d605b43ba807f0ee516de0b5816d008a01dc02188188ae715cc02186bc8ae705c40b6878f0096) (q (ReplayFast.packedGroup 6 0x3b8c1d782ba81af399c1b6408585761f6a01ec03d07060212061c04b0ed101160b8816d02de023c3de80450ec9021601e80850afe037455b83f302d605b430e82e505ae005c013802d14f20aec34189c913e2071c00888810cce1be435b87d903ca0bfc0d1408581ba2adc01e83f301c2272400e8085057600bc4f8801102ae0b6405980a50d062ae450d848100163c9c2238099158d021606e8ab701c227240808059010a29e400e8a99007a0fcc0b8816515861a4428f8abf0722023c3c680d901ae036c061837d13e20aac55c416581ba2a6401e84ef02da13a40b7858502ca3bd450d843d048a0dda0b2c58506620cac11f82610352124c34182b70e49040606e808514f200f4198832b03962afc28f817b04c2184c0d44085810a00f2070c03d02e205b4451806d02ae0aea06ec0dd001a03844c0817102da01b40328029057503861c1803c81bb00f41c180e1007a0cc40b5816d06560cd419181010066055c08688a301b90406070810082af05ac0b6816481c300f40b5816d02ae038405281658066043422b40e182ae02941f982bb00b2059404780d701c205b40b784ed0e3d06a6052873a82af03840ab8165871a267a070c03900e6007407085b482af00f41f98157005e0aec047805901ae036c06c861b0df200bc0b5816d005a043430e816500060df42dc812682cb188c1dd8a8111b22b3202cc0590701023e0b6816f011e1f020abc03d130a06a40ab8a1d07e6004415d8a1302ca1be410a41a987e600f44c2801110fa186c37c81a90576084428f8a8d042a16da108c2bb07e6004433086b3000a19ec1088a7d15a6072c0d1804d00ea0e02108c2bb07e6004430d86f904222a2410ac8d91cca0eec24082df0d06079415b891284230fcc00880390d021b3430a41a9807a055e0b5816d0066021416c810d024a0754449408f82e205bc3ee80410ed501660b8816b02da016440e80410f0501660b8816b02da012c0228772808f00444c2403d82ae023c023803d03520b9401a8059138506a60ab8047007a0b940b8816d0c16270a0abc03d008e00e410881a905ca29f4047838d0b6a00340ab8481042a08d601685d8842b011c108803d05ca29f4047838d007216d41b886f9001a0fcc11a89ec82af02c417281570e7e27b420683f300221c7a0d4c2e514fa16d454a82eb150212240d440318062149a047c047007a0b9453c404782e205b40cd808f008e272403682910575011e0478047007a05c40b58215156e02c418082b113e10c060478215156e00f40e3801b1596066c1f9801106020ff42c08ac7157212244924301807a023c0e3804706010e060b8816b02da215440c80430efd0c061f980110036205c17fc1cb121e2afa15cc07f122508561f9808f007a011c30f89f10022071c00d891303ca0f2c10a41c780160b8c50d41c38af6243a047c047007a071c1088301011e200c4fa408f83360aec00d838d011e236417f86f9057219b439a408f8162006c0b8816b077626140ab808f0902079474581c285ff05c40b687a31156010441d42b983360aec0b8816b07760bfc0e588b7065613a44ff851105710c06108819b0576071c006801b008e0fcc008830103ca0b7c1dd899f071a21d2180c01b001a0fcc0088912842b006c1f98011042a0b7a15cc90f0a8a15d42d942b1805a055c045808909020eec0f28e8c838f08440e342158382205a108c51b079600d41c041c7833604060b8816d057601b44c040cd80f60ff44534047819a009c4c0803d056e1a0c02386ff019a009c05a80330916124424080730352267415d800d02020e340e186f902ca0b8c12a88a10ea1059644083f28203003415b80470dfe08fc3898581016a1a0c03983f309de05c40b68add13ea00441718255143a1e1456a816510fa106444081010e6617c42c941c3871a39920d4c3f314f2270c4f68a7d071a00441b886f905c61dd2066c03d056e011c05a85ac808f1a0c270816b02da13a424b80b1056100f60b5816d019a00cc01e8047056e04940598053038d011e0668033008e00220b3c245045e2ba2023c0cd007a011c070807307e6138427488a3016602940908003092e071c44c82150aae07dc52f40e1806605ac0b6803710e6049a023c03d019a00cc198816b02da0cac19a8323008e01cc00e8127114602cc06ec0030f69011e01e80cd0066011c06e800f00b23bec4dd40dd819a00cc0238367007a0fcc0b8816b01ba0e2c0708059138e155c11589bf0d8a07d43338011137103860668033007a01641f9832b09d2271c4ed827313be02fc2d9849e81bb00cc1f9817102d603840fa81670352037413986670d8a08a402c89df13720d9c01983f302d605b40e180df01b221bc40e80b9137602942298456835305c40b581a8838705bc0b8876b02d61f3c03a81f70fc1011e066803d008e098c0b8816b001a0e340d4c0e103ea0fcc0d4801100661cbc0b341a982e205ac0fa8984808f05c4066816b007a00341c680e100660d9c10383f302da011c0e180d90f06207402081a910a9070e0b8816d02de1f043b580410fba06a60d4818e81bb0fcc0b5816f01b9059e1f9816113de08d437c40e1806601ec1988323051e03841f98a5302c20054733404780660fcc0b5816f10be1fa406b86610de6011c0b0cab306e205ac0b684810912049c0598a9e81c3) (ReplayFast.packedGroup 6 0x102018c3cb0a4500be018802f02d605b401b8025090204a416c8045091226d2022c045134100de02382e5006600ec0b283f302d605b401284810252049c01b82b7014a2a6c33386c50452155c115872b079a296c1318ad9045e06d40c740458166018c24c40318062011c01d816502d605b4012848102520adc0398077011e02ec022891313290116012848100e60aec02c8165008e00ec1f9861b0df2199c35b816b02da04a40f2807500fe0b7c02280db01b20df40258a7d14ea122416b8a94809705ac0b68025090204a415b803b034a267c01d803d02e205b41b7804b010a1dea05dc03b02ca199c35b816b02da00942408129056e01ec1988323139a270c24489e312261ae416b81e5137e063c7548292811f260403b8025090201cc0b5816d02520adc01880470076059403d8331064626844ca891303ca07ac0aa89930176100a022c17102de023c061804481770094240807300ee0aec0f282df007a1664042c355069d01de018898480e700d41c1804080e30fcc00a8992806305ac01681710112080401886bc80c71204012404182d605b4195832301ba04a201dc0170bb205ac0b6801700e6049c01d838506f2074c15d403b80e605ac0b68017024e05c4031838506f10096012804100e61a0c15b8077007608ac0b5816d0082005c0398065824e02c44cc403b804a0104039816b02da005c09380b3014a02c434182b7087e00f41f981710d8a1bdc03880db10461e1c01d80bb13760d6c0a880650776267c1c3836a80e3177c0b8816f00e61dbc0b587d300e205b43e2803b010a005c0708604810b00f40b8816d02a2187c4dc407787e605ac0b780e301be1f4a020c02500ee10fc0b283f301d6009c019803505760d6c1dd804101b6021402c838701ad02160b28e670109010621f835b077603ac01a8033057600b4013817102d605b40b7810d0f761f4c3b387c9024601043e689b9138602140ce831c821b10fc1ad83bb01d600d401982bb004e05bc0b8816507e605b4071810d0eca1da430d86f9010a012c1b6899e821b00d41ad83bb06b200cc15d802702aa26040b7803d00f60cc40b684f309d20c8c08687bf008a0a4c1da834b054208ca086c1650086035e06b899e81d710fc1f9810d01b6037c465814906620cd407582bb024103ae260807b09c20cc40b5816d065613a419182e5042a1474147881b10c6052c05984970c0603aa0a5c21505ca00f41f9833102d60cac0b7845702ae10840a58261017207e20a4c8c906b601ec1988323029e063c0a482fb05ca1474473414f877607dc0a7410d887e0434465874107761af40a4814f8aa600240b283f300f613bc198816b06560c8c0b780b1014a20bc783861b04c2083437c829303f20dcc1e6414980f60cc4191818f02aa064c0044121833205da086c5d9087e232407040eb86620cd40cc817881c3038429088b11e0e07dc0a785ee81c30b9403d83310646081c070866b03ee09c414983e30b8a06a2070c2e507e601ec198816b064605bc147800902421f4c07187ec810b0dcc4e64077846a011a012c077004a122c01e816d02e2054430f80470c5e021203bc0250916038404280730b350096012802f008e0094019816b00ee05b408682d90d0601cc042402580ee05ac0b680eb004a00b42da810d005a05c40b5808b0776268419d899e81d701dc4c28995008e18140a482b701d505260b2861b0df205c40b580850926267c0a48373122601e43c341498c361be415c837281d718140238683092602160b28f27134101de11a83f3007a01dc29f80eb016612640398033040e0adc172804702ca199c362808515361cac1148ad9079a114c21040858166126403980850de601cc0a4414b8066081c15b82e5008e05941f98a170cce155c3628825141d03ae4cf8605008e01dc059816509de13840b5832b09e60c8c30d86f902961a0c07582db0b0226544c08e650722243c4d4414b82ca011c302861b0df201dc0a4c37306e20e1c1dd803d00f60b041ad81a106a502160b280e10cc101de11a81c702e2138404284e9092e08c40b6804700ee07d43028e9306f101de0b8816f0ede05ac3e985a707e6052c0a4807700ea1ff43f183550fe615342aa8809101e18f43b08727041e142440585bf035107d60b28f2713f1071e27084e9092e08c40e384e109d2125c34182b707e605ac0b6832b06460b6c019821501c2267c0fa80bb1342266441180d91ced07d60b283f302e205ac5108a1705563c9c1378021141e07d44f3408589c213a424b8683056e0fcc0b5816d06560c8c0b7880110f6211406c808505b600cc10a82ab017702e405d82108557288473b8a16810b05bc40083f302d621ec06c88fd02da21140b887ab0d0613bc27084f3010908c634183f300f613bc270833102e205ac0b684f3064605bc22f87ab100221ec42280d911fa0a4c042c231045a0b94075879111c20aec05c88bb008226ea012c025005e0212148c48906e1085601e853f014a115a0b2c16502e205b4749803d02a215ca108c9a11cfe26620d4cea7035213e20e3c9470e0e06a628d815482cb2604005816505c626220b2c00b007a26944c484fb0a7e26c475480a50f163bea01ec88b007904060588f4881c30fcc0b8816b002a011c0fa8992808f011c1f940dd9136049a01ec03d02e205b427984e90762))) (q (q (ReplayFast.packedGroup 6 0xf6a180c26f06010c46227804a861318fc378430589fa304a181c02303490c0600f855885ff138c27583b0850f0974023422d891e012a0f4c70f045106fe246804a821b1474152822d03d204340df4215850e15ec10a84f884ff0a2c13f804682271ba473e86a2805700ac089800880e312dc03888f285f70e2c02042eb89f634da022c38d00890b3e167804685d302fc1a941f785a608da01dc03b01420fac1a741b585061b840da804682630f241e180ed03ee01941a9404f8cf639740278349026218ea172c2e5199a355420a8d6485cb0b9466484191aa50b9620b8413198d03e605580f885c70b2c30741559752000c5df415182aa05446e842df8162009216dc00b16310b661cc804a85af2d840088b3285a30f0c2dd42cd84be3a444a288430b4106ce17387c70dc206ca15dc13901950ac60538253056106e61cd839907920194251804a836716ac02341af86c2012a0b2c6171cf639ac28c85770c7e18343078481056e1a541fb416189fa2e42043c4d3010e1ea2051c25701460a0c12981a8829700ac031411787a20582061c0350185034e30d850a817b12bc21940a984a63b9a000c00d0152059405e800d01a606bc59084130462045c10e8b1b0152000401a8b1f0d9e0e2c592826b1656122415f83f71cea052a0d7c0270151059601380331631045e054800d022e02a4013800d0581045e0138b2281a702a4013800d01522c8c003833d02ca0b0205ec0a9000e08c406981af04be109405e811701a106be06980a9000e0cf45e58165035713ec5ea40d3815200340698027164d034e00682bb164202a40068231128a0654748800704be0b3458c81ab035e034c0dc81b304490b36054800d1646001c0128b1b04623a440e082cd163e13ec35d8b29165624b415f83dd16490b361d082c189f62ca215dc23104be035c12c80a9000e3a4402a87470ead0ae6129823b056301ec11c41658af2114c1ac816509bd0aa63708046843b094c10e40a98152000c00440a98462002405380a905510aae0538024844b07fc1128311031d0aa60298b9c85430004147c2bf0e4908c6147800f067a099400082a916ba0d6c1ac865707760d9423b847d05562d3415085d104622d640018413001211240158b5085570cf41328249067a09940298f008553003c1548003046215f40728ec716ad0aa619e8f0104c90a3e147833d04ca114c11880031e010a3e0078b5b04e313ec5aa426584ca003c0068b1284cb2d3c0058b1c849f0a4c18f8260846b2e9c118c00f16a507c64038315046207c4162804684630c5440381f1008e094434f8315100e07c402382510ce60c5440381f1008e09442bd83170bea131c1188189046702c411b4231900e07c4023825102ea0bcc0944051849e0142115c4530816087e203835b0cae131425285630095085627b893a842311fc23d84eb09c63c22039c30900e5037617380dc837b05ec2a2823f0a79052e49480230b1606941a0814a826f003c181408d87aa023409b852a837700cc0b1c51703aa058c0de81bb041f05ec1fd8213036108361ab835b06c6116c0254207856606620fbc34f06a20f7c07641f586ae07ce1ac83df00ed07be09984de83db13c4144831301e9076601981bd03760b3416381ed008d075e20e8352804b00943a2403b87ce00ea0e3c1690bd215bc2d141b5831e0c4c2d580f501f611d4129810883630b9c1848046835305ec0bc82370f8601ca0d0ce6b1cf611a411483f70b1a17e2046c3d50119062e295818e823b062c0c6817902ee0c3408e419d806603320c9c04b08a222e20a6c14d0cb6017429d40638a360e7c03141718bf6069c31981e5020d05be23e83e1009505b622c835a82d7132c266855e82cf1b7c6ca416588ee101a0b0c3c50095055e228804a82ab1afc6dd841719c905464108dbe829f342441b8d1a829712fc35b414986520cbc1304127898a0d6a091c35b0cae131402541218046006c6064025804a0e5208ec025123d043601281ee821700941db40ed804a215a075c02506bd038e012846e81c3009442d40df804a1b5a06ec0250eb9036e012847281b3009436540d7804a1212069c02504c9033601281d6818b009408540c3804a1d4a05fc025084d02ee01283c6812f00941824093804a0762047c0250b0d021601281f2810700942ae407f804a031203dc025064901de012809680e700941744071804a106a032c0250665018e01284b880a300940284061804a03b202fc02501a50176012809280b30094041404b804a0182023c02500b9011631a84130ea1010631a84131d5d00f624483388077017c10d403783b6087c0bb4031805a0574429402f81ee0aa40844025807a05b40b882d1004a00d44cf8025006600b40b280470076186c37c803d09d200bc2798035076a001c1c3807b09de13841b8836f09020eec288835706b60d2c27c80cd0ab6102422f402582e205ac012807110f2011a012c025005e13cc2748031076a059401d816b02da120430d86f90cce1b1409482b7070e00dc02082d905761c140b5816d00c901060b5816d0902049c058803b0082058454d404182d605b42408129056e0fcc395804115b212245864041816202cc46080a5017e047201bc16b02da049c05880b302520adc1f98a9f127a1cac576826b118206c40b382288063009424080310b36) (ReplayFast.packedGroup 6 0x746044121824235ca201c00d080500be78d802e8847350427d8d3e883b00342e64403871a397c36940cf819e04ba1fec36b1d6100be061802e855b167415686a087b7003c0068bf4821b003458f402f821a00bc5dd802f079f13ec5da43a589fa38521b9c3731ac10e4627d8e2a86fb381c27d8e0286e713ec6ae434b86962d1a19bc36107490b0e19b8b9a837f2d340058b1a832730b40058d06823f057c079831f01b103de1618192805f043401740af84622ec2017c02f037e00bc057800908aa0d6426f856308fe0ff408f80f6850b0a145bc434d879e2cda1a5c00b16290cde0068b1a84e313fc310424997620034595402f816a00ba0c9cbaf001a2ca203ccb19001a2e2a017c249005e0f6c0fa837d06c2064a017c02f00f209c4175cb2900162d6a138c271001613ec5914249805e09245d7800117090926124802f050a0b0e27d8ba8850b00340008b1684f313ec5b5423b9bca13ec6f1416986b205a42e5421f82f220a40bd41d3825e03420abc4fd09fe3912017c10d005d04be0bc87ad02f500be01780b589fe110204bc0130d5501661698033012e04bc37184a8809b0074010802317b900be0178581009a02d40e98403043e0162047c0210046320a02cc27905021c54047804704a208ea026c02f043e00bc05a8403005e02d402c8f0102ae230c333861b0cc2194c35b86f9058600bc2c084fb0ee208e46bc804d121e0a12161cc7b181e35dc026802f0b020b0a02cc059005d055e0ab837318f50b0e4878da682af0bac3b8410383fe0e0203cc4230c96040c2d8834d02ae0d2a017c7f5005d013609a8391013a01e4026419d80222daa017c10d005e0b0c0ce4171877605c2161c4fb1685067659e802f833a004419b802f058606fc1da42c3802213ec5b8402f96d60b0c78e802f17510cde0ce841d002213ec5b882c31e3a0d741dd8337071a3dbc594441d80222dac1618f1d06ba0eec19b838d08cd06760ce83eb973e13ec5d1419d87d610ec0ce841d09f62f6220ec41d09f62e5a21dc3eb033a2f3c20e8b9087d704341cec39d16fd0ab615685a904c10cde19b8344873b13ec5c241f18d8a1adc0f842eb80220baa142c4fb1b5507c615f86c6836b0a140f840ad815a06d20d4c80703510e2600e84788207138c08142a58af60a9215cc0a70571049e261812684570e741f541d7814a0e22067c2ef019d06c610981b0809f003402741c7856a071a0dfc45506b600bc1ac410d8af202cc11540598b0200cc21d810d064900be22a837d037e192c01784d300b1040e059813d020501660eb8058890b2cd40088b6286131464260855f02d60c2223bc023003a306a239c0950de111be27f8dd688db05f411c44659d522dc222bcea916b5114e5d580e7175d11461c6871c889f13f45cf444d89fa13fc6fd444189fa2f321d7c4ff075d10f627f864c86930d246de443589fa380a0f9cbfd112a2fea032c3830a460f2403281f2886713fc60f442780262cda212c4891d1d108648886690db1107615f802305461bec489429584e6004414a441b92061f5a205c0231e4a3c5a204c575121d101e1c6846c853f144414f41f1831e15ec0f8836883eb07d41a7440584be19647598f0c81fb097c748843101f90ac62bd828503a508562b78431059902a62bd82b10151082e22e8214826f082c09b421f816a160422a821f09a9100e2bc822a87fb115405784048123056c0484305860a362a072c00301ca014c6f9437186e20fce7568f16805f1154057802e87d714542a243e789b2136c21b43e5848a0ca2017c02f01f50d2e1ac81bf81660f9c1f2834b06c606fc20243e7894e12ac20242ed82920bb40f143e384321ab21f0ce2f1c52186471543a5874a0d3a1edc41d0e190e6e27284eb086e0d361b0834d07be16ea188c459062101fe1a9807f06a10b661cd82d8879f00345884277801a072c13b43b1801a0e4c1d84277872609da1e6c01f112d09de13b834487970f2c27e8594879724dc6ce4301857e0c021e3c4fd1a0d0f0e70784fb1c310ede27d8e08876b13ec5d7414f829e0ed470584171c2d0ed620a87e48763119404e43af89fa384a1d0c4fd1c110e7e00380470f96035a1c0c195032e011a143c195032e0a1c06b416f8e2a0d641ad88bd0ade08bc1c0854f04fe172c12e85e102de137c316842b0b450a860bb8179038208fc15043059b2e12246c64239860a08e21ccc4ff18890c1627d8304872b13ec61d423d8826111c2ea40cf81920ffa065c4fb189d02f606780cb0ac602f211ccc0f09fe312a0e9c23d047106c615681b0805300a40e984408713009c33f4385803e15921c0c75f031d018e003806286ff0db4003835702da01940258ef706fd0df61b1844d06b10de60118489040a1adc362863706650dde6fb84fb1bfd0dd61ba835f802a0d7a1bacb2f002600445af4373802234c21b6c36309450dae15984e686bf004459843558156355a1a4c4fb1b810cee008801f05aa128414a87090cc6220a19ac4fd1b790cce0118860847b06cc11e4331908e03ea195c28d01f50ca615f861903d10a9611d807b1095093e152824e80631374018424d849a05ea054c0a701510aee05282ba83ef02c40fb432581622222136c51904d90c8e05580f6863b0fac04f424d86a6093403443179b1636e4066c00701990c5625384c506ea)) (q (ReplayFast.packedGroup 6 0x12602480a900f204340c381850732008c129817b038202a4053838d009e1abc23584ff1eb632d20c3c187009202a42364187821a061401180790092094c0bd81c1014e0e340c380a9085209c20c3c4e90781061602480a90295043602480a90a5a043403c8049015210cc129817b0382029c1c6801d030a122427486d2830b02a42148186821b0124054893e80f30124054841a809301e45d0842900f201240868b9d116a2c6c01183d4821b36dc6d784ed1b62305404bc489083901e60248079021a06145938429001a0e347ad802303d632fc0cf87b304de1594354809683d710445a0419f997e35bc00984ff10ee067c7274185885238cc61c800d08223d6c656410d809201e4214810d030a07ac623843d030107ae0248079021a0614214800d178e060601182bf091a0afc01182a30302244a0c2c4291c4e30cc15f80530d2e00342ab8d5b09fe104449c8e24821b10a4026817d0826043401183d5034206147ad8c0704920dd45f6826f0a1d061620981a109fe314c4808023082606845f680130309068615f84891e2e068438486b50cee07ac1994185849222fa086c0030852061461e8697057e043427f8557082230ec601890117c5061600d8487002a071c5b384290306061429b82b708f9121e00d800d01a501e65ca8079171d109e00e838d102901e6214804d00062e341d28c210d2e01e412143a58826081e00e8460809301345cd8f5b009a2eb400c8429009a121c0248c29185630c41038be0809301345d3804d074a0afc5d2848903421bd435a83c1034a012421384a0874b013421483a4890f013419a447d897600b4092813d09aa125a23ccea91c35086610c81e3064e0662231c013167510f60068b2088533aa405a441f801a2c8a20dc04d075d0f6675483ae879b3aa40a54097847e025a1d6c09302ed0db6006804f0009006623180188623146432185fd01061502180cca70826327a153cea908990a8621485b0842f004c59f42158c82085a026c04d016900de1d681e10d420fec76a803703310136754804c810315fc15c404d805e01340dd808109fa2f220e3c0131671050e1b688bd0e5a012a026c081009903f62188e910cb2251432f825f01fa050c0e3404d81860a840268191054e05f40d683010a2a0852180c16109fa2dac5cf830116790a9e0be80a704a605e410f82a705663bd47878508842b1304487872d0622160a0c3c4ff1bbd01360be81ad030e170c7ad82148033013400c8c848783122473242a1854214541dec72d041a158c2d842a182fa06b40c385c3012a08560be883909fa37546fb8e291c8632dc103c2bf0912068435a850c810302040be81ad0186085408d820684d31bdc73e8e650ace3c5a10ac237042a14940be818704d23d6c0be84fd0eda32546448cb918da122415f826f097e1f5a134cf5b08f1085604a820789fa2cf20f5c1811dbd06b67488945077e0864103418784a605ec0bc821f04320acc19382bb03c5054e26b85ea8223030c5da4081835a058408880810297030c21e4081822205f4054821502a6169c0c384fd0102030c7104081803e07ac15f81a70d6a39ac180819b0a4a05f41148411079a08fc150826902f6087c0e08219064e02040f1814b1c55061e27e80c31bd1054e27e80c31c5d020600f81eb034e1ad423486af0e421ac474380130c32106c2fb85350a62121c31e83d90ec21d8c33886790782054c040411183d6007c0be80b7030e044422684ff04e20ccc20882bf03e21ad437b8e7d08d213f41e5841f15f6122420d83bc889f122415f841a8223061c088823789fa2efa088c19102fa08540f5844f091219f415f83010776106c08885d6832313f45e7418783d6007c009817d014e02a4129802502f605e40e0819109fa13fc0d186b10d4e061c1318237056e39241e582710912106a20ec01d083906d640381b4873700bc1cd443b805e181a092c0ab024904162728104824310ec0904309805e0c2202cc0b100b10dfe168837e88c7007c27343bf84be3c32072c02f01c9014e0178052838f11f40e343bd891219f47328f1711ba0efc1de849d08c60d0437e441b88361ae228ac3a9085a0d4a286c1eb06651426053823689e71534294427984f22dc2278c4c9092d0ac605882b085c718fc17144ef9d522f32276cdb1082636ca274c04f0ddd006600c8c18821f12247254067875a043c18e806689cf008c394420d822e0832171c51305c50cee12284170675138627d8bba82b32e740018b9a824b056409244dd844a0a721e7c3cf17750b8e31582e289b70e3400e803c89ab131401844d38912370a266c4e509d610da265c25d0b45131e0418542835f0d442d8870d07a606ba25fc7e71dbd12f63458266829b001c0a64105804e0eac082445d81560a341c741ef81561a6c22e828d03dd12e65968011168d0f56209846081170f5404544b7977e12be27d8bc4895324b45e244a7805e2f0c44a8bc6894b10543ef41d384be074a24fc41508c112661358e34892b3aa46bd4493840a24aa248c01d09120e34201868f0079123e13f87d082bb1224102408b805a00bc286835b01160574378448d830a060c29b4391872238c21cac39518690c261ea83088917345427d8d1088f313f465e44679bf213ec7004045801a01121dbc3b71c19115600a8388888313f4690443b8046) (ReplayFast.packedGroup 6 0x144548216800b003c27e84b5000a1284721864902ca091415141718092382411a84631c7238dc20c86550931052e6fa826b1be5004e017802309fa01240c2814b1a0e004c6918d1903ee08c40b8414b89fa0614024814b0302385465e8e4b02b638ea0a5c14b046906860ab81a1005e0f3427e80491a22003414f8de91c4238ac1f08e2f048a105c15f81e8834302540ab802f08520682109cea9073106860be800d006e13f402481a119f207de6308d191a3e348c2278d1c834313f40c28bbf029713f45e581a1179d02560ab800d012a052c0178e5503ee08445d241f79bc2000c6f3414b812a13f427f81570092052c017821103ee11e470482131d523432109c2111caa13fc2608ea9087e176c1aa41f78296084402482131a0a343c26081f7087e09bc4a44213975a2e9c5d881a1882e06820a5c00d005e056472a409582ae05f401b84fd001a012404a8de9005e052c7148e211c5634447548417048a0ca4717409582ae3c6c024819309fa13fc01c8237012a084c6658241098209bc4718d22842709c4122821284e313f45e54213867a13f427f80a709de2f3a108c0531ca907de7b78cc6833f3dbc5b44149865e052410f415782c20d040ab819f04d602d20e7c00d054d067e0c984fd00922c8c5aa84fd0307060c5e7419389fa06160068b9e8307002c0c04157801a01240be805102920bb41094151808e15ac263412d84622e92080c57f121d031e16d8b4a818b0ad45fe405980162c9a028c17b02f2087c19387fe801b3a8c006401d803a2d4a012c17d0ee2055c3048398801b00340808049018a01640c180250a3a031c25881cf06261ea4023805104f607da012c4d90992051c0124101801a0b4c1f640c785a6110a062c0c509ee061203cc0c7021208441a9402585a602c4019812c8027004c596400d8202003200ec00b16410036006894103260074012819e803b064c0068049033e00746778cf309120bec67684ff038633c200ec01d0326067c001800d009200bc19f815104e2377472a8c8f004201e2138c00f0487000c00480170a65007619f802f001a012414c819f02a2064c1218c21003a0e3420388ad0026350c647802d1cad090e2448f17057a1c0c37986d3183a13fc0e18c1e833f00341b64193801a0cfc19a402580060092006c2df0019056e00783470a1501e600780031caa090c27e8271197a15ec00988b3121e391a006c6db001a01e427e8e2a80f313f40ad8049001a01e41ed81930036142c0a5861b041600546ae419389fa003461a4079801a0cfc21a400d82b60cfc0248023032601e41d0800d17fa34a40cf86f90092136c1a3843f0982318a1d0c41308c2300424482fb09fe2fec0e18bfe80f3008c1d083af036e01e21d7c023074210542308c508743003c20a84fd04861184626419382b60cfc02483c7032613f470841938446064c27e8e1509fa105c2058013002a213c004802d1941064e02484fd0325056e36d815b005e20120adc02f11a20cfc024802f02b62314017817d09fa0f2c61f820b08aa358a0adc02f074102260ad8088867f0cfc0b0436d805e23a219fc2df06da0cfa1ccc4ff08810e5e1d4824c86db082c05a433f86820ccc19f8191053e012427e8b5509fa02d45e58bc9082e18c411f82a581620a9219fc33f068313f45da433f8666012427e8b55179e0cfc00a8b6a867f008c435800b16450cce27e802f177d0c960e183ca861b05ec1f18178861704bc17782ba859b3bdc24b42c787ce07341a942bb87fe10041a942b580162d620c2c02705a61b8c1fc83250ff206141868046806f00dc14f42a38832164a006c00d185e003c5fe400d801a002c6854299907e305c0078bf284931aec5b742138e9605da0f5cea91c61079e0e083fa83af122443f41718cce1adc30d874f057e12240b88424838f0ea42158352836f0e3420a83f30781067e6948d13071a0f02024c02f014a3cd40244185839e05dc10981b6830700cc0e882c7067d012606180488273128433082bf0935012602482ab027213f46f8804d0852012409c84fd1c12067c748818303c204340e0817d1072388471d838b057e014c0c2858a833f23a409cc0491d22060c0f0810d0382097c214804d09fa13fc0e3819f1bd237f46f18df707ba0adc09c419f89fa13fc0e384291d2207840e081d7033e064415f83dd1791067e21489451d22097c026817d033e0eba0ebc25f128a05f40a5856f059a0aec7b78ebe838f3a440f0825f128a10a40be8dd7033f15bc10f82cd056a17ca09cc0a5053204e40eb842f09e1060e02489451d22060c0be83cb0ade243c10c4183833e012474881c104be01340f3802309fa060c24481eb0006071c611841f030107ae27e83af1bc630b42b782bf0a0e243c707418389fa10a40268c4d1c2a00340c141e7833e012474881c104be10a402684fd1b7a306c6ec8003003a12240e3c6d3071a13a20c1c44b038e000c011838d06da013c0c186af111d071e214804d1eb632920cfc94100923a440e08429009a13f47018c351bd238bc00682bf1eb600640e38816830f122415f82291cfe1b1437b83c106820602034c3870c2e01a20c2c481027304e4013830b0d25043612d81dd02f501267818048814f122401182bf04521c9436286c10dee1acc3a483c109060ccc2fc83d703ce0e5a03cc4fd1891)))) (q (q (ReplayFast.packedGroup 6 0xbc1da8154828f3c041098513011e0f7c0a381df0c560b2c2a0854901860cb47994147842609ac78080c3011e0f7c17f836502b610ea021c26b112a084c1c180431e063bec00b814702c213ec0178bb516462efc1ea8bca82c300bc5dd8b29178a0e945ea40f7800203da065c01104f1010e76388950426040428982ad04ca010c08b85450c56091c30085ff025202240a840439d8e225408082ad04d6084c02180cb028f0ed45d440f1815603c2065c02f03be09ac0c38895042617b402980f1032213ac29481650776098c0a380cb044e1b1433b86f702c213ec2528dd3188a0e3446c4161805e11dc1b7838d187e142c6244147805e2d640a38b5b03fa2d4a0a3c02f17de0b941038cc88197091425384151796081c0654043870609ac44a848b008609141c8404384d60e0c245838304d6084c1be802f03be3b1c44a8101055a084c21c838304d6014c0b080f103220e5427184eb028e086c0b2824f1062236c021879482cb14a40c6818f070215343d340f183be03c40c6819702c908b60c68103031d08662b8862511a6055a10bc2290d860c0a109c613042107c60f88b488423029c107c26b000a0e72083c7b10b121eba053c1010a2609ac35d890f042207d4083811d014e0d8c39687150256065c0ea805f095a083c799421186a60ea41d1811d032e065402f85b103aa012c13686410a723cca107c3110c86152c14e41fd89f6111c13986d516a9022618f830f01b100b601681fd01110826041838102ed07de1b0879283e3002c58b41cf84a6073c77a41d98c9e2dec1c681d9007215bc0f88ccf121e3a4410c894483e32dec01c8121093d07ae20a820683d30adc22241d99706193c0618b7b0082122424a41d59dee08b20e7cf151d61071e0618b7a837700bc38c81fa836b0e34201868f067106be24483708333066c090801f1caa2cc20b4cd990716367a072c0e502de22f40b4815704b21f1c32381ff0516047c18c416980523a9c072816f00322cdc0cc840d02d106662d185a10b820634328817a82d32cfc59d88a916710396014871507d213e40bc8197035e062429583c501ca153c03b816881cb0614014819901ca2cda0d7c18f0aa20da20ccc009166e06645a041a186d60ff475984a28333005c59f8b3b082622a401a8b3883270a043e84185856206120c8c4df10a210ea091c2090c220d6203fc12301be01fa0c3c1d50a2e045c0ec4173902205cc2a3416581b20cc205ac257010602d40bb408f92420d5a014c02f16762cf438a851109f200bc0c384fb0052019c08e8197011e05762c18143075209340ef808304fe03643e3864703fe0c62047c5110e0e2d0a014c4fb0186061c014808f02ca000c780815c82cb328c0da8c9082bb05740da8c9d192612445ef415d99820574657408f8a2208bc20487888053030c0c385110052023c1178cc1195e328c0aec49117d5023e1a682230a2213e401781871682160c59b8413110e044c33b8731011e05941458170811f144427c8223005e160c45e81ef018608fc11382290f36098c15b8617031a063c0b981ff0f5209d42a283810ad20cb417781288053030c01781870a2200a42ce823f0322063c13182270d8a19dc0c981991682104c1808ca5011e05720ccc22f04be328c4778c648327167411f81870322063c13182270d8a39f411180c3160610fc1fb819302de33042448cae832716742d587150a2213e401781870b060a2c1cf8f0083231a840f0859d0a2213e40ff8381050e16a413a83a709e5061e1358185968613ec59e418384b6056a0c0c173023905d604e8b10822f065c2d58174820f07d41b18361023a065c28a80b5009619140ff8117020d05c60bc817b03be0e020b2c17902f6063c0cb81ff0105058620a85dc81eb3c54084404581ea03ec42082af0089056e38a8747008e09f40ad40f184fa03c20adc747070206320a4c21f029209840cc83b282af096414383ac810b021416482ce81e30a2404140b58702020c17b40a78e8e04741de8197075218a4041854480e313041f88201061202340788e5480cf071c12c851103ea1cb41b18715009622e40b581ff0106243402340498496083c0bb4015804607c42448268801b20ac3db40058186012427e8bb5005e00140be801509fa225400680a700e200dc2ce823f00cd029e0dd800d09fa13fc0ad400d800a0034496844c80cf2efc5c88bcf030e2ea200ac01509fa02d40c985af02ad005605a85af016a00e40c98f6f09fa2e4427e84ff005e00140be8bc9177e2dac5e684ef002a019c5e784b5047e029a0abc0210046001464482111b7a0cdc23783d302ad02d60c9800509fe13f405a82dd02b72c8c5c884ef0305055e05f81ae80cf15bc0bd8067043d0256011828e80cf178c4934005800a012602484fd16a900160618004808b0acc0ba4005800a0d02012c489008900161388005037610a40c98333048a105c27e81910c622f22002c0c3000a0582009c6a103c2019a002c157009213fc27e809503420014688802503d601240968013048a3dbc65483851ab90096024800d025a009467b8c5d0822345a012c049025a004c65484111c5d004e017800d1bda3784649815b1bcd00160d0809502ae00bc00980050092084a002c1cf001a008c27e84ff009205f40b883d9000a167435081490e95001627e8835004a) (q (ReplayFast.packedGroup 6 0x8740bf40fd99d613ec1588cf080d7009c0cb81950702024c09f806a81f7005c00440f588ea03d2062c3810759016602c80c481bb2c8c0058b54819b00146be407b81ba01ea05ec1810b4902ee1408090815f09f41448046808b3bb4057403380660022001c003008902ce00181988163000c0e940af800602f2055c00301fd029600183308143000c195404f8006013a04cc00303d9024600181a88113000c08a408780060e3a03fc0030ead01ce001813280df000c07d406580063d2a031c02f033d017e1cc88de80b70c840444053912a03f2024c00516f5002600180088063000c78c401380063c02003ce550007014c0018007000a004c5bc402d9d523652009c005000e02ac029801316f6034402d40138092004c016800701620dfc03182d102620214018814880b70014003802d16e901260168007000a2dd4002800700a605345bd80d1015500c61bf81b907920ba2016c0130132001c00280530062030c08d85af16f60d7c42e80a503e221ac5c3401380b6001c0028b84800f030c0528049019a001c02d8bba800f016c03280b100620354024802d053a0c7c0c78307061e01fc09482bb000e004c029811d032a0fa403280b100620354024802d053a02ac5cb80150f4e2f62003c065016200c406a8049005a0a7418f818f060e0c3c03f81290576050400380bb0121016e27d805e805b0124029805f00060ed402d842100a60fbc01880d5019a01fc02d811d005a06c40ca8197018607fc1c0825d02a9016e01880d500a60fbc0398049032213ac29480870a9a138c08e802d0362065c021806f00b605cc18a812880df0474037802c80e7014c1f78211028d00b608e8103023a065c0bd8073063e07440ee81df05e6019403f8049006203540168edb02510196029804900be000c1da404980a6000c066804900ca2e2a037c25d02050196037804900a6000c05280c31d520192037c049014205ec0e080b3031e01bc17e80af0ade012402983ef0062035406180e480df079405b811d032a065c018806f0022007c0d186b70cce09940ff839e816705ec057856f009204740ca827f05ea132c2cf85630b82137a050c0af023a065412e80a0815f030c7548105016e012402980cd0156000c01882fd0166047c08884891c3a02bc19d8ca4823f0014029800309a60c5a059c04905fa041402980cd00062e2c0298003022202cc5d84111816e02ac029800300623814096833b193d04160248053019a000c0618ea9014a3394032cd031a1e12240594049819a012202fc05f02210126061804880bf047c02f8065020a03346eb410580ca0d9c08f8053000603340248dbc80cb0d9c08f805f00a6000c0cd8ba900922f3202fc00516fe041402f805300062ea45e780651769017e08e8197020a001c5e7805f1722039c0218bc8820b041408fc00516fd04160558053006209cc223810512920442082c0cd1721030620b83e48167014c05582bf0046124a055c0ab01622e7a055c0ab019a02c402983ef02b213f405981c7016613ec05880c3009237ba059c0ab016213ec5d183670093014c1f78ea9009102ae27e80b116ed014e0598053011b00145be405380a6033405580c3011902ae75484b6811b12dc024c049023a065401880d50342050c0a38421011a10b4785825b0143123c1c0408d823a06540cb807f00620354082830b00ee04a4044815480ef04740ca830d01ba06ca024c11d032a065c0fa836100fe00c406a81510ada03340338143117a10840b7810500ee047c185818b009204a2029c0b1173a014c5d34085865e0c9c0f183fa80bf03042908084806302ac018805f00a62d9202fc0b1006235140018124806302cc002816301860dcc0b1808d00be35b427d8858805b07d41b0807f023a0294058830b014200c4094802d010e0a7202fc1630296108c0ae81630296023406180e71a6e059428c86bb0e2a047403f8225032e017c0aa4165811a02c428c820109b9058e754815d81622d8c0b1815d16d1058e0618b6682bb052c5b9801516c10556052839f06160b1c27a4151877e196423f83fc829700140668b5e80ff07d41b083631dee01fa046c213000e058c0468147921e04740cb8715016200bc033815c811b001406180b116f634b46958d39002a051a038c20107e201c414f808c828f02cc6974125805e3522068c02f01a22de400a8b8704222e040738ea91709034619e8b79000603445c08f01050a04942448155170d04960018f01162e0e34011820505c21adc3628b830d762e1c15f821681a3000c011819b0a4a22a42068413082a2e0c5a48e9104be0024068805503a5010e1078101024a02cc109804302b1049609281470705049644a810102a2077c1358165024a084c292804302ce011c34b814a82cf065c08e415182ce040413581250a0a05f410985130a4a05540a382fd0032052c08b815082970bf401782c30e8e12140bb8de50296380461383d51bdd05de01784fb1be237e46a5823d1bc5059e289862b028e15120b2c1db032a05da092c1011e06009c0f086a10b3a0fec0ca805f02ca098418f813f0f9604941f882930aee0b8a0b2c513043105860f081bc82ab09ac0aa4031805e00c4239835a82ab030c0aa8043042622545bd8b8302ce00bc1e583a50471055678080430426014c5bc4043842609ac021814700a6) (ReplayFast.packedGroup 6 0x1404540818002003c040807f000a2e1c3528b83074a004c0dd8c10810300140808b8680ff00bc0464025804a01060618048804b00bc002807f004a00040408bf1009a334416f8b830e6e1224020838701020bec66d851102c1020600780230d3100960078489000200140db8025012e1b4c00e8cd11706103437a808104aa18e423481e90d1101fe017800500fe00bc002800105be1cdc017800505be2e0c192802f0002001466b83671b3e05a430c873d0dca1b9c32e86650a5e163c2808d9c811f00bc5e0838b1765003e019800e80a715340474007823a07d4003871b032e0d8401080990f020e0412e817b01d602f405f875b08b60c8a003c00700a501ee08e8197032a1f1c03d81b301b5016e3ad805b02bd025614182510465003e0028b9109f62dd404a8b89001e2e5a04ac2b1172d022e0168d8481130004669407f805a360202bc2d50e12015a03bc80701ae094406240578df2015a030c25101210116041826b072d003e026800f00c20bf2010c69b0fe21c6c22e400f805e003c0268045018600740198001171a2e2c5c78b33023a07d40a1872d00423aa404f871b1732117424482d70dda0b6c0ee83ab028a01b2007c02f0186013400e8033067a003c0f78b8d171e2ccc16b840e80e30b9c06d40579e2e159c148401d806600045a5802f00ae00740008b5316aa005427d845716b90186038842080af00040618b50803b030c0008b51005e00045a9804d003a00040098b4f00460bf402b8715000212e4589815b036a0e94248832709022d640308b5c80af0004213886b0e2e034c600838b03e50076000801d0026099200ec001003a3aa402b84fb0026037202bc01305d500760008033003a004c063401d8002030c5a8802f0002015c009801c80af00545ae404d800a00b602b8b79005e00b45c38033009a003c03b8d75082a030c1218b7a80ef071c017802d170e0134011869916f901360008b48805b030c5bd807700fe00b402681fb00862e02016c057005a015c385407f805e015c00086bb0e6d01de0178b7c80af015c5c18077048a088c00080c316f60e747548b87009a02540f3814880ef00bc0008033199e335c0618b7b002a2e1c754805e80af022c017804d01862dec00a8b7c809b00cc5ba403b83fe0aa2000c0011e062c8c27d80571e0600ec0008b2903de0132027c48503de2e8a026c7150342011418f80890099011638a827f04590006019803b00022e2c05480330002030c5c640018072015c01d8715000207bc3ea804c8003000402b8efb018600ec0228017047601dc0ad874704b604ec05380b51dea158c1bb84df03960e4c3a1804f031e1abc4264077805e00ec02b8045047600e41618f5b1df6005c24281910ac602ac23380d300ed011601788070556028c1298044809b02d4019807f0099011e39181a6800300bc1118057007602c4000890f008602d40ff818f051606442c185630155000605880010072015c0198efb00760bf438a801707d201fc023831f03fe1e9c0f1818f166e098c145817b047e02dc0e583c2816f00e407b888d1c3e0a546ac407f80660c9c0f18116808f011c12d813b00fd02c6017800100ae00ec0f7815b0e8e096c09d80a7016a3bd4206856309be10fc3a1818f03ca0f0c04e86b71cfa0fd41db40ab84b2097c7768f0a8003030c02b803b05fa01dc00080391df6005c01980a916722ed427d8bbb03de2d9c008888101a6221c5dc840d125a02c2054c0c300ae00ec17e8077040e0e942138491081a029c0ad80a100222d1435d8b40814f096c09d8296814309245b94077805e015c000803b17662efc59d838d09f61fec5e281ef16d1015e002802f00ae00cc03b8d75018607647818c0881171aec5c34077805e01dc0618b7b16ee03445be40818afe15d45c38025170501de05480771e0608e203bc1c7005e0b7c5c1825300ae02041528b87004a0f2a02bc03b000a2de202ac03116610136026804680a700cc21880530161013612d804c807700ec01fc257023a065401f805508b205b43ad84d1098a028420281530b9e01ec409827e80ab07d41b082a100a100fe01f803b03ea0d8415083d100a3012c076813d0156060c14b403f805e00ec0fa836105423c0c019835b007e117c02580ed0a2a3bdc1a9807709661a140748128809b04bc03f403f805e00ec12b835b08b61014261875b018607d41b082a11e0600cc01f804d0b06243c03b81cd0252033c1a9404d805e029c02a403f81fa094c07f81ce8077030c0268b7b1e0600cc0908057067a06b41508b83019202dc054808104a60ae411c85e5170e05e40bd8051043e13dc24481c10076076c28a81f703be0c8414d8f150116080c1de85b3009608cc77a8b5f06ea05ac18d82b7023207e440b858b007e041a064c04d073a01345bd805716ee00cc5ba801500df3aa45c34057805e01345be40558a320852003c10d023a0cdc1c080e100b6001c22d828900dd001e003811d03ea0c741508efb04ae01540c0805701563b2403640578192015c1a9405582f6015403f40fd84a602ea05bc0b701fa013478180a904a6193c40380a300fe02ec07fc0b5025d03f61b3833501fa33946b8821d069103f607f810301fa333a081cf0304a61a7c16f8105043a040c27d8b90820b076460441039bbe307c0128dda81ff00bc674836d1aea))) (q (q (ReplayFast.packedGroup 6 0xbc403f400387f6005c001817b045601e407c84cf008609341d483a3009611c4085401b803e05ec1fd801b063e01c400cc2ef0031006e1fd817b002e006c130401f802e07043688082803702640c74019806207d41cd805b06c6007c0124017806204740c4801705020a0c03b80410031005e009801b0086005c02d811d03120654012802b051609fc17781708057016c0218025053a0c7c00082ba803704740c480170033016c00d4017823a06540fa831d051202bc00b811d032e00ac0fa4017800e0a3400c801703562f2a00cc02f051a001c0218583121d005e007828d002e006427d8b2903962f4a00cc00f0d922f2200bc033005e003c000830b000e00641468009002e07d41b0836300f6098c01a82c700963bdc09480f306b60eec01c84fb0b2e0afc5e48045801e2f3c07383ce80730f3c5e98b29026a12f45ad402b86c20d8c06b809305de01b41d5820c804b00bc004807b006a04a409382cc803f0754094401b806604740ca83e903ea0d841b1807b031601741e8812900a20c2a00cc013003200cc08e819507d206240fa836106c601ec0c5805d07a20144185812900b60a341f54019805e04740cb8043121e019c2c1814305160112006c01b004a022c006801f00320004017826317822d4c0158bbf00722f0c27d84a8807300bc09b8b9d09f60ac45e2402b805e0d741ac8bbf005e243c2e384ae803f00bc00780190a4a007c1ae835906ae03cc1dd808f005600e40e58393177e030c38a8bb306f6026c1f485bd0a061e9403a88708057000400c802b00ca08c4027838b0ff6018a00fc02f00320004118801f00262c82027c019005e004c619401f801e00bc1d8801f072607942b083450dca1bcc061852b077608845d940198186006200fc277001d00660078001003e00a400c8cb718c2023465440198066000400f80130032061427d8053001e00bc00f818504c600041188867009e23bc33b822704ce3b7c11f8b4100d20a342b780e480d31aec6604053803a316a00fc01f00a60a0402040538186014c00f8069082a004c0218263000208c4443800f082a19dc76f8bbd040e2caa029c069000208c40298b9f09f6013a034c00100d1014e3dc800e803f004c061800f005e007c000823100a6201c1588283024606442b18ea30ba201ac0ce883501a61c440878e2a80d713ec5b88bd516522d6c5dd80110711014e0358053051a003c04b8b25163e0234589409780d210541038bb716ce00444a6406b96462ed40f58b5480a70b040348415040e1382006c0330116009400d800100a606340cb800d031e02940f7831300d6030c00c8097013e00cc0078019031e079405081a30582003c0c781e5013a028c1038bb6814319b427d88ef16b5027e0c781e50462022459184511769025e01784b6810300bc5e2400d80360094045800100a6063c0f2800d0101023e0178b3a810300bc59d800f04622cb459f84a500261adc0ba400d805e006c012808b000202040068485011e2d3420a8b9c811f003c012801b000208c416a86eb0e12022c0408739014d0036017800f000208c4029800d0b0a027c050818f03ca025c5e081cb011d0286007801f031e07943ef88870d6e22040d382bf0141027e007800100a608c40c781e5003e02a404180a3011f023c04f40a9805e004425c841516d1027e0078231013e220458a40a3801e00bc0e58bc1082a2d5a04fc02f162623bc590408f831e00340ff8156801b00bc00780010102014c04f80a30152023c0a781cb00260032047c18f03ca02ac017800f003e02b45e08b5316d2072c008887d0056019404740ad801e007c11880d30a16044c44084b90cea19b433b873116da091413387eb034e07140e4859105f203ba055c02f001e08c45b78b5907722f0a054c00f003e08c424280a701a62e82053c02f1739028e04f8053001e2cfc0e580131621027e0178001031e079411880970eaa03ec007802f03461adc3ef8b3a812f003c0178231003e020c0d1801109721adc2528b68810306340008231012e00040c68197014a020406c4097832e025a04cc2510075025e007818f03ca061400f82b10076094411982b70196244a041c7a1001d014e413890f031a13dc3e88083070205c42d482f10a82014c0c7408b85fa006a044c00f164602745e44069803a2d32015c02f164100960008025005e2e9a012c01b0112009400e8cf4804b006c015808b011201a45cd8bab012e2eb4012822f0a322ec204bc00f01823aa45d8408b803600ac0448069173600945d88453001d02265d482b107690206162809480ff02b4130402b805601a60618ba4805700ac00d4041900e05c41288208805700ac02080bb02e10106015880704a2064c104402b80862ec45cd802f174e00961bc800e8037001401280410102001400d802b0b3a08fc03f82290d82010c007802f16f6008c6cb830500d1006e002801b000a01fc040c0cd1b1e13ec0e18d9480ff003c15f80431b2d006e00d802d1af9006e017800f000a030c5bd8c0b0036363416f8b830086365c18280690e06075c0444069805e003c6c686b30de61d240d283c10bf2070403440418082009402680cd0db6003c01780051b221d640118d8d05be000439b81af1d46365a012c041000a00945c38043004a020403f8001001e0014045804d19a2023620a81fa8117) (ReplayFast.packedGroup 4 0x1c0bd825d04b200ec0c74007802e0fc40198003000e002401f805b00ce1aec18580248013005c00182590fa2024a001c001002e000c0c7801700c2201c01d4003802e0fc4017800f0026002400b800b031a065c00c80c3002206745cf8bbf176a000c0438015179201145e64011805e003c004800b0186005c0c6819700320044009801b0006021c07c83cf07d610fc00e8bd517862f44073801517ad0076007818f03ca13ec0408b29003a2f4c2f38f210139006e017800f090a2da45b384fb002a11945b9400b805e003c0148b4116762cfc5968b3d166a030427d8b451d522d0a004c009004e002a00cc71b0cde0d42005c017031a063c0cb800b01320242005c00f002e006c0c781e501f6006402c81bf01ba13ec00e824505d6002c02382bf1d522caa00cc0d5002e063c0f2818d032e01ec07d8083038205ec00c8260803703ec00d834b01ba13ec01082ea803700cc01780170036000c042801f06a6103433780f908ba10fc2508e7b07ea12da00fc02f003600ac1a884cd0956007a015c033001e006c0018085002e01cc0848f6900f611743ad80d905b202541f581390056003c1e78b29164a039c595402b801e199c35b818f03ca02745e984fb0111000e0788002803f00bc00b83e7025610dc085847b01f1000e0bd83fb0006)) (q (ReplayFast.packedGroup 3 0x14001800705be235400280030059001e0068003000a001c005800916fe13ec7518005000600b46c3400b805e001400186868013003c0018005170e0d4c206834f06c20d8c0598049001600dc12681c108923c5c38187090d6600240d1861b00fa0152005c003000a2e1c007802f000a0124244840d170602cc22483bb0002017c1a1835b07ce1e6430c863101ea037c071880d01722122004c003000207c2003c00f005e0e1c002800d00062e0c0598049000e0eec1b786f51cf6000402688d500be0f2c75181d7170d001e006800f005e0d6c21f8387000600140598049009a23541e58ea3007a2e1a001c003002e) (ReplayFast.packedGroup 1 0x340018005009a2ddc018800f000e082c0028013001a000c00081f10012030c024802316620dd402b806e801300bc002800d00062df2003c0c3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25778 : (runProg 6 (evenMask 217) (s25778,get4 s25778 0) p25778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h4 h9 h50 h51 h57 h66 h67 h68 h77 h82 h99 h114 h116 h119
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s25778 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5042,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u119 Z1193 119),Z6152,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2115,Z6916,Z2115,Z2115⟩,⟨Z3138,Z7730,Z3138,Z3138⟩⟩,⟨⟨Z326,Z5307,Z326,Z326⟩,⟨Z1397,Z6466,Z1397,Z1397⟩,⟨Z2295,Z7107,Z2295,Z2295⟩,Z3393⟩,⟨⟨(R Z590 u4 4),Z5696,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1579 32),(R Z6672 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u51 Z2633 51),Z7247,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3697⟩,⟨⟨(R u51 Z954 51),(R (R Z5954 u4 4) u68 68),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1920 u97 97),(R (R Z6813 u4 4) u68 68),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2939 113),Z7581,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4772⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5067,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1247 96),Z6206,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,Z6981,Z2170,Z2170⟩,⟨Z3181,(R Z7797 u116 116),Z3181,Z3181⟩⟩,⟨⟨(R Z405 u68 68),Z5436,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1431 32),Z6508,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2362 48),(R Z7131 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3460⟩,⟨⟨(R u77 Z663 77),Z5749,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1644 96),(R (R Z6724 u4 4) u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2725 113),(R Z7281 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3810⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z6002 u4 4) u68 68),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1960,(R (R Z6836 u4 4) u68 68),Z1960,Z1960⟩,⟨(R Z2996 u114 114),Z7615,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4867⟩⟩,⟨⟨⟨Z261,Z5164,Z261,Z261⟩,⟨Z1310,Z6268,Z1310,Z1310⟩,⟨Z2193,Z7017,Z2193,Z2193⟩,⟨(R u119 Z3251 119),Z7831,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z491,Z5501,Z491,Z491⟩,⟨(R Z1490 u13 13),Z6552,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2410 48),Z7172,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3557⟩,⟨⟨(R u77 Z706 77),Z5811,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1730,(R (R Z6745 u4 4) u68 68),Z1730,Z1730⟩,⟨(R Z2782 u114 114),Z7341,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3861⟩,⟨⟨Z1095,Z6052,Z1095,Z1095⟩,⟨(R (R Z1998 u35 35) u55 55),(R (R Z6864 u4 4) u68 68),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨Z3035,Z7650,Z3035,Z3035⟩,Z4912⟩⟩,⟨⟨⟨Z293,Z5250,Z293,Z293⟩,⟨Z1356,Z6424,Z1356,Z1356⟩,⟨Z2242,(R Z7047 u116 116),Z2242,Z2242⟩,Z3321⟩,⟨⟨Z529,Z5638,Z529,Z529⟩,⟨(R u32 Z1533 32),(R Z6630 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2476 112),Z7226,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3632⟩,⟨⟨Z777,Z5861,Z777,Z777⟩,⟨(R u99 Z1845 99),(R (R Z6767 u4 4) u68 68),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2840,Z7375,Z2840,Z2840⟩,Z3884⟩,⟨⟨(R u82 Z1140 82),Z6096,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u112 Z2061 112),Z6891,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3081,Z7689,Z3081,Z3081⟩,Z4970⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5047,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1215 32),Z6166,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2134 u97 97),Z6959,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3150,(R Z7748 u116 116),Z3150,Z3150⟩⟩,⟨⟨(R Z347 u67 67),Z5371,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1403,Z6474,Z1403,Z1403⟩,⟨Z2312,(R Z7112 u116 116),Z2312,Z2312⟩,Z3417⟩,⟨⟨(R Z617 u68 68),Z5706,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1600 96),Z6704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2645,Z7252,Z2645,Z2645⟩,Z3706⟩,⟨⟨Z967,(R (R Z5962 u4 4) u68 68),Z967,Z967⟩,⟨Z1927,(R (R Z6818 u4 4) u68 68),Z1927,Z1927⟩,⟨Z2959,Z7587,Z2959,Z2959⟩,Z4783⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5089,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6214,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2177,Z6993,Z2177,Z2177⟩,⟨Z3192,(R Z7803 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z441 65),Z5472,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1445 96),Z6516,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2378 112),(R Z7146 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3505⟩,⟨⟨(R u77 Z667 77),Z5781,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1649 96),(R (R Z6729 u4 4) u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2749,Z7291,Z2749,Z2749⟩,Z3830⟩,⟨⟨Z1070,(R (R Z6010 u4 4) u68 68),Z1070,Z1070⟩,⟨Z1967,(R (R (R Z6842 u4 4) u68 68) u116 116),Z1967,Z1967⟩,⟨(R u51 Z3004 51),(R Z7620 u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4888⟩⟩,⟨⟨⟨Z266,Z5185,Z266,Z266⟩,⟨(R Z1328 u18 18),Z6284,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R Z2210 u35 35),(R Z7024 u116 116),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3260,(R Z7840 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z504,Z5507,Z504,Z504⟩,⟨Z1501,Z6564,Z1501,Z1501⟩,⟨(R u112 Z2431 112),Z7181,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3564⟩,⟨⟨Z741,Z5815,Z741,Z741⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6751 u4 4) u68 68),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u119 Z2821 119),Z7346,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3869⟩,⟨⟨Z1104,Z6062,Z1104,Z1104⟩,⟨(R u99 Z2014 99),(R (R (R Z6869 u4 4) u68 68) u116 116),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3044,Z7664,Z3044,Z3044⟩,Z4922⟩⟩,⟨⟨⟨Z297,Z5262,Z297,Z297⟩,⟨Z1371,Z6438,Z1371,Z1371⟩,⟨(R u48 Z2255 48),Z7056,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3326⟩,⟨⟨Z545,Z5646,Z545,Z545⟩,⟨(R u96 Z1547 96),Z6642,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2480 112),Z7231,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3639⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5865,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,(R (R Z6772 u4 4) u68 68),Z1873,Z1873⟩,⟨(R u119 Z2869 119),(R Z7385 u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4736⟩,⟨⟨Z1151,Z6108,Z1151,Z1151⟩,⟨(R u112 Z2073 112),Z6898,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3103 u116 116),(R Z7706 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5051,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1229 96),Z6184,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2141,Z6966,Z2141,Z2141⟩,⟨Z3155,(R Z7756 u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z352 u67 67),Z5407,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1408,Z6486,Z1408,Z1408⟩,⟨(R u77 Z2339 77),Z7118,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3434⟩,⟨⟨(R u77 Z650 77),Z5720,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1605 96),(R (R Z6713 u4 4) u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7266 u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3733⟩,⟨⟨Z989,(R (R Z5968 u4 4) u68 68),Z989,Z989⟩,⟨Z1934,(R (R (R Z6823 u4 4) u68 68) u116 116),Z1934,Z1934⟩,⟨(R (R Z2970 u50 50) u57 57),Z7592,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4812⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,Z6232,Z1292,Z1292⟩,⟨Z2182,Z7000,Z2182,Z2182⟩,⟨Z3208,Z7815,Z3208,Z3208⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5478,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u96 Z1452 96),Z6528,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),Z7153,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3519⟩,⟨⟨Z671,Z5798,Z671,Z671⟩,⟨(R u96 Z1653 96),(R (R Z6735 u4 4) u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7326 u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3848⟩,⟨⟨Z1077,(R (R Z6022 u4 4) u68 68),Z1077,Z1077⟩,⟨Z1972,(R (R Z6847 u4 4) u68 68),Z1972,Z1972⟩,⟨(R u51 Z3008 51),Z7636,(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4896⟩⟩,⟨⟨⟨Z276,Z5191,Z276,Z276⟩,⟨(R u82 Z1338 82),Z6402,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u99 Z2226 99),Z7035,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z510 u66 66),Z5583,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u77 Z1508 77),(R Z6608 u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2435 112),Z7216,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨(R Z746 u13 13),Z5842,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6756 u4 4) u68 68),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u119 Z2828 119),Z7352,(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3873⟩,⟨⟨(R u82 Z1126 82),Z6076,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R (R Z6875 u4 4) u68 68),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R Z3051 u115 115),Z7670,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4929⟩⟩,⟨⟨⟨Z302,Z5281,Z302,Z302⟩,⟨Z1375,Z6446,Z1375,Z1375⟩,⟨(R u112 Z2273 112),Z7067,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3333⟩,⟨⟨Z554,Z5652,Z554,Z554⟩,⟨(R u96 Z1558 96),Z6650,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2484 112),Z7236,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5869,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6777 u4 4) u68 68),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2924 113),Z7568,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4750⟩,⟨⟨(R u119 Z1181 119),Z6130,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2084,Z6904,Z2084,Z2084⟩,⟨Z3109,(R Z7712 u116 116),Z3109,Z3109⟩,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5058,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z6192,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2156,Z6974,Z2156,Z2156⟩,⟨Z3163,Z7761,Z3163,Z3163⟩⟩,⟨⟨(R Z379 u4 4),Z5414,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1419 32),Z6494,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2350 48),Z7125,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452⟩,⟨⟨(R u77 Z654 77),Z5744,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1624,(R (R Z6719 u4 4) u68 68),Z1624,Z1624⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7272 u116 116),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3761⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R (R Z5986 u4 4) u68 68),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1951,(R (R Z6828 u4 4) u68 68),Z1951,Z1951⟩,⟨Z2988,Z7605,Z2988,Z2988⟩,Z4841⟩⟩,⟨⟨⟨Z247,Z5156,Z247,Z247⟩,⟨(R Z1304 u81 81),Z6248,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2186,Z7013,Z2186,Z2186⟩,⟨Z3234,(R Z7821 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z471,Z5493,Z471,Z471⟩,⟨Z1471,Z6542,Z1471,Z1471⟩,⟨(R u48 Z2404 48),(R Z7160 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3525⟩,⟨⟨(R u77 Z702 77),Z5807,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1657 96),(R (R Z6740 u4 4) u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2774,Z7331,Z2774,Z2774⟩,Z3855⟩,⟨⟨(R Z1090 u81 81),Z6030,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1976,(R (R Z6860 u4 4) u68 68),Z1976,Z1976⟩,⟨Z3018,Z7644,Z3018,Z3018⟩,Z4903⟩⟩,⟨⟨⟨Z283,Z5235,Z283,Z283⟩,⟨(R u82 Z1348 82),Z6412,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u99 Z2232 99),Z7041,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z518,Z5616,Z518,Z518⟩,⟨(R u77 Z1512 77),Z6622,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2472 112),(R Z7221 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3617⟩,⟨⟨(R u77 Z761 77),Z5852,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R Z6761 u4 4) u68 68),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7361,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3880⟩,⟨⟨(R u82 Z1133 82),(R Z6080 u116 116),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2044 48),(R (R Z6883 u4 4) u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3068,(R Z7677 u116 116),Z3068,Z3068⟩,Z4951⟩⟩,⟨⟨⟨Z310,Z5297,Z310,Z310⟩,⟨Z1388,Z6454,Z1388,Z1388⟩,⟨(R u112 Z2280 112),Z7100,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3341⟩,⟨⟨(R Z562 u67 67),Z5677,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6664 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7242 u116 116),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3670⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5926,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1905,(R (R Z6808 u4 4) u68 68),Z1905,Z1905⟩,⟨(R u113 Z2933 113),Z7576,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4760⟩,⟨⟨(R u119 Z1189 119),Z6142,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6911 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7720 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5044,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1195,Z6158,Z1195,Z1195⟩,⟨Z2121,Z6924,Z2121,Z2121⟩,⟨Z3141,(R Z7742 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z335,Z5309,Z335,Z335⟩,⟨Z1400,Z6468,Z1400,Z1400⟩,⟨Z2300,Z7108,Z2300,Z2300⟩,Z3394⟩,⟨⟨(R Z591 u4 4),Z5700,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1580 32),Z6680,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u51 Z2634 51),Z7249,(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3701⟩,⟨⟨(R u51 Z955 51),(R (R Z5956 u4 4) u68 68),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1922 u97 97),(R (R Z6815 u4 4) u68 68),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2942,(R Z7582 u116 116),Z2942,Z2942⟩,Z4775⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5068,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,Z6208,Z1254,Z1254⟩,⟨Z2171,(R Z6986 u116 116),Z2171,Z2171⟩,⟨Z3184,Z7800,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z434 65),Z5442,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1432 32),(R Z6510 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2364 48),Z7135,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3462⟩,⟨⟨(R u77 Z664 77),Z5750,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1646 96),(R (R (R Z6725 u4 4) u68 68) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2726 113),(R Z7282 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3813⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R Z6004 u4 4) u68 68),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1962,(R (R Z6837 u4 4) u68 68),Z1962,Z1962⟩,⟨(R Z2997 u114 114),Z7616,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4868⟩⟩,⟨⟨⟨Z262,Z5177,Z262,Z262⟩,⟨Z1313,(R Z6270 u116 116),Z1313,Z1313⟩,⟨Z2199,Z7019,Z2199,Z2199⟩,⟨(R u119 Z3252 119),(R Z7834 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z495,Z5502,Z495,Z495⟩,⟨Z1497,Z6558,Z1497,Z1497⟩,⟨(R u112 Z2428 112),Z7175,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3559⟩,⟨⟨Z714,Z5812,Z714,Z714⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6746 u4 4) u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2783 u114 114),Z7342,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3863⟩,⟨⟨Z1098,Z6054,Z1098,Z1098⟩,⟨(R u99 Z2004 99),(R (R Z6866 u4 4) u68 68),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3037,Z7651,Z3037,Z3037⟩,Z4915⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5253,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1360,(R Z6426 u116 116),Z1360,Z1360⟩,⟨(R u48 Z2243 48),Z7050,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3323⟩,⟨⟨Z531,Z5642,Z531,Z531⟩,⟨(R u32 Z1534 32),(R Z6632 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2477 112),Z7227,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5862,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u99 Z1846 99),(R (R Z6768 u4 4) u68 68),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2856,(R Z7377 u116 116),Z2856,Z2856⟩,Z3885⟩,⟨⟨Z1145,Z6098,Z1145,Z1145⟩,⟨(R u112 Z2064 112),Z6893,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3082,(R Z7691 u116 116),Z3082,Z3082⟩,Z4974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5048,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1218 32),Z6168,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u97 97),Z6961,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3151,Z7749,Z3151,Z3151⟩⟩,⟨⟨(R Z348 u67 67),Z5372,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1404,Z6476,Z1404,Z1404⟩,⟨(R Z2319 u13 13),Z7113,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3420⟩,⟨⟨(R u77 Z645 77),Z5712,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1601 96),Z6708,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2646,Z7254,Z2646,Z2646⟩,Z3708⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z5963 u4 4) u68 68),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1930,(R (R Z6819 u4 4) u68 68),Z1930,Z1930⟩,⟨Z2962,Z7589,Z2962,Z2962⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5101,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6224,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2179,Z6994,Z2179,Z2179⟩,⟨Z3193,(R Z7805 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5473,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1446 96),Z6522,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2385 112),Z7147,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3506⟩,⟨⟨(R u77 Z668 77),Z5782,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u96 Z1650 96),(R (R Z6730 u4 4) u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2750,Z7320,Z2750,Z2750⟩,Z3831⟩,⟨⟨Z1071,(R (R Z6012 u4 4) u68 68),Z1071,Z1071⟩,⟨Z1968,(R (R Z6843 u4 4) u68 68),Z1968,Z1968⟩,⟨Z3005,Z7625,Z3005,Z3005⟩,Z4889⟩⟩,⟨⟨⟨Z267,Z5186,Z267,Z267⟩,⟨(R Z1329 u18 18),Z6286,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2214 u35 35),(R Z7025 u116 116),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3264,(R Z7841 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z506 u66 66),Z5508,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u77 Z1502 77),Z6566,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2432 112),(R Z7182 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3566⟩,⟨⟨Z742,Z5816,Z742,Z742⟩,⟨Z1749,(R (R Z6752 u4 4) u68 68),Z1749,Z1749⟩,⟨(R u119 Z2822 119),(R Z7347 u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3870⟩,⟨⟨Z1105,Z6064,Z1105,Z1105⟩,⟨(R u119 (R u99 Z2015 99) 119),(R (R (R Z6871 u4 4) u68 68) u116 116),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨(R Z3046 u115 115),Z7665,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4924⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5276,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1372,Z6440,Z1372,Z1372⟩,⟨(R u48 Z2260 48),Z7060,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3327⟩,⟨⟨Z548,Z5647,Z548,Z548⟩,⟨(R u96 Z1549 96),Z6644,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2481 112),(R Z7232 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5866,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z6773 u4 4) u68 68) u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 Z2870 119),(R Z7387 u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4742⟩,⟨⟨Z1160,Z6118,Z1160,Z1160⟩,⟨(R u112 Z2074 112),Z6899,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3104 u116 116),Z7707,(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5053,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1232 96),Z6186,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,Z6969,Z2144,Z2144⟩,⟨Z3156,(R Z7757 u116 116),Z3156,Z3156⟩⟩,⟨⟨Z353,Z5410,Z353,Z353⟩,⟨Z1409,Z6488,Z1409,Z1409⟩,⟨(R u77 Z2340 77),Z7120,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3436⟩,⟨⟨(R u77 Z651 77),Z5723,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1606 96),(R (R Z6714 u4 4) u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2712 113),Z7269,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩,⟨⟨(R (R Z1010 u4 4) u18 18),(R (R Z5978 u4 4) u68 68),(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨Z1943,(R (R Z6824 u4 4) u68 68),Z1943,Z1943⟩,⟨(R (R Z2971 u50 50) u57 57),Z7594,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4817⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5129,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1293,Z6242,Z1293,Z1293⟩,⟨Z2183,Z7009,Z2183,Z2183⟩,⟨Z3211,Z7816,Z3211,Z3211⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5479,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1456 96),Z6530,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2389 112),Z7155,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3521⟩,⟨⟨(R Z694 u13 13),Z5799,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1654 96),(R (R Z6736 u4 4) u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7327,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3849⟩,⟨⟨Z1078,(R (R Z6024 u4 4) u68 68),Z1078,Z1078⟩,⟨Z1973,(R (R Z6856 u4 4) u68 68),Z1973,Z1973⟩,⟨Z3009,Z7640,Z3009,Z3009⟩,Z4898⟩⟩,⟨⟨⟨Z277,Z5192,Z277,Z277⟩,⟨(R u82 Z1341 82),Z6406,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u99 Z2229 99),Z7036,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z511 u66 66),Z5584,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u77 Z1509 77),Z6610,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2436 112),Z7217,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩,⟨⟨(R Z747 u13 13),Z5847,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6757 u4 4) u68 68),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u119 Z2829 119),Z7355,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3874⟩,⟨⟨(R u82 Z1127 82),(R Z6077 u116 116),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R u99 Z2021 99),(R (R Z6876 u4 4) u68 68),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z3054,Z7671,Z3054,Z3054⟩,Z4932⟩⟩,⟨⟨⟨Z304,Z5282,Z304,Z304⟩,⟨Z1376,Z6448,Z1376,Z1376⟩,⟨(R u112 Z2274 112),Z7095,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3335⟩,⟨⟨Z557,Z5658,Z557,Z557⟩,⟨(R u96 Z1559 96),Z6652,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2485 112),Z7237,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3665⟩,⟨⟨(R u82 Z920 82),Z5870,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6778 u4 4) u68 68),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2927 113),Z7570,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4751⟩,⟨⟨Z1185,Z6132,Z1185,Z1185⟩,⟨(R (R Z2105 u9 9) u33 33),Z6905,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3115,Z7713,Z3115,Z3115⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z5061,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1241 96),Z6194,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2162,(R Z6976 u116 116),Z2162,Z2162⟩,⟨Z3167,Z7766,Z3167,Z3167⟩⟩,⟨⟨(R Z400 u68 68),Z5416,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1420 32),Z6502,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2351 48),Z7126,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454⟩,⟨⟨(R u77 Z656 77),Z5745,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u32 Z1628 32),(R (R Z6720 u4 4) u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7273,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3762⟩,⟨⟨Z1042,(R (R Z5988 u4 4) u68 68),Z1042,Z1042⟩,⟨Z1955,(R (R Z6829 u4 4) u68 68),Z1955,Z1955⟩,⟨Z2991,Z7607,Z2991,Z2991⟩,Z4846⟩⟩,⟨⟨⟨Z249,Z5157,Z249,Z249⟩,⟨(R Z1305 u81 81),Z6252,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2187,Z7014,Z2187,Z2187⟩,⟨(R Z3235 u55 55),(R Z7822 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z472,Z5494,Z472,Z472⟩,⟨Z1477,(R Z6546 u116 116),Z1477,Z1477⟩,⟨(R u48 Z2405 48),(R Z7161 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3528⟩,⟨⟨(R u77 Z703 77),Z5808,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1658 96),(R (R Z6741 u4 4) u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2776,Z7332,Z2776,Z2776⟩,Z3857⟩,⟨⟨(R Z1091 u81 81),Z6034,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1977,(R (R Z6861 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u51 Z3019 51),Z7645,(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4904⟩⟩,⟨⟨⟨Z287,Z5240,Z287,Z287⟩,⟨(R u82 Z1350 82),Z6418,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u99 Z2233 99),Z7042,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z519,Z5618,Z519,Z519⟩,⟨Z1514,Z6624,Z1514,Z1514⟩,⟨(R u112 Z2473 112),Z7222,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩,⟨⟨(R u77 Z764 77),Z5857,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z6762 u4 4) u68 68),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7370,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3881⟩,⟨⟨(R u82 Z1134 82),Z6082,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2048 48),Z6888,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3075,Z7685,Z3075,Z3075⟩,Z4953⟩⟩,⟨⟨⟨Z315,Z5298,Z315,Z315⟩,⟨Z1389,Z6456,Z1389,Z1389⟩,⟨(R u112 Z2281 112),(R Z7101 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3372⟩,⟨⟨(R Z564 u67 67),Z5684,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1574 32),(R Z6665 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7243,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3672⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z5930 u116 116),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1911,(R (R Z6810 u4 4) u68 68),Z1911,Z1911⟩,⟨(R u113 Z2934 113),Z7577,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4762⟩,⟨⟨(R u119 Z1190 119),(R Z6146 u116 116),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2110,Z6912,Z2110,Z2110⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7721 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5045,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1203 32),Z6160,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2131 u97 97),(R Z6926 u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3143,Z7745,Z3143,Z3143⟩⟩,⟨⟨Z336,Z5312,Z336,Z336⟩,⟨Z1401,(R Z6470 u116 116),Z1401,Z1401⟩,⟨Z2306,Z7110,Z2306,Z2306⟩,Z3395⟩,⟨⟨Z614,Z5702,Z614,Z614⟩,⟨(R u32 Z1582 32),Z6684,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u51 Z2636 51),Z7250,(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3703⟩,⟨⟨(R u51 Z956 51),(R (R Z5958 u4 4) u68 68),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1923 u97 97),(R (R Z6816 u4 4) u68 68),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2946,Z7583,Z2946,Z2946⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1255,(R Z6210 u116 116),Z1255,Z1255⟩,⟨Z2172,Z6987,Z2172,Z2172⟩,⟨Z3189,Z7801,Z3189,Z3189⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5455,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u96 Z1440 96),(R Z6512 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2375 112),Z7136,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3465⟩,⟨⟨(R u77 Z665 77),Z5751,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1647 96),(R (R Z6726 u4 4) u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2734,Z7284,Z2734,Z2734⟩,Z3823⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R (R (R Z6006 u4 4) u68 68) u116 116),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1963,(R (R Z6840 u4 4) u68 68),Z1963,Z1963⟩,⟨(R Z2998 u114 114),Z7617,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4872⟩⟩,⟨⟨⟨Z263,Z5178,Z263,Z263⟩,⟨Z1317,(R Z6272 u116 116),Z1317,Z1317⟩,⟨Z2202,Z7020,Z2202,Z2202⟩,⟨Z3253,(R Z7835 u116 116),Z3253,Z3253⟩⟩,⟨⟨Z497,Z5503,Z497,Z497⟩,⟨(R u77 Z1498 77),Z6560,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2429 112),Z7177,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3560⟩,⟨⟨Z717,Z5813,Z717,Z717⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6747 u4 4) u68 68),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R Z2785 u114 114),Z7343,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3866⟩,⟨⟨Z1099,Z6056,Z1099,Z1099⟩,⟨(R u119 (R u99 Z2009 99) 119),(R (R Z6867 u4 4) u68 68),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨Z3038,(R Z7661 u116 116),Z3038,Z3038⟩,Z4916⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5255,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1363,(R Z6428 u116 116),Z1363,Z1363⟩,⟨(R u48 Z2248 48),Z7051,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3324⟩,⟨⟨(R Z533 u9 9),Z5644,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1535 32),Z6634,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2478 112),Z7228,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3635⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5863,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1870 u68 68) u116 116),(R (R Z6769 u4 4) u68 68),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R Z2864 u55 55),Z7380,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4733⟩,⟨⟨Z1148,Z6100,Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R Z6895 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3099 u116 116),Z7695,(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5049,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1219 32),Z6172,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,Z6963,Z2136,Z2136⟩,⟨Z3152,Z7752,Z3152,Z3152⟩⟩,⟨⟨(R Z349 u67 67),Z5389,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1406,Z6482,Z1406,Z1406⟩,⟨(R u77 Z2334 77),Z7116,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3424⟩,⟨⟨(R u77 Z647 77),Z5715,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1603 96),Z6710,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2647,Z7255,Z2647,Z2647⟩,Z3719⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z5964 u4 4) u68 68),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1931,(R (R Z6821 u4 4) u68 68),Z1931,Z1931⟩,⟨Z2965,Z7590,Z2965,Z2965⟩,Z4804⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5106,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1281,Z6226,Z1281,Z1281⟩,⟨Z2180,(R Z6995 u116 116),Z2180,Z2180⟩,⟨Z3203,(R Z7806 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z446 65),Z5476,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1450 96),Z6524,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2386 112),Z7149,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3512⟩,⟨⟨(R u77 Z669 77),Z5785,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1651 96),(R (R Z6731 u4 4) u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2754,Z7321,Z2754,Z2754⟩,Z3842⟩,⟨⟨Z1072,(R (R Z6018 u4 4) u68 68),Z1072,Z1072⟩,⟨Z1969,(R (R Z6845 u4 4) u68 68),Z1969,Z1969⟩,⟨Z3006,Z7631,Z3006,Z3006⟩,Z4893⟩⟩,⟨⟨⟨Z270,Z5187,Z270,Z270⟩,⟨(R Z1333 u18 18),Z6288,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u99 Z2217 99),(R Z7026 u116 116),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7842 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z507 u66 66),Z5536,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u77 Z1506 77),Z6602,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2433 112),Z7185,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3575⟩,⟨⟨Z743,Z5834,Z743,Z743⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6753 u4 4) u68 68),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u119 Z2823 119),Z7348,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3871⟩,⟨⟨(R Z1121 u18 18),Z6070,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u99 Z2016 99),(R (R (R Z6872 u4 4) u68 68) u116 116),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z3047 u115 115),(R Z7667 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4926⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5277,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1373,Z6442,Z1373,Z1373⟩,⟨(R u48 Z2261 48),(R Z7062 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3328⟩,⟨⟨Z550,Z5649,Z550,Z550⟩,⟨(R u96 Z1556 96),Z6646,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2482 112),Z7233,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5867,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1893 u33 33),(R (R Z6774 u4 4) u68 68),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2892 u116 116),Z7390,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4745⟩,⟨⟨Z1175,Z6122,Z1175,Z1175⟩,⟨(R u112 Z2076 112),Z6900,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,Z7709,Z3105,Z3105⟩,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5055,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1235 96),Z6188,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2145,Z6971,Z2145,Z2145⟩,⟨Z3157,(R Z7758 u116 116),Z3157,Z3157⟩⟩,⟨⟨Z357,Z5411,Z357,Z357⟩,⟨Z1411,Z6490,Z1411,Z1411⟩,⟨(R u77 Z2341 77),(R Z7122 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3437⟩,⟨⟨(R u77 Z652 77),Z5724,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1607 96),(R (R Z6715 u4 4) u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2713 113),Z7270,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩,⟨⟨(R u82 Z1016 82),(R (R Z5982 u4 4) u68 68),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1946,(R (R Z6826 u4 4) u68 68),Z1946,Z1946⟩,⟨Z2979,Z7595,Z2979,Z2979⟩,Z4831⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5132,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1296,Z6244,Z1296,Z1296⟩,⟨Z2184,(R Z7010 u116 116),Z2184,Z2184⟩,⟨(R Z3232 u55 55),(R Z7818 u116 116),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u65 Z452 65),Z5480,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1457 96),Z6532,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2390 112),Z7156,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3522⟩,⟨⟨(R Z695 u13 13),Z5801,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1655 96),(R (R Z6737 u4 4) u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7329,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3852⟩,⟨⟨Z1083,(R (R Z6026 u4 4) u68 68),Z1083,Z1083⟩,⟨Z1974,(R (R (R Z6857 u4 4) u68 68) u116 116),Z1974,Z1974⟩,⟨(R u51 Z3016 51),Z7641,(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4900⟩⟩,⟨⟨⟨Z281,Z5213,Z281,Z281⟩,⟨(R u82 Z1342 82),Z6408,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u99 Z2230 99),Z7037,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z512,Z5592,Z512,Z512⟩,⟨Z1510,Z6618,Z1510,Z1510⟩,⟨(R u112 Z2437 112),Z7219,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3615⟩,⟨⟨(R Z748 u13 13),Z5849,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u99 Z1796 99),(R (R (R Z6758 u4 4) u68 68) u116 116),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u119 Z2833 119),Z7359,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3875⟩,⟨⟨(R u82 Z1128 82),(R Z6078 u116 116),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R (R Z6881 u4 4) u68 68),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨Z3055,(R Z7673 u116 116),Z3055,Z3055⟩,Z4935⟩⟩,⟨⟨⟨Z308,Z5284,Z308,Z308⟩,⟨Z1380,Z6450,Z1380,Z1380⟩,⟨(R u112 Z2275 112),Z7096,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3337⟩,⟨⟨(R Z559 u67 67),Z5661,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1560 96),(R Z6656 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2487 112),Z7238,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3666⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5871,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1899,(R (R Z6806 u4 4) u68 68),Z1899,Z1899⟩,⟨(R u113 Z2928 113),Z7571,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4754⟩,⟨⟨Z1186,Z6138,Z1186,Z1186⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6909,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z7716,Z3121,Z3121⟩,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5064,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1244 96),Z6202,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,Z6977,Z2167,Z2167⟩,⟨Z3175,Z7767,Z3175,Z3175⟩⟩,⟨⟨Z403,Z5417,Z403,Z403⟩,⟨(R u32 Z1426 32),Z6504,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2359 48),Z7127,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3455⟩,⟨⟨(R u77 Z657 77),Z5747,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1642 32),(R (R Z6721 u4 4) u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7278 u116 116),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3763⟩,⟨⟨Z1044,(R (R Z5990 u4 4) u68 68),Z1044,Z1044⟩,⟨Z1956,(R (R Z6832 u4 4) u68 68),Z1956,Z1956⟩,⟨(R Z2993 u114 114),(R Z7612 u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4850⟩⟩,⟨⟨⟨Z258,Z5158,Z258,Z258⟩,⟨(R Z1306 u81 81),Z6256,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2188,Z7015,Z2188,Z2188⟩,⟨(R Z3236 u55 55),Z7824,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z475,Z5498,Z475,Z475⟩,⟨Z1479,(R Z6548 u116 116),Z1479,Z1479⟩,⟨(R u48 Z2407 48),(R Z7162 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3533⟩,⟨⟨(R u77 Z704 77),Z5809,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1712,(R (R (R Z6742 u4 4) u68 68) u116 116),Z1712,Z1712⟩,⟨Z2780,Z7335,Z2780,Z2780⟩,Z3859⟩,⟨⟨(R Z1093 u81 81),Z6040,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1981,(R (R Z6862 u4 4) u68 68),Z1981,Z1981⟩,⟨(R Z3022 u57 57),(R Z7646 u116 116),(R Z3022 u57 57),(R Z3022 u57 57)⟩,Z4906⟩⟩,⟨⟨⟨Z288,Z5241,Z288,Z288⟩,⟨(R u82 Z1351 82),Z6420,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u99 Z2235 99),Z7045,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3317⟩,⟨⟨Z520,Z5624,Z520,Z520⟩,⟨(R u32 Z1520 32),Z6626,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2474 112),Z7224,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩,⟨⟨(R u77 Z765 77),Z5859,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1818,(R (R Z6763 u4 4) u68 68),Z1818,Z1818⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7371 u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3882⟩,⟨⟨(R u82 Z1138 82),Z6084,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2050 48),Z6889,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3077,Z7686,Z3077,Z3077⟩,Z4957⟩⟩,⟨⟨⟨Z319,Z5300,Z319,Z319⟩,⟨Z1394,Z6462,Z1394,Z1394⟩,⟨(R u112 Z2285 112),Z7102,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375⟩,⟨⟨Z565,Z5693,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z6666 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7245,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3677⟩,⟨⟨Z936,Z5946,Z936,Z936⟩,⟨Z1912,(R (R Z6811 u4 4) u68 68),Z1912,Z1912⟩,⟨(R u113 Z2936 113),Z7578,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4767⟩,⟨⟨Z1191,(R Z6148 u116 116),Z1191,Z1191⟩,⟨Z2112,Z6914,Z2112,Z2112⟩,⟨Z3132,(R Z7722 u116 116),Z3132,Z3132⟩,Z5031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1210 32),Z6162,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2133 u97 97),Z6931,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3144,Z7746,Z3144,Z3144⟩⟩,⟨⟨Z346,Z5368,Z346,Z346⟩,⟨Z1402,(R Z6472 u116 116),Z1402,Z1402⟩,⟨Z2307,Z7111,Z2307,Z2307⟩,Z3399⟩,⟨⟨(R Z616 u68 68),Z5704,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1599 96),Z6688,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u51 Z2638 51),(R Z7251 u116 116),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3704⟩,⟨⟨(R Z957 u17 17),(R (R Z5961 u4 4) u68 68),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1924,(R (R Z6817 u4 4) u68 68),Z1924,Z1924⟩,⟨Z2958,Z7586,Z2958,Z2958⟩,Z4779⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5087,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6212 u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2176,Z6990,Z2176,Z2176⟩,⟨Z3191,Z7802,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z440 65),Z5459,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1444 96),Z6514,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2376 112),Z7145,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3500⟩,⟨⟨(R u77 Z666 77),Z5778,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u96 Z1648 96),(R (R Z6728 u4 4) u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2748,Z7290,Z2748,Z2748⟩,Z3829⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R (R (R Z6008 u4 4) u68 68) u116 116),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1966,(R (R Z6841 u4 4) u68 68),Z1966,Z1966⟩,⟨Z2999,(R Z7618 u116 116),Z2999,Z2999⟩,Z4875⟩⟩,⟨⟨⟨Z265,Z5182,Z265,Z265⟩,⟨Z1326,Z6276,Z1326,Z1326⟩,⟨Z2205,Z7021,Z2205,Z2205⟩,⟨(R u119 Z3255 119),(R Z7836 u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z501,Z5505,Z501,Z501⟩,⟨(R u77 Z1500 77),Z6562,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2430 112),Z7178,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3561⟩,⟨⟨Z723,Z5814,Z723,Z723⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6748 u4 4) u68 68),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R Z2786 u114 114),Z7345,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3868⟩,⟨⟨Z1103,Z6058,Z1103,Z1103⟩,⟨(R u99 Z2010 99),(R (R Z6868 u4 4) u68 68),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z3041,Z7662,Z3041,Z3041⟩,Z4920⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5256,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1364,Z6432,Z1364,Z1364⟩,⟨(R u48 Z2254 48),Z7052,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3325⟩,⟨⟨Z544,Z5645,Z544,Z544⟩,⟨(R u96 Z1546 96),Z6636,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2479 112),Z7230,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3637⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5864,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R (R Z6771 u4 4) u68 68),Z1871,Z1871⟩,⟨(R Z2865 u55 55),(R Z7383 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4734⟩,⟨⟨Z1149,Z6102,Z1149,Z1149⟩,⟨(R u112 Z2071 112),Z6896,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3100 u116 116),Z7705,(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5050,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1221 32),Z6182,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2138,(R Z6965 u116 116),Z2138,Z2138⟩,⟨Z3153,(R Z7754 u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z351 u67 67),Z5402,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1407,Z6484,Z1407,Z1407⟩,⟨(R u77 Z2337 77),Z7117,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3433⟩,⟨⟨(R u77 Z648 77),Z5716,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1604 96),Z6712,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2648,Z7256,Z2648,Z2648⟩,Z3722⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z5966 u4 4) u68 68),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1932,(R (R Z6822 u4 4) u68 68),Z1932,Z1932⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7591 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4805⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5107,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,Z6228,Z1283,Z1283⟩,⟨Z2181,Z6998,Z2181,Z2181⟩,⟨Z3207,(R Z7807 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z447 65),Z5477,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z6526,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2387 112),Z7150,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3517⟩,⟨⟨(R u77 Z670 77),Z5788,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1652 96),(R (R Z6732 u4 4) u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7325,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3847⟩,⟨⟨Z1076,(R (R Z6020 u4 4) u68 68),Z1076,Z1076⟩,⟨Z1971,(R (R Z6846 u4 4) u68 68),Z1971,Z1971⟩,⟨(R u51 Z3007 51),Z7635,(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4895⟩⟩,⟨⟨⟨Z272,Z5189,Z272,Z272⟩,⟨(R u82 Z1335 82),Z6292,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u99 Z2223 99),Z7034,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7852,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z509 u66 66),Z5581,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1507,Z6604,Z1507,Z1507⟩,⟨(R u112 Z2434 112),Z7215,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3595⟩,⟨⟨(R Z745 u13 13),Z5837,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6754 u4 4) u68 68),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u119 Z2827 119),Z7351,(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3872⟩,⟨⟨(R u82 Z1122 82),Z6074,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u119 Z2019 119),(R (R (R Z6873 u4 4) u68 68) u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3050 u115 115),Z7668,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4928⟩⟩,⟨⟨⟨Z300,Z5279,Z300,Z300⟩,⟨Z1374,Z6444,Z1374,Z1374⟩,⟨(R u112 Z2269 112),Z7066,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3331⟩,⟨⟨Z551,Z5651,Z551,Z551⟩,⟨(R u96 Z1557 96),Z6648,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2483 112),Z7235,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5868,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6776 u4 4) u68 68),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2921 113),Z7396,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4746⟩,⟨⟨(R u119 Z1178 119),Z6126,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,⟨Z3108,Z7710,Z3108,Z3108⟩,Z4999⟩⟩⟩,⟨⟨⟨⟨Z194,Z5056,Z194,Z194⟩,⟨(R u96 Z1236 96),Z6190,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,Z6972,Z2146,Z2146⟩,⟨Z3158,Z7760,Z3158,Z3158⟩⟩,⟨⟨Z377,Z5412,Z377,Z377⟩,⟨(R u32 Z1414 32),Z6492,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2342,Z7123,Z2342,Z2342⟩,Z3451⟩,⟨⟨(R u77 Z653 77),Z5743,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1608 96),(R (R Z6718 u4 4) u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2714 113),Z7271,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3760⟩,⟨⟨(R u82 Z1017 82),(R (R Z5984 u4 4) u68 68),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1950,(R (R Z6827 u4 4) u68 68),Z1950,Z1950⟩,⟨Z2982,Z7596,Z2982,Z2982⟩,Z4840⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5139,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1301 u81 81),Z6246,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2185,Z7011,Z2185,Z2185⟩,⟨(R Z3233 u55 55),(R Z7820 u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z459,Z5487,Z459,Z459⟩,⟨Z1466,Z6538,Z1466,Z1466⟩,⟨(R u48 Z2403 48),(R Z7158 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3524⟩,⟨⟨Z697,Z5804,Z697,Z697⟩,⟨(R u96 Z1656 96),(R (R Z6738 u4 4) u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2770,Z7330,Z2770,Z2770⟩,Z3854⟩,⟨⟨(R Z1089 u81 81),(R (R Z6028 u4 4) u68 68),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1975,(R (R Z6858 u4 4) u68 68),Z1975,Z1975⟩,⟨(R u51 Z3017 51),Z7642,(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4902⟩⟩,⟨⟨⟨Z282,Z5221,Z282,Z282⟩,⟨(R u82 Z1347 82),Z6410,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2231,Z7040,Z2231,Z2231⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z517,Z5601,Z517,Z517⟩,⟨(R u77 Z1511 77),Z6620,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2471 48),Z7220,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3616⟩,⟨⟨Z749,Z5851,Z749,Z749⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R Z6759 u4 4) u68 68),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7360,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3878⟩,⟨⟨Z1131,(R Z6079 u116 116),Z1131,Z1131⟩,⟨(R u48 Z2032 48),(R (R Z6882 u4 4) u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3056,(R Z7676 u116 116),Z3056,Z3056⟩,Z4936⟩⟩,⟨⟨⟨Z309,Z5286,Z309,Z309⟩,⟨Z1385,Z6452,Z1385,Z1385⟩,⟨(R u112 Z2279 112),Z7099,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3339⟩,⟨⟨(R Z560 u67 67),Z5674,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6661 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2515 113),Z7240,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3668⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5872,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1900,(R (R Z6807 u4 4) u68 68),Z1900,Z1900⟩,⟨(R u113 Z2930 113),(R Z7572 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4756⟩,⟨⟨(R u119 Z1187 119),Z6140,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6910,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7718 u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z5065,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1245 96),Z6204,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2169,Z6980,Z2169,Z2169⟩,⟨Z3176,Z7768,Z3176,Z3176⟩⟩,⟨⟨(R Z404 u68 68),Z5422,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1430 32),Z6506,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2360 48),Z7129,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456⟩,⟨⟨(R u77 Z659 77),Z5748,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1643 96),(R (R Z6723 u4 4) u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2724 113),(R Z7280 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3764⟩,⟨⟨Z1056,(R (R Z5998 u4 4) u68 68),Z1056,Z1056⟩,⟨Z1957,(R (R (R Z6833 u4 4) u68 68) u116 116),Z1957,Z1957⟩,⟨(R Z2994 u114 114),Z7613,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4853⟩⟩,⟨⟨⟨Z260,Z5162,Z260,Z260⟩,⟨Z1307,Z6262,Z1307,Z1307⟩,⟨Z2189,(R Z7016 u116 116),Z2189,Z2189⟩,⟨(R u119 Z3248 119),Z7826,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z483 u9 9),Z5499,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1484,Z6550,Z1484,Z1484⟩,⟨(R u48 Z2408 48),Z7171,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3553⟩,⟨⟨(R u77 Z705 77),Z5810,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1723,(R (R Z6743 u4 4) u68 68),Z1723,Z1723⟩,⟨(R Z2781 u114 114),(R Z7337 u116 116),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3860⟩,⟨⟨(R Z1094 u81 81),Z6050,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1992,(R (R (R Z6863 u4 4) u68 68) u116 116),Z1992,Z1992⟩,⟨Z3028,Z7649,Z3028,Z3028⟩,Z4909⟩⟩,⟨⟨⟨Z289,Z5249,Z289,Z289⟩,⟨(R u82 Z1353 82),Z6422,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2238,Z7046,Z2238,Z2238⟩,Z3318⟩,⟨⟨Z522,Z5636,Z522,Z522⟩,⟨(R u32 Z1532 32),Z6628,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2475 112),Z7225,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3620⟩,⟨⟨Z775,Z5860,Z775,Z775⟩,⟨(R Z1844 u4 4),(R (R Z6766 u4 4) u68 68),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7374,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3883⟩,⟨⟨(R u82 Z1139 82),Z6094,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u112 Z2058 112),Z6890,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3078,Z7687,Z3078,Z3078⟩,Z4965⟩⟩,⟨⟨⟨Z320,Z5301,Z320,Z320⟩,⟨Z1395,Z6464,Z1395,Z1395⟩,⟨(R u112 Z2286 112),Z7105,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384⟩,⟨⟨Z588,Z5695,Z588,Z588⟩,⟨(R u32 Z1578 32),(R Z6668 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7246,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3684⟩,⟨⟨Z953,Z5950,Z953,Z953⟩,⟨(R Z1919 u97 97),(R (R (R Z6812 u4 4) u68 68) u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2937 113),Z7580,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4769⟩,⟨⟨(R u119 Z1192 119),Z6150,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2113,Z6915,Z2113,Z2113⟩,⟨Z3137,Z7725,Z3137,Z3137⟩,Z5041⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25778 ok25778)
