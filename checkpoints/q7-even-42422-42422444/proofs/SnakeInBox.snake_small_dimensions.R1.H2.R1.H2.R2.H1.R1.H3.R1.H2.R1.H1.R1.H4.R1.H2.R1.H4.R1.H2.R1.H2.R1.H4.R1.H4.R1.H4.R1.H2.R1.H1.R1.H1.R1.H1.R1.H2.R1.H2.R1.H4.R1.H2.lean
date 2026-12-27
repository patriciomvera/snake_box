import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s17400 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 1157559253780561928) (lf 2113570) (lf 2113570)) (lf 16711622809) (lf 16577781927) (lf 702645107102547992)) (node (node (lf 84628054252200188107194376) (lf 91270269943834) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 2105505) (lf 9372063017957162926262) (lf 9371765723749927010320)) (node (node (lf 1035927981531660455) (lf 90162369511436) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14027448465) (lf 3490065) (lf 7600959373956556062766)) (node (lf 1378133375302656034) (lf 122060556427474) (lf 3408201) (lf 9298276008120105762874))) (node (node (node (lf 42333143965709) (lf 141303619682316) (lf 42333143965709) (lf 42333143965709)) (lf 8389107771) (lf 16980517037) (lf 1080950779503992862)) (node (node (lf 14765260957) (lf 1157532867380150308) (lf 14765260957) (lf 14765260957)) (lf 179226167328839) (lf 140204578660539) (lf 9371765730346996776988)) (node (node (lf 128105521160359) (lf 801731996492808206) (lf 128105521160359) (lf 128105521160359)) (lf 133055538446547) (lf 3490079) (lf 9150666020136072118318)) (node (lf 93091568025198314593337380) (lf 14832738461) (lf 3293523) (lf 9371900864724097204300))) (node (node (node (lf 82209907429036952849072136) (lf 141300532297742) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228341791) (lf 16443662547) (lf 981884780365135907)) (node (node (lf 999903581619609750) (lf 1157560355305472038) (lf 999903581619609750) (lf 999903581619609750)) (lf 128106595131529) (lf 2105473) (lf 9371729708147047514152)) (node (node (lf 1351112876781576228) (lf 945846087204503578) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 65426781003847) (lf 3506477) (lf 9297996782744185028662)) (node (lf 93696104730989123407855654) (lf 729169) (lf 3309935) (lf 9372062995410194464846))) (node (node (node (lf 47832447000599) (lf 141303619682324) (lf 47832447000599) (lf 47832447000599)) (lf 466993) (lf 9298276040563618513076) (lf 1144027563506122787)) (node (node (lf 99517413531813) (lf 1157559257941311558) (lf 99517413531813) (lf 99517413531813)) (lf 5302181903) (lf 3318163) (lf 9372062974519473537064)) (node (node (lf 3288703017) (lf 9002812838871671652388) (lf 3288703017) (lf 3288703017)) (lf 8120901719) (lf 3473723) (lf 9372080996614564446262)) (node (lf 3825655849) (lf 1990887) (lf 3195259) (lf 9372063014101892137072)))) (node (node (node (node (lf 40134926016521) (lf 88520752545804) (lf 40134926016521) (lf 40134926016521)) (lf 11585104751533025091634) (lf 66528037642281) (lf 837755296490479644)) (node (node (lf 972878685320454280) (lf 141300398063642) (lf 972878685320454280) (lf 972878685320454280)) (lf 178125984563269) (lf 113643749955258445950943288) (lf 9372026932528314974224)) (node (node (lf 1384489) (lf 801730896981164044) (lf 1384489) (lf 1384489)) (lf 16174948497) (lf 3277079) (lf 8043708253324154880046)) (node (lf 133603213615283) (lf 137453853434066) (lf 3539273) (lf 8855365006862502707272))) (node (node (node (lf 43432789811215) (lf 17247141902) (lf 43432789811215) (lf 43432789811215)) (lf 8389107757) (lf 138554572898476) (lf 981877083783626787)) (node (node (lf 1302559) (lf 1157560355171254308) (lf 1302559) (lf 1302559)) (lf 126458200129735) (lf 1135045111048782010) (lf 9372062967922403770396)) (node (node (lf 128104447385737) (lf 738672804676943892) (lf 128104447385737) (lf 128104447385737)) (lf 64327135158293) (lf 3162407) (lf 9372062977818008420398)) (node (lf 103915996995749) (lf 14967070935) (lf 3440993) (lf 8043744299713359953998))) (node (node (node (lf 114361021759633) (lf 141304022384654) (lf 114361021759633) (lf 114361021759633)) (lf 8523341855) (lf 16577880243) (lf 927843783054671907)) (node (node (lf 270353) (lf 1157540564901183538) (lf 270353) (lf 270353)) (lf 8560262142083443753096) (lf 1056881) (lf 9297996775047603634216)) (node (node (lf 12684992677) (lf 945847186716147738) (lf 12684992677) (lf 12684992677)) (lf 65426780905495) (lf 3506479) (lf 8855364996966898057270)) (node (lf 105015642841255) (lf 1827025) (lf 3482023) (lf 9150566962934502342742))) (node (node (node (lf 118208171548823) (lf 738672810918182934) (lf 118208171548823) (lf 118208171548823)) (lf 1564849) (lf 69827109511255) (lf 1135024762163740707)) (node (node (lf 1026919682631073957) (lf 1157559258746617938) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14899871951) (lf 3482023) (lf 9150395804158429397038)) (node (node (lf 7583703081) (lf 9224317882944665042980) (lf 7583703081) (lf 7583703081)) (lf 16711885015) (lf 3473729) (lf 7896134307331279798330)) (node (lf 8120639541) (lf 15638241477) (lf 3441021) (lf 141296371073032)))) (node (node (node (node (lf 92919001391241) (lf 90170758299660) (lf 92919001391241) (lf 92919001391241)) (lf 12819325107) (lf 128108608430249) (lf 1144000075715076124)) (node (node (lf 50031738740763) (lf 141303619682330) (lf 50031738740763) (lf 50031738740763)) (lf 125908377215173) (lf 9445854497302812229816) (lf 9371765728147973521432)) (node (node (lf 89464347826477860678582308) (lf 738672804676943886) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 185823505580115) (lf 3490073) (lf 9150539919346505515054)) (node (lf 133053122248883) (lf 14832853205) (lf 3260747) (lf 9150566955237920948296))) (node (node (node (lf 1216014783430770703) (lf 90162369667086) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12685058221) (lf 7583948847) (lf 1144008871808172067)) (node (node (lf 86440483642843358226989070) (lf 1157562554194542628) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 40136939708425) (lf 14020102025498824769596) (lf 9371783745845017919518)) (node (node (lf 8560118009301034107016) (lf 801731996492808212) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9003002018649834406084) (lf 3326247) (lf 9371864822732938641460)) (node (lf 1098981675520925874) (lf 14967038159) (lf 3195235) (lf 9371909873022863589454))) (node (node (node (lf 46731190542357) (lf 141298250317844) (lf 46731190542357) (lf 46731190542357)) (lf 12819292335) (lf 9224480056519836713138) (lf 981894675969933347)) (node (node (lf 1319057) (lf 1157562555134066738) (lf 1319057) (lf 1319057)) (lf 1679437) (lf 2105585) (lf 7896134297435675148328)) (node (node (lf 3154436111) (lf 7748380198661611896868) (lf 3154436111) (lf 3154436111)) (lf 135804116164807) (lf 3309875) (lf 8855392018564662329398)) (node (lf 135801968418967) (lf 1810641) (lf 3277175) (lf 9298276023513268551766))) (node (node (node (lf 117658348617879) (lf 1157533965952270358) (lf 117658348617879) (lf 117658348617879)) (lf 1548465) (lf 1684412239320891446) (lf 1135026961187029027)) (node (node (lf 30239724216359) (lf 1157560359734657128) (lf 30239724216359) (lf 30239724216359)) (lf 7583965261) (lf 3178765) (lf 7822239238048180518958)) (node (node (lf 11879702673) (lf 8560090982201348735014) (lf 11879702673) (lf 11879702673)) (lf 14564270233) (lf 3342661) (lf 8043744288718243676218)) (node (lf 12416639157) (lf 1876133) (lf 702640709056036880) (lf 725162012505718792)))) (node (node (node (node (lf 92369178460297) (lf 97867339808780) (lf 92369178460297) (lf 92369178460297)) (lf 1548349) (lf 9150666052579048063144) (lf 837756396002107422)) (node (node (lf 85837127663781805736280084) (lf 801730896981164065) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125358554316997) (lf 69827377979451) (lf 9371702679952213475356)) (node (node (lf 97318121824421) (lf 891802890870751246) (lf 97318121824421) (lf 97318121824421)) (lf 133605361361107) (lf 3391773) (lf 8855419035764380090414)) (node (lf 29140480991253) (lf 14832804045) (lf 3162451) (lf 9298276015816687157320))) (node (node (node (lf 44531361898509) (lf 91268122460174) (lf 44531361898509) (lf 44531361898509)) (lf 16980091053) (lf 13577380161131920359472) (lf 1080959575597105187)) (node (node (lf 104464343359638) (lf 1157533967026012198) (lf 104464343359638) (lf 104464343359638)) (lf 99135754527527676485861384) (lf 1153061709118619838) (lf 9371927861033094037534)) (node (node (lf 1532079) (lf 9224110709665224228886) (lf 1532079) (lf 1532079)) (lf 1761367) (lf 3522857) (lf 9372026952319524274228)) (node (lf 65424633258023) (lf 14966972575) (lf 3211625) (lf 9371927887421373104206))) (node (node (node (lf 1243039680132513813) (lf 141300398063636) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 17114325167) (lf 66528305913909) (lf 963883575726948387)) (node (node (lf 1351717) (lf 1157560357318737988) (lf 1351717) (lf 1351717)) (lf 1695823) (lf 3219847) (lf 8855419032465845207080)) (node (node (lf 104465417232550) (lf 9224119724561060380708) (lf 104465417232550) (lf 104465417232550)) (lf 9076798002144061571270) (lf 3408183) (lf 9298140897932261146678)) (node (lf 9076653869361651925158) (lf 1712289) (lf 3449251) (lf 9298239996915272777818))) (node (node (node (lf 1253401) (lf 1157560354231730198) (lf 1253401) (lf 1253401)) (lf 1515681) (lf 135805189939383) (lf 1144052852273938467)) (node (node (lf 100617059377319) (lf 1157562559697469558) (lf 100617059377319) (lf 100617059377319)) (lf 7583965201) (lf 3293455) (lf 9297978763947629002798)) (node (lf 16174686377) (lf 6107586587) (lf 3260743) (lf 9150566947541339553850)) (node (lf 12416622761) (lf 16577798375) (lf 927820693310300176) (lf 801729253485199368))))) (node (node (node (node (node (lf 1122313) (lf 10804641804) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 15503777959) (lf 711652306357305368)) (node (node (lf 828750302635278472) (lf 141298384551962) (lf 828750302635278472) (lf 828750302635278472)) (lf 9445588753034933305504) (lf 9372058511608756486326) (lf 7600896307069098344464)) (node (node (lf 126455515512999) (lf 91262015406092) (lf 126455515512999) (lf 126455515512999)) (lf 14027432137) (lf 3522833) (lf 9298059828740921819182)) (node (lf 1378133375436873762) (lf 1126021967399051474) (lf 3424585) (lf 9372062984415078187066))) (node (node (node (lf 42334217707533) (lf 141303753916428) (lf 42334217707533) (lf 42334217707533)) (lf 4094074925) (lf 138554573095116) (lf 1134993975837745182)) (node (node (lf 120958896832669) (lf 1157540563961659428) (lf 120958896832669) (lf 120958896832669)) (lf 118211393167559) (lf 1144052860663513306) (lf 9371783744745506291740)) (node (node (lf 128104447402121) (lf 891810587452260366) (lf 128104447402121) (lf 128104447402121)) (lf 1744981) (lf 3178789) (lf 9298239972726016966702)) (node (lf 93091568025198314593222676) (lf 16980353181) (lf 3424597) (lf 9372026965513663807564))) (node (node (node (lf 82209907429036952849055752) (lf 141302814277646) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228309023) (lf 16443662515) (lf 1116992771199516707)) (node (node (lf 270367) (lf 1157562554328760358) (lf 270367) (lf 270367)) (lf 8560262142083443769540) (lf 1056895) (lf 9150395800859894513704)) (node (node (lf 11068316686594672459788) (lf 1107975676205760538) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 47834326425623) (lf 3359023) (lf 9371846809433940754486)) (node (lf 93696104730988573316399126) (lf 106390194915959185433296928) (lf 3408241) (lf 9372081009808703979598))) (node (node (node (lf 47832447049751) (lf 141303753916436) (lf 47832447049751) (lf 47832447049751)) (lf 96718788214909369626001440) (lf 9298276040563618382004) (lf 981902372551442467)) (node (node (lf 125906229469349) (lf 1157560357452955718) (lf 125906229469349) (lf 125906229469349)) (lf 122059751022790) (lf 3350935) (lf 9372080988917983051816)) (node (node (lf 3288702993) (lf 9076599815166644076580) (lf 3288702993) (lf 3288702993)) (lf 8120901717) (lf 3375425) (lf 8043681238323460374586)) (node (lf 3825655833) (lf 16242229476) (lf 3219847) (lf 9372081028500401651824)))) (node (node (node (node (lf 40134926082057) (lf 141297310679052) (lf 40134926082057) (lf 40134926082057)) (lf 12685107379) (lf 62129453998121) (lf 927827290380066844)) (node (node (lf 32437673631771) (lf 141300532297754) (lf 32437673631771) (lf 32437673631771)) (lf 178126521466949) (lf 113643749955258445950812216) (lf 9372062961325334003728)) (node (node (lf 57727112241189) (lf 1125990074983677964) (lf 57727112241189) (lf 57727112241189)) (lf 1728595) (lf 3293463) (lf 8855364992568851546158)) (node (lf 133603213631667) (lf 8389369933) (lf 3162443) (lf 9150512912042392404040))) (node (node (node (lf 43433863553039) (lf 88520752545806) (lf 43433863553039) (lf 43433863553039)) (lf 8389107741) (lf 138553767592108) (lf 1144006672784883747)) (node (node (lf 17044242358287) (lf 1125990074983677985) (lf 17044242358287) (lf 17044242358287)) (lf 126458200178887) (lf 1144052310303523002) (lf 9372080982320913285148)) (node (node (lf 6789194545579406164104) (lf 90162369609748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 64327135043605) (lf 3211559) (lf 9372080992216517935150)) (node (lf 134702322573477) (lf 14967070927) (lf 3514795) (lf 8855401038958056620110))) (node (node (node (lf 936845490254913672) (lf 88520752545812) (lf 936845490254913672) (lf 936845490254913672)) (lf 12819325111) (lf 16846315731) (lf 981886979388424227)) (node (node (lf 1319071) (lf 1157552659529269298) (lf 1319071) (lf 1319071)) (lf 22146564172) (lf 2105599) (lf 9371783751342576058408)) (node (node (lf 1417381) (lf 1125991174495322138) (lf 1417381) (lf 1417381)) (lf 122609976631495) (lf 3162419) (lf 9150512902146787754038)) (node (lf 105015642841239) (lf 2105567) (lf 3506545) (lf 9298140915524447191126))) (node (node (node (lf 118209782161559) (lf 747686058896179222) (lf 118209782161559) (lf 118209782161559)) (lf 1564833) (lf 69827109511223) (lf 1144031961552699427)) (node (node (lf 125355869667493) (lf 1157560358258262098) (lf 125355869667493) (lf 125355869667493)) (lf 122059751022790) (lf 3514795) (lf 9371756733043346669614)) (node (node (lf 7583703057) (lf 9224480012531250675748) (lf 7583703057) (lf 7583703057)) (lf 14564384921) (lf 3547567) (lf 8043708259921224646714)) (node (lf 3825541145) (lf 15638241445) (lf 3506557) (lf 88519812956168)))) (node (node (node (node (lf 110511187435657) (lf 141298250317836) (lf 110511187435657) (lf 110511187435657)) (lf 16845889723) (lf 128108474212521) (lf 774706000279396382)) (node (node (lf 1270046982769180699) (lf 141303753916442) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1026937276964864197) (lf 9445854497302006923448) (lf 9372026936926361485336)) (node (node (lf 89464347790445215167578120) (lf 90162369609742) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 185823505596499) (lf 3195163) (lf 9371900848231422787630)) (node (lf 133053390684339) (lf 14832853197) (lf 3293515) (lf 9298140907827865796680))) (node (node (node (lf 1187857) (lf 90170758299662) (lf 1187857) (lf 1187857)) (lf 12685058205) (lf 8523472943) (lf 927837185984806947)) (node (node (lf 86441664234464075638292494) (lf 801732003941990438) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 57729259970569) (lf 9445872513900345000124) (lf 8855364983772758523934)) (node (node (lf 12550791341) (lf 6125057705276382412822) (lf 12550791341) (lf 12550791341)) (lf 990910679573217476) (lf 3375401) (lf 9150512901047276126260)) (node (lf 1098981675520925860) (lf 17114587351) (lf 3228003) (lf 8855419053356566134862))) (node (node (node (lf 46732801155093) (lf 91270269943828) (lf 46732801155093) (lf 46732801155093)) (lf 12819292319) (lf 2007157) (lf 927853678659469347)) (node (node (lf 303139) (lf 1157540566109143108) (lf 303139) (lf 303139)) (lf 5167947789) (lf 3162371) (lf 8855364989270316662824)) (node (node (lf 11142112670088899641358) (lf 8560036937906308562980) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 118211661586583) (lf 3326259) (lf 9371900852629469298742)) (node (lf 105015642742935) (lf 2105565) (lf 3309943) (lf 9372062999808240975958))) (node (node (node (lf 117659959230615) (lf 1157540563022135318) (lf 117659959230615) (lf 117659959230615)) (lf 1548449) (lf 1684415537855774774) (lf 1144034160575987747)) (node (node (lf 1324083581899038754) (lf 1157562558757945448) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 5436448785) (lf 3211535) (lf 7896026214343152943150)) (node (node (lf 16174686383) (lf 9002812839971183280166) (lf 16174686383) (lf 16174686383)) (lf 16711884953) (lf 3162439) (lf 9298122885732774887482)) (node (lf 12416639145) (lf 16443547845) (lf 711647908310794256) (lf 88519813054472)))) (node (node (node (node (lf 109961364504713) (lf 141300532297740) (lf 109961364504713) (lf 109961364504713)) (lf 4094124085) (lf 9150666052579047833768) (lf 918821190502735902)) (node (node (lf 85837127663781805736280076) (lf 801730904430362660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1630279) (lf 68727731871803) (lf 7600842270470639566876)) (node (node (lf 101716168335525) (lf 945846087204503566) (lf 101716168335525) (lf 101716168335525)) (lf 119861130461395) (lf 3490077) (lf 9150566940944269787182)) (node (lf 64324987412517) (lf 16980353237) (lf 3195219) (lf 9372062992111659581512))) (node (node (node (lf 26939175854089) (lf 141298384551950) (lf 26939175854089) (lf 26939175854089)) (lf 16980091037) (lf 1153054011328954544) (lf 1144009971319816227)) (node (node (lf 122056529404054) (lf 1157540564095877158) (lf 122056529404054) (lf 122056529404054)) (lf 128106595147973) (lf 9445881521099733975230) (lf 9372026940224896368670)) (node (node (lf 12483674284) (lf 747687700647411738) (lf 12483674284) (lf 12483674284)) (lf 48934106587159) (lf 3375405) (lf 9372062981116543303732)) (node (lf 65424633258007) (lf 17114587295) (lf 3211631) (lf 9150666037728258162766))) (node (node (node (lf 1237015) (lf 141300532297748) (lf 1237015) (lf 1237015)) (lf 17114325151) (lf 68727329169461) (lf 981897974504865827)) (node (node (lf 10773132750418941878306) (lf 1157562556342026308) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 647239) (lf 3252619) (lf 9298140890235679752232)) (node (node (lf 1450033) (lf 7231925407792333471780) (lf 1450033) (lf 1450033)) (lf 8191327264458147414166) (lf 3424567) (lf 9150666024534118629430)) (node (lf 9076653869361651925142) (lf 2900002) (lf 3473785) (lf 9372026973210245202010))) (node (node (node (lf 13745439023113) (lf 1157562553255018518) (lf 13745439023113) (lf 13745439023113)) (lf 2105529) (lf 9372063017957968363734) (lf 7600761199080276983824)) (node (node (lf 127005875314855) (lf 6125057697579801018376) (lf 127005875314855) (lf 127005875314855)) (lf 14027448525) (lf 3408145) (lf 9371765740242601426990)) (node (lf 16174686353) (lf 67626072694811) (lf 3293511) (lf 9371927876426256826426)) (node (lf 12416622745) (lf 15638257863) (lf 981863889644052496) (lf 1157533965012746248))))) (node (node (node (node (node (lf 22541666230281) (lf 10804690956) (lf 22541666230281) (lf 22541666230281)) (lf 67623924949019) (lf 1908841) (lf 981868287690563608)) (node (node (lf 972878685320454294) (lf 97867339808794) (lf 972878685320454294) (lf 972878685320454294)) (lf 1613893) (lf 66528440393833) (lf 9371873810140984098832)) (node (node (lf 126456052383911) (lf 738672804676943884) (lf 126456052383911) (lf 126456052383911)) (lf 16174948557) (lf 3178773) (lf 9371846805035894243374)) (node (lf 102816619602099) (lf 137453853442267) (lf 3457353) (lf 9371864833728054919240))) (node (node (node (lf 1207006484530069517) (lf 141304022384652) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8389107765) (lf 138554573095084) (lf 1144001175226703902)) (node (node (lf 120958896832669) (lf 1157552658589745188) (lf 120958896832669) (lf 120958896832669)) (lf 117661570236615) (lf 1144052860663513274) (lf 9371927859933582409756)) (node (node (lf 97318121808009) (lf 1107983372787269646) (lf 97318121808009) (lf 97318121808009)) (lf 64327135158341) (lf 3309861) (lf 9372026949020989390894)) (node (lf 101716973740197) (lf 6376054815) (lf 3318163) (lf 9372062994310682837068))) (node (node (node (lf 96767761850504) (lf 141303619682318) (lf 96767761850504) (lf 96767761850504)) (lf 4228243487) (lf 16846348531) (lf 1144014369366392867)) (node (node (lf 270365) (lf 1157532868319674418) (lf 270365) (lf 270365)) (lf 7969930299079227113608) (lf 1056893) (lf 9371765736944066543656)) (node (node (lf 11879686309) (lf 1125990074983677978) (lf 11879686309) (lf 11879686309)) (lf 65426781003799) (lf 3408175) (lf 7896134305132256542774)) (node (lf 101717107957927) (lf 1827037) (lf 3441009) (lf 9372026969911710318676))) (node (node (node (lf 1252047979033116695) (lf 88520752578582) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1564861) (lf 9298276040562678857908) (lf 1080981565829988387)) (node (node (lf 125906229502117) (lf 1157562556476244038) (lf 125906229502117) (lf 125906229502117)) (lf 122059751022790) (lf 3416479) (lf 9372026947921477763116)) (node (node (lf 7583703085) (lf 9224173767756588924964) (lf 7583703085) (lf 7583703085)) (lf 8120901705) (lf 3408193) (lf 9298059835337991585850)) (node (lf 8120639543) (lf 1908965) (lf 3391869) (lf 9372081032898448162936)))) (node (node (node (node (lf 1188989886728896521) (lf 10804740108) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 138001394393267) (lf 66527500509225) (lf 981870486713819164)) (node (node (lf 50029859676187) (lf 141301337702426) (lf 50029859676187) (lf 50029859676187)) (lf 117111747322053) (lf 113643749955258445145505848) (lf 9372080975723843518480)) (node (node (lf 57727112224777) (lf 801731996492808204) (lf 57727112224777) (lf 57727112224777)) (lf 1522266157846528083) (lf 3408153) (lf 9150512897748741242926)) (node (lf 102266796671155) (lf 6241755165) (lf 3195211) (lf 9371873840927309676616))) (node (node (node (lf 43433863667727) (lf 10804740110) (lf 43433863667727) (lf 43433863667727)) (lf 12685107381) (lf 8523751503) (lf 927836086473162787)) (node (node (lf 34636696870935) (lf 1125990077601628196) (lf 34636696870935) (lf 34636696870935)) (lf 1646665) (lf 114852675792889672658288700) (lf 7600842271570151194654)) (node (node (lf 8560118009301034123428) (lf 747687700647411732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 102762974726248130400632852) (lf 3260711) (lf 9371765743541136310324)) (node (lf 846777897163571364) (lf 17114587355) (lf 3539297) (lf 9150548944137946316878))) (node (node (node (lf 936845490254913672) (lf 10804740116) (lf 936845490254913672) (lf 936845490254913672)) (lf 12819325087) (lf 16846315699) (lf 1135009369000722467)) (node (node (lf 1319069) (lf 1157559256599134258) (lf 1319069) (lf 1319069)) (lf 22146662476) (lf 2105597) (lf 7600959370658021179432)) (node (node (lf 1433647) (lf 6567788577942053109796) (lf 1433647) (lf 1433647)) (lf 135804653068499) (lf 3195187) (lf 9298086854736732602422)) (node (lf 100617327796375) (lf 1826977) (lf 3539313) (lf 9371927891819419615318))) (node (node (node (lf 118209782210711) (lf 1157516373765963798) (lf 118209782210711) (lf 118209782210711)) (lf 2105535) (lf 66528440148023) (lf 1080983764853276707)) (node (node (lf 125356406571173) (lf 1157562557281550418) (lf 125356406571173) (lf 125356406571173)) (lf 14899863750) (lf 3178761) (lf 7379517380278345973806)) (node (node (lf 11879702701) (lf 7231925408891845099558) (lf 11879702701) (lf 11879702701)) (lf 14564368537) (lf 3178821) (lf 9298086856935755857978)) (node (lf 8120639529) (lf 2007269) (lf 3383707) (lf 88519813005320)))) (node (node (node (node (lf 110512261177481) (lf 91270269943820) (lf 110512261177481) (lf 110512261177481)) (lf 16845856947) (lf 132506789159081) (lf 783713199668355102)) (node (node (lf 1270064576834289691) (lf 141304022384666) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 125358017413317) (lf 2056315) (lf 9372080980121890029592)) (node (node (lf 89464347826477860678582280) (lf 747687700647411726) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 120410953392339) (lf 3244315) (lf 9150548926545760272430)) (node (lf 133053390700723) (lf 16980353243) (lf 3391821) (lf 9371927884122838220872))) (node (node (node (lf 9346855575561) (lf 90168610816014) (lf 9346855575561) (lf 9346855575561)) (lf 16980091061) (lf 201218144714798) (lf 963865983540641827)) (node (node (lf 86441664369572614550798358) (lf 1157522971909570598) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 99135164195684672269221896) (lf 2089087) (lf 9371873817837565493278)) (node (node (lf 1433773) (lf 6567779563046216957974) (lf 1433773) (lf 1433773)) (lf 1098999269854716114) (lf 3424553) (lf 9371873829932193398836)) (node (lf 1499191) (lf 14967038111) (lf 3260771) (lf 9150566958536455831630))) (node (node (node (lf 46732801187861) (lf 97867339808788) (lf 46732801187861) (lf 46732801187861)) (lf 17114325175) (lf 68727597867093) (lf 981896874993221667)) (node (node (lf 319523) (lf 1157552660737228868) (lf 319523) (lf 319523)) (lf 12249052440094493409292) (lf 3187075) (lf 9150512894450206359592)) (node (node (lf 11879702695) (lf 9002758795676143108132) (lf 11879702695) (lf 11879702695)) (lf 135804116164759) (lf 3391797) (lf 9371909859828724056118)) (node (lf 135801968320663) (lf 2105561) (lf 3408249) (lf 9372081014206750490710))) (node (node (node (lf 963870386419859607) (lf 1157552657650221078) (lf 963870386419859607) (lf 963870386419859607)) (lf 2105533) (lf 135805995245751) (lf 1144046255204073507)) (node (node (lf 1324087979945549858) (lf 1157560360539963508) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 7583965257) (lf 3244303) (lf 8855256906177794457646)) (node (node (lf 11879686313) (lf 9224317884044176670758) (lf 11879686313) (lf 11879686313)) (lf 1794139) (lf 3211591) (lf 9371909862027747311674)) (node (lf 12416639129) (lf 16443547813) (lf 783705503086960656) (lf 141296371187720)))) (node (node (node (node (lf 109962438246537) (lf 141301337702412) (lf 109962438246537) (lf 109962438246537)) (lf 4094124077) (lf 9150666052578913616040) (lf 927828389891694622)) (node (node (lf 85837127663781805736230924) (lf 801730902282879012) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1468220762757857351) (lf 69827243499579) (lf 8855220867485170778140)) (node (node (lf 92919941079177) (lf 1107975676205760526) (lf 92919941079177) (lf 92919941079177)) (lf 133055269994707) (lf 3359007) (lf 9298140893534214635566)) (node (lf 64324987297813) (lf 14832803997) (lf 3227987) (lf 9372081006510169096264))) (node (node (node (lf 44531361882121) (lf 97867339808782) (lf 44531361882121) (lf 44531361882121)) (lf 9298010295745849426076) (lf 16577896691) (lf 981883680853491747)) (node (node (lf 999903581619609750) (lf 1157552658723962918) (lf 999903581619609750) (lf 999903581619609750)) (lf 110514274869385) (lf 1153061709118423230) (lf 9372062969021915398174)) (node (node (lf 1417261) (lf 801730896981164058) (lf 1417261) (lf 1417261)) (lf 65427317907539) (lf 3391789) (lf 9372080995515052818484)) (node (lf 65424633159703) (lf 778329) (lf 3244399) (lf 9298239990318203011150))) (node (node (node (lf 30238650343447) (lf 141301337702420) (lf 30238650343447) (lf 30238650343447)) (lf 516153) (lf 139104664330421) (lf 1080977167783411747)) (node (node (lf 1315075283132653602) (lf 1157540566243360838) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 5302181903) (lf 3285391) (lf 9371927866530652176424)) (node (node (lf 3288719377) (lf 7305712384087305895972) (lf 3288719377) (lf 3288719377)) (lf 9076798002144061571222) (lf 3473719) (lf 9372026953419035902006)) (node (lf 9076653869361651826838) (lf 1892581) (lf 3506553) (lf 9298276025712291807322))) (node (node (node (lf 84628054252200188107210772) (lf 90170758299674) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1450145) (lf 9372063017957968363702) (lf 9371657637358869921808)) (node (node (lf 127005875364007) (lf 6567779555349635563528) (lf 127005875364007) (lf 127005875364007)) (lf 14027448521) (lf 3440913) (lf 8855274920576303972398)) (node (lf 1466419) (lf 8255135771) (lf 3342663) (lf 9298239979323086733370)) (node (lf 16711622837) (lf 15638257831) (lf 1080943082922598416) (lf 1157540562082611208))))) (node (node (node (node (node (lf 40133852274697) (lf 17247141900) (lf 40133852274697) (lf 40133852274697)) (lf 11584834534455804051482) (lf 66528037642313) (lf 711654505380560924)) (node (node (lf 7969822190145161576584) (lf 141299189956634) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1459212463857270853) (lf 113643749955258445950943320) (lf 9371927853336512643088)) (node (node (lf 126456052433063) (lf 747687700647411724) (lf 126456052433063) (lf 126456052433063)) (lf 14027399313) (lf 3227927) (lf 7896134300734210031662)) (node (lf 133602945179827) (lf 137453719216338) (lf 3490121) (lf 8043708267617806041160))) (node (node (node (lf 25840603766799) (lf 10804690958) (lf 25840603766799) (lf 25840603766799)) (lf 4094009373) (lf 131956697825452) (lf 927833887449874467)) (node (node (lf 120958896832669) (lf 1157559255659610148) (lf 120958896832669) (lf 120958896832669)) (lf 126457663258823) (lf 1144052860663316666) (lf 9372026939125384740892)) (node (node (lf 101716168319113) (lf 1125997771565187086) (lf 101716168319113) (lf 101716168319113)) (lf 46734814781461) (lf 3326245) (lf 9298276001523035996206)) (node (lf 134702591025331) (lf 8523603999) (lf 3408225) (lf 9372081008709192351820))) (node (node (node (lf 114359947894920) (lf 141303753916430) (lf 114359947894920) (lf 114359947894920)) (lf 8523341871) (lf 16577880275) (lf 918836583665713187)) (node (node (lf 270361) (lf 1157533967831318578) (lf 270361) (lf 270361)) (lf 8560262142083443769480) (lf 1056889) (lf 8043618178033072422952)) (node (node (lf 1450157) (lf 801731996492808218) (lf 1450157) (lf 1450157)) (lf 65427317907479) (lf 3440943) (lf 8043708257722201391158)) (node (lf 101717107859607) (lf 1827033) (lf 3457393) (lf 9372081013107238862932))) (node (node (node (lf 100615985504407) (lf 738678859641421846) (lf 100615985504407) (lf 100615985504407)) (lf 1564857) (lf 2023543) (lf 1117010363385823267)) (node (node (lf 98967590600869) (lf 1157552661676752978) (lf 98967590600869) (lf 98967590600869)) (lf 13960339654) (lf 3449251) (lf 9372080991117006307372)) (node (node (lf 3288670225) (lf 9224263839749136498724) (lf 3288670225) (lf 3288670225)) (lf 8120901657) (lf 3440961) (lf 9371846811632964010042)) (node (lf 3825639465) (lf 16443580645) (lf 3416479) (lf 88519812939784)))) (node (node (node (node (lf 1188989886728962057) (lf 17247191052) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16845873339) (lf 1621361843598065704) (lf 1134992876326117404)) (node (node (lf 50031738724379) (lf 141302814277658) (lf 50031738724379) (lf 50031738724379)) (lf 125907840344261) (lf 113643749955257345633878072) (lf 7600770210677578252312)) (node (node (lf 89462576903014139050622984) (lf 90162369560590) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 185823237144659) (lf 3473689) (lf 9298086850338686091310)) (node (lf 1089973376620331187) (lf 8389369885) (lf 3244363) (lf 8855419050058031251528))) (node (node (node (lf 1216014783430656015) (lf 17247191054) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12685107373) (lf 8523751471) (lf 981879282806915107)) (node (node (lf 34636696870927) (lf 1125990075454144548) (lf 34636696870927) (lf 34636696870927)) (lf 57729259987013) (lf 14020102025499227422780) (lf 9371756724247253647390)) (node (node (lf 8560118009301034123400) (lf 1125990074983677972) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 134704470319301) (lf 3309863) (lf 9150485879449511854132)) (node (lf 9002857885867424759972) (lf 14967070879) (lf 3162467) (lf 9298122896727891165262))) (node (node (node (lf 29139004497941) (lf 90170758299668) (lf 29139004497941) (lf 29139004497941)) (lf 17114325179) (lf 16309182643) (lf 1144016568389681187)) (node (node (lf 1319065) (lf 1157560356110778418) (lf 1319065) (lf 1319065)) (lf 22146662478) (lf 2105593) (lf 9371846801737359360040)) (node (node (lf 3288719399) (lf 7305658340891777351716) (lf 3288719399) (lf 3288719399)) (lf 122609976631447) (lf 3277107) (lf 9371873831031705026614)) (node (lf 135801968418983) (lf 1810649) (lf 3252619) (lf 9372026971011221946454))) (node (node (node (lf 100066162573463) (lf 1157522970835828758) (lf 100066162573463) (lf 100066162573463)) (lf 1548473) (lf 69826975031351) (lf 1117012562409111587)) (node (node (lf 1368103) (lf 1157559260223012968) (lf 1368103) (lf 1368103)) (lf 5436465169) (lf 3211529) (lf 7600878309163263246382)) (node (node (lf 11879702697) (lf 7305712385186817523750) (lf 11879702697) (lf 11879702697)) (lf 16711885001) (lf 3293509) (lf 9371873833230728282170)) (node (lf 8120639513) (lf 1876165) (lf 684626310546522128) (lf 141296371138568)))) (node (node (node (node (lf 110512261243017) (lf 141298384551948) (lf 110512261243017) (lf 110512261243017)) (lf 1126004373065261234) (lf 9150666052579048063176) (lf 810734797835231262)) (node (node (lf 15944730714125) (lf 1157516374705487908) (lf 15944730714125) (lf 15944730714125)) (lf 125358554284229) (lf 69827377979483) (lf 9371657643955939688476)) (node (node (lf 89464347826477860678565896) (lf 801730896981164046) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 133605092925651) (lf 3277083) (lf 9371909855430677545006)) (node (lf 1482805) (lf 14832853149) (lf 3490125) (lf 9372026963314640552008))) (node (node (node (lf 26939175854093) (lf 91270269943822) (lf 26939175854093) (lf 26939175854093)) (lf 12684992669) (lf 201219084238894) (lf 981880382318559267)) (node (node (lf 86441664369572614550765582) (lf 1157532867514368038) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 99135754527527676485877768) (lf 8523833463) (lf 9371900839435329765406)) (node (node (lf 1532077) (lf 9076536757075279380502) (lf 1532077) (lf 1532077)) (lf 1098999269854716100) (lf 3457321) (lf 9150666023434607001652)) (node (lf 30239992635415) (lf 17114587343) (lf 3309923) (lf 9298140911126400680014))) (node (node (node (lf 1243022086335823893) (lf 141299189956628) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 12819226783) (lf 68727597867061) (lf 1144026463994478627)) (node (node (lf 417827) (lf 1157559257807093828) (lf 417827) (lf 417827)) (lf 120960239378628) (lf 3195139) (lf 9371909852132142661672)) (node (node (lf 12819226791) (lf 9076545771971115532324) (lf 12819226791) (lf 12819226791)) (lf 135804116066455) (lf 3359031) (lf 9150566945342316298294)) (node (lf 7010591510958326464662) (lf 2105553) (lf 3424633) (lf 9150666044325327929434))) (node (node (node (lf 117659959279767) (lf 1157559254720086038) (lf 117659959279767) (lf 117659959279767)) (lf 1515697) (lf 140204310192311) (lf 1144050653250650147)) (node (node (lf 1324087980348203042) (lf 1157562559563251828) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5436416017) (lf 3260687) (lf 9150404811357684154414)) (node (lf 11879653521) (lf 8255135827) (lf 3227975) (lf 8855419042361449857082)) (node (lf 16711622839) (lf 15369543845) (lf 837748699420712976) (lf 747686057956655112)))) (node (node (node (node (lf 24740957921293) (lf 141302814277644) (lf 24740957921293) (lf 24740957921293)) (lf 4094124061) (lf 16980517069) (lf 981871586225446942)) (node (node (lf 12617777309) (lf 1157522971775352868) (lf 12617777309) (lf 12617777309)) (lf 179225630408775) (lf 1702429936633724986) (lf 9371729701549977747484)) (node (node (lf 128104447402149) (lf 1125990074983677966) (lf 128104447402149) (lf 128104447402149)) (lf 133055538430163) (lf 3408159) (lf 9371927869829187059758)) (node (lf 93089501971846011145191444) (lf 16980353229) (lf 3277139) (lf 9298086866831360507980))) (node (node (node (lf 82209907429036952849072140) (lf 141299189956622) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228341815) (lf 16846332147) (lf 927841584031383587)) (node (node (lf 122058542678175) (lf 1157559255793827878) (lf 122058542678175) (lf 122058542678175)) (lf 128106595147913) (lf 1153061708849987774) (lf 9372080983420424912926)) (node (node (lf 11068316686594672459788) (lf 891802890870751258) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 52232641470487) (lf 3457325) (lf 8043618185729653817398)) (node (lf 93694038668630720082395158) (lf 761937) (lf 3285391) (lf 9372026966613175435342))) (node (node (node (lf 47830836387863) (lf 141302814277652) (lf 47830836387863) (lf 47830836387863)) (lf 516145) (lf 9298276040563618513108) (lf 1117005965339246627)) (node (node (lf 1315079681447600162) (lf 1157552660871446598) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 647183) (lf 3293443) (lf 9372026945722454507560)) (node (node (lf 7583703087) (lf 7748434241857140441124) (lf 7583703087) (lf 7583703087)) (lf 9076798002144061472918) (lf 3391803) (lf 9372062982216054931510)) (node (lf 1515577) (lf 1990885) (lf 3187075) (lf 9372063002007264231514))) (node (node (node (lf 84628054252200188107210760) (lf 90168610816026) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 2105521) (lf 9372063017957968232630) (lf 9371702673355143708688)) (node (node (lf 100067236446375) (lf 6567788562548890320904) (lf 100067236446375) (lf 100067236446375)) (lf 16174948559) (lf 3457297) (lf 9371783754641110941742)) (node (lf 1378131176279400482) (lf 1126021967399051474) (lf 3375433) (lf 9372026955618059157562)) (node (lf 12416524441) (lf 16577781959) (lf 1143993478645309456) (lf 1157552656710696968))))))
set_option maxRecDepth 524288 in
private def p17400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36e06d85230a4a135427085290ade0a2c07a88b6893f229446a849f01b5136629283278b4a15ba0a7c4cb064e1344266842504f609d40a789ef0e59127e29384e30515104607a852b0a5a136426e85e10ba2127c239837506720c820a7c4cb099e1d7c3a1836509a21d7417a84cd03321d84260827f04da115c0f488ef091e105c1fe85d7117e139c2e28439029e056437d432789a2133421184250996133c3af876104f60c9c4f4841107c6113c4dd872d08ae27824f4c4cb09a213342128423064e0664267875f0ec209ec47784570e5a26ec22789e903290c9e26784cd07ae0f54220845f07c60a3420889ed0585066626584cf0ebe13443ae84cd07ae0f542028409080e1b143a1832703320fb422084250846117c4f6828d058506664f584cb099e1d7c266876109a21d7420486c504f627c421289bb0e5a115c46684d30996133c3af84cd0ec21cb422b819893e327ac26584cf0ebe13343b0827b04ea0fc40d7872d08ae23340ccc199114d27ae193827b04ea113c0ca819113d20fc40d949e989a2133409b8424864f132c268875d099e1d7c2038743099a27a41938425084627ac14684cd09961d84267875f0ea611544f049eb899613443ae84cf0ebe1024362827b04ea27ac4f7c0e103650c9e4f484cb099e1d7c266876107aa0f4c1f783310ea61154474832711ad27ae26584cf0ebe13343b0872d08ae23a41ea83d30662235c3a98327864e21824f4c4cb09a21d74267875f080e1d0c20486c5080a13341eb83d507da10944f582c313da110c4f449ed899e133413f827b07c6118420180e1025927a61ea83d30666132c267875f09a21d7420486c5099a09ec13a89e908c927ae26884cd07da108c21284cb0eba133c3af84070e861024362827b04ea0a3422f8465088627a607081ac93cf23cc1bb88e690c7218c242885e93cb023c24d88948bbf177c2d749e387e21092350c0a70d412786448882109960f4c13a8281014a1a8404b886093bf09d413684db042d06660cc886093bb0b6c47249db87ea268e22189a289db177c27649bf937e03da4ecc19d01bd0e5e1cb80a493af093405f49d584da0f2c05f49d3819a028a4e8c31b07010e66146839905ad273e2b2826286370c6c18e844b070927361fe810693970384098447f88fe0f84240459781f2075a1d0c5e70a790e2e06683a10149050e1c5814305aa15042d5859692d30de44b449c98bce15521b7c36f092514562e78514938b11340ca481382ea08c407088119026204414148ad915a22c414149bd819e26ac1ea82829377038411881ae93730f941f14083819e020a05cc0cb017126d614682c89367033c1b880869357033c043459d8196093405c44f389e6178c2c644f58a96167219fc5cf09e90cee19f833b078523d622483e281e726fc07945098b7e14223dec4d1099a132c3e1842f0f79221e26884cd07ae0f4c09a842508520fbc16b4757888e26ea271c4e30ae114c6298857d8542138c2be45138156025401885130e9f178c279474981aa26e407b45a181aa1344267841708320ab4084829f01e615ec2d2852e8b370f4c1e583808b1f0d042a8c2a1062615d42f1859a8a97173c2c744db899a132c3a484a709460f7c21f84450896113410180d509b6232447488eb1356152c26a852309a2133421284d3027a228c0cd80de89b7080c06a874f0b3a168426d84e10b1e15443ab88f513561344266842305a2221c16649ab81aa26ca47ac8cf1356134c454475781aa26d4466474f8e9e1d5c46681b911e91d5e3ab81b911260de44de4757899e132c4678887062611b423787de8e9f080c13680ef04f6076406a87570e9e0c4c2a7888786f2221a3abc4cf099a233c47a889306f21d5c0c087588eb70cd43a9474f89a2133426589c50eb611a43ae874f08621bec4e3c133084927161eb89c187960ba24cdc4e30a4d26462268215094916662b6859889a7134426689c08003000426980de8a0b177c282474987a60f2c4c88380862310cc21787488303115c22a818113360c424e1c5a50b41167e2df859e9383052c212475b89a2133c265875f0eb610b43a549bf87b614ac2f185b0937b0c441948862935b0c4c0c1899b8b4216942a8499186ea03bc06a84cd0996112c2528203042a26b44dd89bd133626442a781b9136d266e4cd82cf137e0b6c47149bf81aa06e42a7c3db0a9e060a4dec0d506ea260c16782df107d26ee26784cb04f609b423d847d06aa075a4dcc52b09b215340c149ad86ea26b202cc09700b126de0db8878936b23d44d9c1b9030526c62a585df0a4526b61ee84d1099a26b41688422935f133c266827b04ea06b423049ad81aa26724d5c19b030113c62ef84f092fb25f42c745b589a21334211454f8b6a16fc2a749a988de1ca24d3c46f134b11b43e049a3899e13340d584609343260c167499f8b4a164a4cec9830599266e06a89839306163a4ccc2a1132f26142c649958b1615b62ef856c9327133c265835108f526461eb83cb06a6263e17482aa89bf0f6c2db84e109be00024c6c4d109961c6438f842d059d134e29185df09a5262e2ba898989b2135e26b8000930f0f6c15085b1130b178c2ba498389b616ce2d983da93031ee421787b292ff11ec0e8835a92fb173c2d9497b85b60b3a4bcc0d501ed05fe06b817e92ef09fc13d80f90259) (ReplayFast.packedGroup 6 0x134426583cb0502019c06d823f13ae1dfa034c28104f60f5404484cb099e13443f083610b4e13343f1838f018a130400b879705ee0f0c1d289d50d7500ee26584d10aca13343f1822b018a133c3f084c100d201ac35d80db03ca090c13184cb09a20f5c140827f0b02118201bc5650a3e143426684cb09a21f8c11580c5099e1f8426083d7050209fc0f487530d2602c41de836106ca1f3c3cb86b700d201ac35d80db0486098c02486890076134426583d504f6097c0b380370dbe02dc00b86bb00d226aa01dc4cb09a2133c3f080b106ca1e5c1b087cf077a14343a9869303d2159428f84cd0fc608ac06284c1101601a403586bb01b6090c13180b702ce00ec36f80170fd102c626584d1099e1f8428687530d2607a426687e308ae175427d80c509820f54140827b091e0ad402a80890f8a000c05880b30d121c942c080428e4b134426582f305ee03743cb828d0d5d160626884cb02c6057437281350e4902ce00880130b5d02c6140827b0996134426787e10a1a1d4c34983d5056a02140f484cd0fc6115c26085d50916159428f822b018a0f5c13f809700721f3c034806b0d76036c12180b104c600dc23040398b4e147c26684cb09a21f8c1c780c5099e1f8426083d7050209fc23680db00ce1aec1d283c3016600e4230c0490d110ad626584cf09a21f840f484cd0fc6115c26085d50916123c28687530d26065c4038861099a133c231828104f60f54044800308ce169c2c084cb09a21f8c1c780c50fc213041e58461050a0fcc197885d0eaa0a343cb85af00221a2417b83c3056a0cf414d83590f9d1d5626584d101ba0a5401080130d1111861f684608ea707a40628367009e01f23a1c86310c11cc626784cb0802073c224847c8a6f172429b472d899e1334197844108bd1bee2b382628d9f200403d88608d8b0fa420b46bd86fa1f6a2abc5ed0aad1ade140827b07aa0212357c3d707a60b5a350c5dd0b561442348c15f087116162058584813b08ac04e422588ae08922e1c1e9091d16be26884cb0b5e101c2e145af89a2132c2d787968d0309fc13d89ca8cfb134426683e50849195e2f6851c840b08142a7464581a6035c44f45e1899e132c13d826d03ae076421e83ff06ae11ea2e1c40d0dbd16be20486ce8b0b00243ff457186b611ea2b7c4cf099a132c3f2846d0fa9002e26884cf0836132c3f086930dbe1e5c206800b0ffd14b646789b7118114a626884cf07ae0f5413f827b02560b141fe84168a4f0ddc47b41ad84f609d40d6452589a2133c1fe8123083113a64c5829c88c3133c26683d507a6118423184410665138e1eb828104fe005402644e18372136c47c44d987d6134426783fd023e1062143c1b901b5053e2d783da81cb0f6c4be82ca81bb137426c8197099a1344214813d0996195c26787a50f4e1e8c1eb83d507a6037422a87a101ca16d41ee83df07ca0fbc198814f090a101c3c282c31326236414388a8829f22940a788d481cb1334268814b0851037626c84cd09a210a42658657099e1e943d180dd01ca108a26cc4cd09a210a42658657099e1e943d387a30e62137422b814b01bb13342688429027a229c2da83e507de23bc46b840708120a2426c80dc89bb134426683ed0845135628c85e70a19127e22981b2883b13442678419002e105a20dc41d07ba106a1e0c0db00ba078c26884cf099a132c26083d3050209d41e08453093e1afc35d86bd080e0efc0538696893f016c1e5828104da0302232c48f0572176c2e4858488c711941ef84628783016c06d805d093e0f2c140826d0782030415684d1099e1334265827b04ea1afc35d86bd0d6e101c22a8053100223bc35783e5083a04a40d9449f89a2132c1e5828104da0bd406086ba87830f541e9833709a2132c1eb83cb050209fc13683c101821aec0b580490cf90f0614283cb050209b406084d1099e132c26086bb0d7a101c15c84390b0617642e24199851a0cda06dc4cb099e1d7c266876107aa0f4c0cc80db07de0f941f688ef08aa0cdc3a940db8996133c3af84d1099a0f541e9842301b60f041b183650ea61d0c1468332882305ac17c8438844b089425843c181b6132c1e9828104ea0f0435081990996133c3af84d10eba13343b084c107aa0a0413d838f045612c41df85e504c207b40f784e50d8a1a442e180890872005c17a87428783132c267875f099a1d841ea83d308a611543ad43bf84560e3c24784b1022f17542f385e481b7134426681990996133c3af875d0ec213041e9828104ea036c36281ed02d2127c08b848f0baa175c27284e70bca171421c83bf096208ac3504117822e036426884cd0846109426584cf0ebe0f541e9836106c60d943aa87530e860c5c1468337135e04dc0ca4117893e132c268875d01b61b140b484cf0ebe07b40cc84c107aa0a0413d8411091e0f041b384390d22171404484e7000614d408b449f899a132c267875f0ec209ec13a845308ae1cb426981b28823132c268875d02d2133c3af81ed033213041eb828104fe175c2ed84e709d2171429b8439022e0be4001804d0d01053e0a7828a850f0a1c0a7c5711336037a06dc4d1099a108c1688425027a06642658645099e09ec13a8109029e110422f846107c60c8c197819701c206b40ca8203093e0ff41fc80db04fe09ec13a826d112e22a426d84111159)) (q (ReplayFast.packedGroup 6 0x132c34f84cd09961cac38f89e50dfd00f6047889480730f2c1e9837f07ae09fc14080490996207c3ff884311ce23cc01a83770d0d00de45e88f10372232a005c4d109960f4c14082750016029c353400b899613441eb828104fe09ec13a826d006e016c01c804d137a1a24349800b01ba00843f4807b100d00ee34084130b69002e26584cf09a21f8413f826d04ea09ec01b805b007226f434983d70502013434484cd0fc600ec01e845508ae1f1439c83990f2e002c00387e9003e27bc372403d8076132c268827f04da09d413d803700b600e44de86cf0d2500ee1eb83d305ae0fbc26584cf09a21f8413f826d04ea09ec01b805b007226f434981ef06ce0a040268689099a1f8c115838f018a13041ea83cb08a61cb425885e509ca169c2ea848b08ce0d743e78345068e20743fe803d078500e601b805b099a132c26887e304560e3c26787e109820f5c1ea83d3079609ec136800300be1f1401c81170d260d9c0f780990076114c04d80dd07320b5c3cb832f078212c41df85e50b5e13942ea848b08ce0d740ee87cf01f60d141a482a911b9026e06284cd099613443f1838f0456000c02f87c5007202c40a1809a8077031426684cb09a21f8c1c7822b0006017c3e280390162026c01d817d01b900ee26684cb09a21f8c1c7822b0006017c3e28039022e1a4c26787e106ce07bc04c83d507a6013c39c827b04ea0cdc0d980c50162026c1eb828104fe0a3401d40b189961344001805f0f8a045c34984cd0fc60e3c1158039099e1f841b381ef0132013c39c803709820f541e983cb04f609d428d84eb0bd602cc22983370362068c06e828d0f2e0f042578185092a02c20d1c4cd099613443f1838f0456000c02f87c50072045c34984cf0fc20d9c0f7809907aa0f4c0598453009e1ce413d827503660cdc1fb82d10b6902ce28d84eb0bd6132c26880b28133031404c4039806e016c26884cb07aa0f2c140827b04da02f435d808b011a1dfc01c87da80bf00dc02d84cd099613443f1822b071e133c3f084c107aa0f4c1e5828104f609b422a8363034602f435d808d0fb60e141c08495061612b42f484e70b460cb4028805e8347132c26784d10fc213343f1803700b608ac1c783d5050209ec02f8363018a07bc02880998102135404c419984f609b40eb840103b5045e01b805b0d6d00e601c805f810a1a4a01cc4cb09a209b41e5803700b60a0405e86bb099a1f8c26787e109820f541e9836703de017c02e87cf01b60c541ae838308ce11e423a849507c600e4229845706621ce41fb8185035900e6115838f095a045c2454037899a132c26887e304560e3c26787e1098209ec13a803709ca179401c82250962127c39c4039899a13441f8842309a2132c26687e3099e1f84115803709ca17941c784c1096211543e2845300720f541e9819882fb1344265814387ae0a0413f802108c102761fb829880d30fdc14b403981b200dc27285e50aaa133426584d10fc608ac1c784cf0fc2130401c809d00d21ce422b81e9095a06840be8495099a132c26887e307a60f2c13a826d042e02c63bf849b070a1f6a04ec4d10996133c3f085af0836207c04b888e80d3036401b84e50a7a132c26880e10dca133426584d10fc608ac1eb828104fe0124344801f02c604fa01cc03907ae09fc14084cb09a213343f1838f018a00dc2728519013a133c3f0822b0aaa036403487390077118426884cb0066007c01d86e480d3115c0f481a28077038400e4039806e139426584d10286114c01d80b1099613441eb827f0502013434484cd0fc60e3c062803709ca14640a184530076027401080dd00d21f141ea8039136900ee26884cb00d21f141eb827f050201343448595099a1f8c1c783d507a600ec19b8285051a037401082f305a9050e26884cb006e13942f280b3899a1f8c115838f098212c201dc4cb09a20a0413d83d501121a4c027873907ae09fc02686890f2e002c01d80e1003e1b92058c797099613441eb827f0502013434483d504f602243f780070d2501a626584d10bca13343f1822b071e133c3f084c108aa12c201dc4cb09a20f5c13f8281009a1a241ea827b0fd2001c04486928073136426584d107ae09fc140804d0d1200dc2728519099a1f8c115838f018a0f4c1e58039051a0374010809b102e136c41283850d7900e61f584d9099613441eb827f05020134344803709ca179426687e3071e133c3f084c107aa0b141fd84190072007c37280e1044a1ce201cc3d507a60a0413d880b01120ccc19b835313b617840394037899a132c26887e30456031426787e109820f5c1ea83d3050209fc28685d5006e1ce401c869306ce07bc03f807d0006014402687c50d12001400386df0f2e01a406c80e10dca007c05882c900760cda058c163050a0a3406e82f3028501a6260827f04f609d40d981310077114c202848e80730f54140827b010a175426584cf09a21f8426083d7050209fc01d87cf06c201a4344804d0166004400986df083607b440f885f091a025c01c40698996133c26887e100761f3c05881ed00d21b7a058c4cb09a200ec3e78565018a133426584d10fc608ac260858104c6169c034828104f60f540448033003a132c26784d10fc20d8426687e3071e031426083d7079602c435d83a507860bcc17780dd0f7e1abc15e82e48163) (ReplayFast.packedGroup 6 0x1f94005827b04da1fa408a80050f3a1b8c146881303ad013626684cb05020f5c1ea827f04f601fc025868d01121a54095808102d201341634169899613341eb827f050201fc025868d099e1f94005879d080e013442187ff006a207a026c4d9009904ae40387ef006a20a208ac36705f205ac0648407000e010c15c85030ad6162203fc4cb099a002c26787e500fe10243718115023a013208ac00b0996133426787e500fe101c3ce84090dc6005c34a840504fe09ec09680810147004426684cb099e1f9413d82750e8621840d988510e621cf40cd88568103004426684cb05020f4c13d8275014e06cc355804f0e7901fe26684cb099e1f9403f82ef00fe028c04082c10256132c266800302d217342b585390b8e17242ed84cf0fca130408a86e3002e04a434a836700fa123a0b4c00b098210e208ac11501de0132095c4cd0996002c14083d704fe0be4063c0490d19031642f81b3033a1cf2051c00b099a132c0b4816b0dc60054346407f80fe020642188df099a132c1eb83cb05c20bac3e140678022133426583d507a60a14195806680ff133c268841b024601361eb83cb04fe09b4026407d8022133426584cf0fca0f541e9827b04ea06cc19b873d08b21f1a033c3370f8d01361758159099a132c3e1800b08621caa01fc7fb006a206a01dc5ab0a01004e0b582f9007d0046008840507da114c26684cb099e1f9426884c105020f541e983cb04f609d4136803b0006149402682bf014e1aac06280130d2a07bc1b3848f0bae17742ec85ab0b8a144403f805b00ce138c20c83f906be077412f4067880a002c26684cb098210443464013899a132c13a83d30502029c35580c5002200ec0268003080a0fb426783d7083a004c1f0868d08be019c01083990f4d019e00582f902d6130402185010b56172c208404d8022134426783ed099a105c1fd84cb00160f5c1e5867d026a0b8c39584310f8500ee1eb83d500ce00ec01c82c48077133426584cf0fca0a0413d83d501121a541b381ef08a6004420284c1091e17742d58511018e020402d807f00ce0f5c1e9827f04ea01f414680a7009a1aac3468753000a1cf4371803b03ad01f626684cb0982114c0088405050209ec1ea80890d2a133c3f2808100b601f41e982750f8e014405186aa810300e403384cd0996133c3f28453050209ec1ea80890d2a07bc008840509820d9c24785d70bb217141f6800b09a20f5c1e5826d058a06b41ad80810886117c14687a705e204ac0be876103ba0ff420c80f90d221caa095c4cf09960fe423d408187aa0f2c1ad84cf09960664040843d08f5020626684cb04f609b41644067899a132c26787e508a60a0413d83d501121a540f78011080a13041b3848f0bba16ac28883ed09a20f2c13f826d0f3a106c20b83f907f60ff409589a303b21d84033835f02f9019e26684cb099e1f9434a836703de031c14083d704fe016c179807e80230a041e98275014600441eb83d5056a132c26686ab099e1f94005879d080e045a008c4cb099a1aac0628453099e1f9400584c105020f5413d8285035a02043ce82f5080e0d9442f88e7062a000c16a82b904ba09840f281ed03de15fc2c385830ec21b8c34a85ed0b56176400880850a3a177427e868d00b601ac033848700861f5435f8097067a02d218ac00b099a132c26787e5080e0a041eb83d504fe09ec04487ff0d2a0bce003804d0d19020626584cd0d560f5c1ea808100720b1a040c4cd0996133c3f2808105df07b40f786e3002e1a52040c2bd000606b422984cd0996133c3f2800b09820f541e582f30d2a0d9c18a84090dc60054346816b05f20204245846706b21f5419687a7051a1f1c028885d05de216a196c0c5071a0084021850309fe15ac2e485ad0a1e0f0c1a3807e8103002c17c816b099a132c26787e506ce03142eb85dd0bb216ac27e85110086020401080510f4e0a343e34315899a132c26787e505e61a541b382bd000606b40628453001613041ea83cb10be239c24780510bae17743e385d90b560a342d485110f4e01fc178838d00b60cec1ad87d485e70af400181ad018a0fb422984cd0996133c3f2800b0982004c00b868d0dc605ac17c840911ce237c17788f1091210f42eb845f0bb20a3427e87a70042010a177c4cd09960f541e5846706820d643ea42d585ea101c1b284648593076c12f42b580720b0a0ccc4cf099a132c1ea83cb06b606643b0847f02f9097e0be8760845710f41f383f907c508962c2879c83af13442668428835b0fcc396417d899a132c2b7817d0fa901f606381ef06ce01f4350848e8347134426783fb083105f6030887882870fcc1f140b181621a9435180910d2d02c605886b1011a1dea08bc81f111e025c42f40fb899a132c253409b899a132c1e983cb070a0e0422584a4807300e404cc4d1099a0fb4212403985020f5c13f804907a609d4052800b099e133426583cb04f604dc174809b029613741f682d701321cb40968381094e045c01c814301f61aa420486988287002c26784cb0d16102433f4117857a007207dc3d307960e0414089d5099600e405980b1101e20bc01a87f48167002c26784cb0f06102436540b1811e022c35c409987f60a9c15d809881370f2c1eb813505d209fc13d8403054e040c04c82bd0576052c098409987ae0f4c16b84dc80bf))) (q (q (ReplayFast.packedGroup 6 0x1074221838306f610740c580ef04fe09b4052c15907960f4c1c183d506b2132c14083d704ea0bac4ea8315014a0bcc0ce8341096e02c4446418b93be02341f184cf09960f4c1e5841d08860e0c0c5837b91c6237c472888b11ba238425b848506f61f7a0c5c41d011a0f8c0c580ef04fe09b40ac83cb07a60e0c1ea835907ae0b8c18a82f3018a03cc1e042d585aa060a19dc08d0b420f7c04684cf099611f423d81b506720cea22cc5a509f110e6069800081c709fc13d80e302590a461eb83d505220b0a21ac44912fe11f220ec4cd09962642162c2c51185106e26784cb0836269406d441b88d211bc3a54411899e13343cc84970f211036208833a8817133c26589a70541097e268825f0816103420487888817134426787bb08161e2a209c4550e251046234874a87f30a84238857907e716fc2e840df81a6037a1f5c38109450f0e26884cf099a132c3b487ab0f621eb43d786d10812126447942c7858e1ec21e0c3cb07a60e0c1ea835909a2132c0a681b106ca0d844c0425f89a2133c12f436591ca0d9447c436786ce23021dfc4e111a10ef646f88f10682239a1c7c3d307960e0c199438d811201c21b3c8b9068222ea1b2c34111d90d8e1ed85df0a450d861bb837d11190d1e26784cb00161f7c20486dc85730ae44244199833205f426680db033212643ac42ef89a2133400587d909321dda06cc25d1116239426783d707a60f2c1c282e306fa0bbc21680d90f0d0cf61508435065e15da19dc53112f10cce26684cb0f5e1ec424b87a8833b1334265819d02fa1dd424b8772865f173c2de432d86f21ea2194c1b303210bce26884cb11d60b6c1bb82f2862b277447c88ed112a0de42c74307911e0bd61be82ce85e72604384419d899a132c0ce8770840b231c472820511150bc606b854e85df1344267878f0fae103436c42d58afa154a162c8d1036e21ea160c4990e910ade136827b03b2239447188b9056e231a15fc2bf058a238a15fc2c1057d0b2621787ba8363134426581b10e0d0b1e3a2846b0f590b1646e834510e10b061a0834910e506f60e68076837706f4436852d037622d215fc8eb068621e212ec4cf0996002c2d7825d08161e6a15cc26d04f6076441d8847107e0ade25b8286856b133c265800b0fa6102436b429b8a9e233a130c339130d06f629681b9037a21ba12fc6d30daa101c366425d899e132c2d786e0844b12dc21b40c5899e132c06241ef89a2133c386870b080e1c020ebc3cb07aa0d7c26884cb11f223944ee887b069206c63d8842f0f55031606281b108d611a437941b18996133c06280db08da1c5a0d1c5e30b7500de13d826d03b200dc06d419d8f9612643e64199899a036c39f84970e8105f624e849b000d05a609587b909321eda095c4cd09961dac3b784970ed9045e26580070e3e126c37f4115885a1c6201ec03d01e710cc218800a807b134402f842d0dfa1a7424e803c811b132c1f084cd011a129409b811481bb0354079408d87a60f2c1c2808d05be132c13f826d105e212416d837d1082100c1ff8159108e12dc00584310e3d02361e583d705d20f4c1e583850502275413a80a504fe0f5c02480dd1092225408a8135026e03840468683011619ea08ac3dd09a21334212408d81c2009c34d808d0e11038626884cb0d6a1acc21786ac81bb133c265827b04ea03841be8377111a03740d68891022a001c3e084570e6a01540d94115899a127424b87bd0eda04e438740dd86fa203c26683d707a60b5c44482d301ba125c3cf40e189a2133426587b30f6e1ee421784990e1204e43b540d9880e1ed2063c3ad097d031637b89a90e29029e184817b0095028e1838048810311741cd84b280ff1124190404d87de0a52010c445094900461f78296800f133426584cf0fca002c13f827b009a0084003801100a6210c20384090f3a1b8c03ec2bd0261014e26884cf07f60aec362405187fe0142008c011000e2114010807c800f0084026800700fe0afc15d8011099a132c14083d507a609ec13a81b3011201f419b873d0d2a014c430407f800e00840268011099a132c26787e500160f541e9827f04f609d40d9807f0e7a10243718131025a0af400b80a3066e1a54029c0530f8d019e05f806e800f008426684cb099e1f94005879d080e001c033807f802223bc45284cd099609ec13a80c480cf002c26684cb0f3a0bd426787e506ca013414d8407056e161c2d585dd0042004426884c104f609d41fd841707d206cc03e85c30e79001e26684cb0f3a0a041eb827f0006012c3468035000d01561f884d280431334265828107ae09fc063804d0022133426584cf0fca002c14083d507a609d401080a70d5601fc15e82bf066e019c3e388ef10c2208402a8409003e1cf437180e10dcd01fe26684cb04ea0f4c1408021014e1aac0058033099e1f943ce801d080e04a408b4067899a132c26787e500220f541e983370f8e01fc13d82750652019c22c88d311aa1cf424281b111b2113c1ff899280ff218442c8743064a0ffc42e8051888e264a003c4cb099a0a0413d83d501121a5400884cf0fca002c00381151002019c3f7402189961334140827b07aa022434a80d9009a004400583d304ea029c09586ab00a2013c3e3873d066e0fdc03f801f00421b9c3d380e1051a1b8c0d1822480ff0a1426684cb099e) (ReplayFast.packedGroup 6 0x8447280e1014a22e404684cf0996210407a8731088e231c23e81b501ae03ba07ac02110820f2c1eb82eb11ca038447184b705be237c26784cb07ae0f543e080f5090a0b0c0d688e081c3029401088b9011a133c26583d5079607bc070844503ae11f2070c1ef004221041e583d705d6038446383d511c60d6412fc0d7099a132c16f819907b606d42db854f0b4a080c2c984a706ea0b3a0f7c0211082237407088c701ae23941ed85b70b4a164c16f8377059d02c6472884107960f5c17588e3096e02c20ebc1d50ae1038601080a511720f5c1e5841d0e62239447184b705d62104058c8e511ba132c1e983cb06fe0b7c1bb87b880430084058844701c2023426784cb08f60ce416d82a10aea178c2d880550c8a0f6a077c2df0a9e260c0be82ce81c3008405884cf09960234223847b06aa029414083d7079609fc136873110da0bac0ac883b01820b8407080ab1105008605880a5011a133c26684cb07aa0f2c06e80ef088a0084251847d08f6080c1ba81b506720d6c0ea88b51176035c4d640ef816202341ea83cb03ae03bc1ad81d5110e041a077c0b103ae132c267847f03aa0f2c1eb82eb01ba0f4c1bf82db01de080c09588ed10f60d0c18381b083af02c406e80a504ea09b40b488c281df06d407788ed11a221ec06b834305a903be0da82f1099a132c464886f0686154415085750bc616c41ed8669092e19aa06ec08d099e132c1ea83cb086902c605880a5011a133426583d707960b8c16380dd03ae0b6c130844b07c6128c252837504060bcc0f7833901dd062e046818a83df0f4c1e58199036a0c6c14881ef05e2232a0f7c19909a2133c12f80f501f206c40f784690591098646880d713060b3c165837505a20c541308320862b0f7c2da42f3919e035c4d041d781ba0b6c0eb88cf11d6224c06b83791341075e05883d707960b8c05282c701ba0b6c0eb84cb099a0f4c1c084a307be129c10183d506b206640da82f306820bc446442f389a213344e381b0857f0f2c1e9838107aa0d6413d826d03b60afc0cc87a911d60de444941d787aa0f2c1ac84d1099e23e4479836503321eb40d887ab081203e4368419d87ae0f2c17189dd05e5037605280b1058e0f5c1e582e307aa107447c80dd13ba113c0ce8195039a0d7c43d81d706921c1c183c0f90785037605880dc85e70f2c1e9838107aa0d644768365065a2252163c3d707960b8c26684cb07aa09ec13688c111860b6c20e81d9116a035c0cc83590896128c15ac3751341066620d84cf09960b1a07ac4cf0996002c3e084070f1902c624a83d707a60f2c17180b105b60e1409540b18332029405883d707960b8c15a849507aa0f4c22780f4856b133c26583d707aa22f446084b705b6002c3e08485080e22fc3c681ad0585097619980ef85420dd407740f5833a06540e6835f01e90676227808d07aa0f4c1e5838506420d7c0e6818b8272041a058c0b1033905a610b816881df265c16740d987a60f2c24a837f07aa0d641b380d8816302c4071c3d507960d6414083d705c6038c15f81cd13aa01da071c3d3079612541bf80d985b60cca058c3d507960d64052827f04f622f44608367096e02c415a8485025a276c45f40b1892a133c26684cb07a60f2c3e887d3092e0e0c3e440a58162062c071808d01aa029426783df099611f40da847b0672262406c40e3816203bc13d826d01c6076426d820591f20efc06d84d1099e0f5c1e582e30622277420640f789b60c52071c0e30162107406a89dd04c2029420e83cb07be0f4c07ac3850641038e05880dd883a0c5206cc0d50aea14ac15080f301ed02c624a80a507be035404684cf099602c406e847d036a08141ea80a507be133c265808d0162037423d83cb08fa07441ad88df092a03bc1e9827f04f60e1418f829101b2015409640dd91be029407783d707aa09fc13d88e3096e01541f7812d05860972058c0ef011a02c406e875713be05a206ec3d5014a0f7c26784cb011a02c423d83cb08fa07441ad8339036a0f5c171849501aa0f4c1c2831f0522038c07989be8163029406e83ed016103761eb83cb05c6125405283df07a60e1406e831f06420a4419c82db01c70f7c07780d5054215d42bd85e30b4a1634297830704be042407180f5036a064206ec3d3092a0f2c1c2836105b60f541e5835907ae0b8c24a838f01ba0ef20c5c4db11c9029617983d707960b8c052808d01de062c3ab83d306f60084476837f11e622541bc89dd01bb134426784cb0f721ed43d98409085e0372010c4cd099600821bdc18b13bd0bce17980a5011a03bc0c5875711ba0ddc46f83d3079612541bf83d705c609fc13d837b02560bbc2168055025a0d1a1bdc18b03310bce0c580a5011a03bc3ab819d833205a61e983cb092a0dfc1eb82e305b604ae095817d02d1066624a827504da085a0c5c0a5011a23d20b4c4cd099605a2052c18b014a02341f18441016303bc26d82b704da09ec0ec83d707960b8c05888d111f223cc47b89dd0372121420d83f8816303bc13680d504fe0f6c2d885e30aea0564077826d04f607644ef83d309b60f2c1c2819907ae0b8c15b82b901620b7c205418b814a023422783e281630f4c26d83cb070a0f5c1718893108e0b7c0a8837d0e1102960c580b101de09b413f84db014a0ada058c08d07c6133c26583d30796)) (q (ReplayFast.packedGroup 6 0x134421182d1004203142248443022a236c46188f911ee014c06a88f30377121417680e4822b0314224844f00be0f4c1e584b7118203541bf83770332267c4c640c58042023406285e1022a0b020c0c8d307a60f2c1bf8377060d0316142802109a2133c26680c5058a0ce41ab835303761bdc37a86f9085a060437788db0546014c18d86ec858b008404682c187ae0f2c4c741bb899a00841e983cb06720d5c1a9805f036e06041bf83770e3906de1df88c28303017c25b8497119e035c1608312818b0a141ef84cd09a2008426784cb07a60f2c0628051087a11fc0dd82f1058a0604391849706fe1c620c0c2c50672023426884cf099a10b40c087270e1e0a8c20b8703080e22f443a81b71195060626783d30796125c0c0837f0e350bc64668877036e22fa0c0c49708aa060446488b5061a0354160c9c30331060624b818110e606dc45d41bb811a134426784cd0dee1bd437c842d0dde0a8c20b86ed080e23cc47388ef1196125c0c040c589a2133c26683d5079606ec37b86f9058212dc06288db06ba0c5c0d682f106050b060dd88f9119e0b04460431b880e23ca181c751085e1bc208ac47506060d4c228405f91d612dc476403d89a203cc01e811500bd0a16142831587be133426886af08450c1e26784cd09961c7c38d871d030312640c040f581ea118c15e868086070f541e5827b04da076c227835c85e7015409842f188aa23da176c0f309a2133c2658721085a1ca2175c82105a20b4c46b83ef0b6907de0fb80dc85cf0f3c1e3836d06d62742171c39107090b5612b80be859308c40b68282858f0af409742c388960c82090c3fd0242071c08242bf887e0f9c1f1428186f20a0215cc3fb05710aee16d82a085730aec15442b783de273a15ac3e907c50a764ca82ca85370b744cc82ca85330f7c076429192ba097c48b4281859e13d4130417f8a960b3a06fc19b02fe26c406f4263859626541444143887e050a130c3790625097e16e82a0807b0dd401e418181ae0602021c0c9008509762d585208457169428542178b9214fa102c5d90ab507be2f3855e83af16fc28b41b18bc616e20cec5e309dd06662db83da831715a413140b5818602d2020c0c9008102de06180b6818f132c0634081899a02020c1c4cf06dd028e06880a280270324009416981a627620a8c0cd072d03de06589d681eb0c0c1cc40ef83f226ea023c0d1008d011606880448093034402440a1819a028204fc0cd013d02f606580bc81c7134421d4089819e0222042c0cf0109038626584be81bb133c24940db899e124205dc0cb017502fe06580be81b3132c25e40c1899612ea053c4cb0971029626684b2810f0344053407584c6159c033c5d90a6901862b18262807f0bb41e482e6804301d401f8447011a26e4010404b87aa0f4c1e58337070a0c7a01fc0750042023401f844b137100fe01084cb05020f5c1e5827f014a0bac030884111ca238c25b83e50a4a012c16f803f0d09018601080a501b209ec136806103b60b6c03383e50672008426c8075011a13442678417083214941f18529055a0c5c14e82990aea0b442f1858d0595019e03a802107aa0f4c03383df07d20f9c06e406780420a041ea83cb04f609b429280bf071901861e58021014a023414083d504f609b403081050246022403340618042029426c80d90c8a0f2c1eb82eb00ea0a041ea826d06be030416d819911f221e412e82b505020f5413d832101b60f7c03080630a4a021c34740d980ea113c1e580a5004202341ea83d307c60fa41f380d9039a0d7c06ec33706390366010808d00ea113c1f183e7014a136413d82750651029603a8021011a029415b844f137102961eb83cb05c6029415c82df01b2038c1e9838481b7133406d874d092e1d1a06cc26d04f6076406c40a587a60f2c1c28021011a01d422783e307d20f9c1ea83d3014902c62f68542814b0cdc18f4075899a132c1e983cb014a01d422283ea80eb029403a88e3083a231c1ea83cb06b20f5c171825f108101d61e583d3070202c4052841d05b60f5c1e582e30042136432283d506b2023426884cf099a132c140826d094e128c10183df017e0afc20c852500ea06d407c81b101ba153c46440dd8c8a0d0414d407585020f5413d808900e902c605280b109b622e2058c0a5092a03dc16340a5814a210446e80b101ba231c06b88e50042133c26683d707a60f2c171837f06ee0b7c09587b50f6e080c0c0822b11c102c605880a5811a133c01084d1014a132c07780e103aa11f41ef8417055a1364240833901ba191416d84e881c30f4c1e5837f07ae029417580dd0042023426884cf09960f5413d826d06b611ec23f83df082e1064156859701c223b443d82db068606c2070c4cf09960f541e5835b08fe0f5c17580dd05b606c4095829f040615d42f1854d01c223241a1886e81df029401080f51186212416d80ee81eb09b405280dd04ea05a2077c1510675038606b81b50305029605280e10042136432282db01de0d944c340ef85b60f4c1e5837f07ae0bac071c27504da085c09540e1814a038c0ce40a584da09fc0ac83cb07ae0bac1ea8359014a0d9416d81b081b3081446140a587960f5c17180d901aa0f6c2db85a50b260d844bd40218042038407784cb099a112c20e88c7094a080c06b80a51172153c0da818a81df) (ReplayFast.packedGroup 6 0x270400082ad011a0a9a000c0070002014c01040018002001c00581ad11ce0fbc04680550b6a050c45282d111e6034c1bb899c801700044778001000e0fbc26884cd00aa1094452813d01a60d8c0b4885e800f134426683d707a6001c1f282d70845001e0008055114a235400382890ada034c0a7400785a6207a000c007011a134426784cd09960f5c1e984050022008402a8051007200dc062803d00020b5c21183df08f611f419c8977013623b446d8825064a0b4c1448599061d000601e80c5002200e401b8055080a023426884cd07de10941f1813d08921914005809b11a222c40cd800080170154010808d07ae0f2c13f827b001500f60628011007200dc0108055080a02341eb83d304fe09ec02582d707de0f8c21e88f7007a01f404d404b880a001c04684d1099e1334265842309ba0f7c47b847d12ee026a01cc02100a2166a008c03900220c2c1e983cb070200da01cc05f11f2012c47b848500220c2c04683d707aa0f2c0108055007222c406984d70362103c084810b1186041417481cd06ba0aaa025c05f011a0f5c1e983ed0042015404c85b5116204f416880d305ae039421c82d9032e02cc153401180be0044476804b11ee1104077404b80be004422988ed011a00e422783e307de012a01cc055116223e4242845304f609d446881af0336133c268873709961cec1eb83cb05d210b43994011880a133c13f827b04ea0044475803911d212140108055083a037c45181af1192066c39782bd0ffa04c408686c28073001c26684cb087e026409984a48023112c26584cd09460dd40468011007210741688645133903be04683ed07c5037e1eb83d305ae00e2059c4cf099a137414684628137026c059405f80be001c09a80de816702cc0be834681bf134426683d707a610a4212828f05ad031609c80068137134426784cd013605f424b877d0f021024364409b899a0bbc04d84090db61264363409b899e13343ee84990ef1017e01e805f099e132c04d88d9090a12dc3cd409b80be125426784cb07a60f2c04d84850f360e14208409b80aa22a40698199064e0a241698822807b0fbc00384d1099a026c21281330079026e1f78495000e023426884cd07a60f2c1f184250266026c1bf8319052d017e062805f01a616cc0a7854b0ada037c07788d707de16d416882cc81df0bac14440df86fa224201ec17d099a132c01e40c587da1254003808d099a132c1e983cb01320f8c099844106fe026c0be803c8137133426587630f2a12643c9405f80aa229a01ec767092e1d9201cc00709a213342658429084604cc1ef84a4806f001c26884cd0996128c07d83df138d001e26884cd000e02341f183ef07ae0f4c16b842900aa132c1e5827f04f609d4136813713a6129404d82e9007a04ac456882511b6034c16980e480230fc41f1400780420c5402983df099a13440468007020610941eb83cb04fe09ec0a5800b82620af406f400789a213341ef842307ae0f4c16b800b0042133c26583d30796014c0038449089a113c1bf8011118222f446188bb090a12dc1bb87de800f0f7c26684d10846001c07982d1002222d406b80e480230f7c26684d10846001c07982d101aa0392005c2850042002c008803700a600e201bc43d088600dc0dc88d88073008400584430022178421e8441087e001c26884cd07be109401c83d307960dfc02f80c5085e134413f827b036e12dc46080f106ee1b640a5812c818b13441eb83cb05d20c42008c285004203140298010818b00dc01c4011811a008408184d1099a0f7c2128423099e03ba005c00701e60a141ef84cd09a2108c16884250042023446b82cb0b161644278859f00160044154832306720c5c18788e88017208409e82d1057a200401280351089001e1ef84cd09a2108c003802100a602340058103084a133c06280ef81ea02341eb83cb01bf0ba415340c5800e008404683d507a603141548011062e0cd2062c0070042014c046800b020609fc13d82bd05e5001e010808d0016041c0da8103050a134426683df084a04f426783d507a6001c01b88d701be236425b80c511b61c9c225844d066203bc388845b0dd1037e46b8051088a112446d81811189031601b88d7096e121446d88d5089a136446280df114100de21f843d11b612dc46c4007811a00840058103020e0a1426884cd07be109426784cb000e1ca401b803911ad00de22984570dd6061c077400b850a008426784cb07aa0f4c06280070e52045401b8051087a06ec01084cb07a60f2c029837f0e3e279c02984cf09961ca4005827f04f6062201bc4cf09960314394800b050a008413f827b006e2364029818911e100de08a84cf09960314394800b050a008413f827b03b2014c08b80370313102420386c1058e1c1208bc4cb07a60f2c221844f06fe1c7c08b852711d1045e26784cb0e52001c22b84850dd623cc0c4811683b3133c2658729000e0f541e981b90886113c0ddc8d70662104a0dcc8b704f609b40ec828711890456062828504f609b4222844d022a076445b88c5050e2362062c28509a2133c26683d507a609ec13680c5087e112c222844d03b2045445b88c511b20cc446b81b906061bdc22a86f8822b0f7c26684d108460084029844d088a10fc168811509b622fa08ac4db116a230445e80d70375031614283df099a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c1fb890d001a04f40778024801b035c06a890d11fe003c0758109001a03be01a892081cb0b4c14e828a81bf0c8c2c58505032e035c06a8059926201644a340dd81da07e407540cf824e03aa048c00f05a2052c213405387e2003a026c00f02920fc402683f1029209c4132813b01da03ac0ac8235023e014a026c22d01d9005e0a082170ac1004617d82e8801f034c06b80d5129a005c00784010022041a007c011001d00c6321866708de19da008c0d701a6245c0a68139127a0b7c0088031018a11641ba837d06f217044b2895f086e112c25a84aa8023034c06b891705be24f409c8017002202ac49a807706720a044af8353007e0a443248577012205fa007c0d301ae258c00b801101aa2534038895d019e03fc48b893d12120a4414d82dd007e15cc16882d30c3a13b44ad80ab009a24d4007806e81a3009c2ff40cf802e004406b80d306720d2403b893480f707fc03740718806041a00bc0d301ae03544a680cf126a07544b181c703a601ec00b895d122e00441708071007e1964068834112be0b0c06382e70cc211a432f81f701b60ff415f40d181a6035c4b18965014e02ca067c017019e035c069895d122e0b74008803f0c39033e06980d7122e02ac49e407b81a6035c03d893c80eb034c06a800503d601d4087407b81ae034c48b801712ba0ce406882a10aee0cfc067814d006201ec0558934819f06d406980d7002e257419c80d1054215e41f980dd007e035c0698917002203544a6861d0c66198401385f9019e10bc4b1865d08020c24043817b01c6048c08140dd867206d406980d7096a11dc239896281a3034c06b801712ba0b7448b407b8672034c06b8017036a03544a681d512c601ec01f80d701a62574067c0d701a6245c00882e1054218cc30e8579004e0fcc2fc8473085e1974057c309014705ec024407b81a6035c06a894d03aa258c0e381d30672005c4ae8917036a227444c8007029a055407c800b04320b84150833d07f215dc19f832f006200bc11280af02d62594107803f0c92189c10481ed056d005e06b80d3122e01ec00b409b81560194018833f0a0d01ee16f80d301ae24f419c80d5129a100c0da828112be0d4c1a8893512c602ac032850704560cfc2a585d300620b3c17a8473029a0dd44b284b50206112c0f984ab0496076a023c2df059d005e06b80d301aa2534201891705520aac17e809b078a0eac1db893d1212033c08181f3002e23f401a807b008e17d42ff8179085e17f203dc0d701a6245c49e80d5129a100c15482ab05fa033c0818017014604c403d83e50572105409b82d7084d005e06980d7121203544a6840305560aa417e8011057a005c4ad82d700e20b4c49a80ab0c35033e06980d7121224f400880d5129a055409c80a300f60af44ad82d705a6186c32a80910c8d01ee06980d71212245c00888fd00f600d42f980910bf5003e08482ad01a6035c03c8017001e23f2054c6230932189204dc0d701a603544a6840305560aa417e82e88023035c06980d5129a026c03680a900222574066c403055502a604d80d701a60354065894c80db094c03683b50179004604d8253017e02a40088649019a0dd406b80d3076a0eec32c8661093a2594255844b088a257c1a08962819b026c06b80d301aa253406580a90136094c32d83af017d032e12983b9007e0ba405e840305fa01b415440a981a6035c16f89168137026c16a80a8818b0b7c16784f3006102a606b80d301aa253404d80bf04b602a41ba8917020e0b7c1678403080216344ae803f12c6261415d863f08de1982054c09b0022034c06b891705be02a4324865b05aa18cc05f825b0cc2127421789650cba129c210813a8153034c06b80d5129a245c04d82df002202a401f82e90806041c17d82fd029a055c1548031017a0ce41ab835309ee11644b180e112be167c2e08225061e259419184ab07be10fc1498961064a256a059c4b70cc1026e06980d701aa253448b83b9076a0ebc1dd82df0cc2196c32c863f08de258c2008483088a111c4b2837712bd004606980d7122e03dc008893d07720ebc16f865b06fa0de44b282c312bd01ee06980d711fa245c4848045006a17da00dc175045e002a003c0d7000e0354459809b018a1fe406680d11032215441e80b31109001e00d800701a6035403d80df10560374072407b84f2032c066827304fa09ac069807b018a213c43e8833102202ac04b860680370f3406880cb019a0f6406780d510a620dc4408815012e17c43038035015600a43fb886b0c16006c03882a305c9039643387f1018b034406780c481bf2054003880881bb034406680d5006a17c406e80071096025c43240dd9102025c42940b3812e00d42f8407b81a2033c059884d0fe620b4406807b006a17ba059c0cd019e02cc40187eb104e025c03d86008167032c06680ab0c0e02cc3f380970fd902ce06580cf0156180c059807b1009001e06580cf000d031608e80188167034406580ab006a17ca010c3ff0041026e06b80d311350266227831c811b08d420f8081013901f62128427046a0e7c052405f85fe05cc071405587ba014e2158425060a038a028c44d0325012e0d5818e807b0da406e40398766095423b80c0806f0dcc042402186ae0aaa008c3b501ed000600082c8801700041414007839a01ba000c3d70042) (ReplayFast.packedGroup 6 0xecc06040378c6e035401d80130bf6010c30f802702a615140f780b10192002400380d70c9600743068041001e19c4262822100c2077c01b800a808308dc09d403781ae18dc01d80430c3e035400985fb004e054c2a281ef0c9600743068547040a02c4064826500921904020864b001e19c4262822100c207940f1866f006e1812024c637002617ec021861f004e003406980d5039201a448a40438c6e017c339842f086619b432d82ff01090106320800d01ae035402d81bf038606540f281e308ce110c337860506e6036a01dc247048a19cc02f861e8067002402440138012004c31b4023801a001c2268215095604ec2548193032a08e40f882550015004e00980490cd90076045821f040d002600485fb02f619b40218637002710bc21886730cb60c041db82e88013010c31b827102b60354004862902ea05e4317866d016a187c013824502a6152401d8013003e008c306838b0ca90026134806b017209dc03580090212010c31b815b01a6035430f8027048a054c2a485470076019c00e89150082044c087810305ee10140f684010ca2060c3374009800a0024302401d808618dc06a815b0c3e009c1228153016204240648271028a18bc02c8839003a19040f0818100c1007631780430c6e03540ad861f004e09140a980b100d604240648033001a20e400e81850c7a088c0f38060803b18bc02186370c3e0914325821d003901ae08480430c6e09c40ad800d01a6035405b80f1122a051431780b50c3e20e403540f1808618dc01380b50c3d02de0e680fe80d7060403540b5808618dc134805f017e19cc1dc84330cb501ae02d80c901aa009c122815302fa1524058860504ba018405b81e1074a19040358662808709a4006817302e205bc0b6866d0c5e132402180bf0c3e02d433980e101b2112410a864b048208740ca81d1003902d6134804302da05c42fd816f0c5205cc33684c9017e187c3178155001a034c06a82490272192c10e801d00b602d4078805101ce06264ab84b712b102d6138815b016a01d604f860c803b17ec31480750c0a09dc00e4009800600244d98650816b0e9c12480c9001a034c00f813f0a760e8432b89cf016a07840458641030a192a0c0c229044e05fe338800f0c1905f600680d301ae035400281eb00ea043c111821d0a6618f43258557030a06fc320404382e217ec0b9866d05f205bc0b683c7078a18bc314827704e2056c06989d30c1a007c113813f0a8200ec0218003000a0224302416b81a603540aa82df122905a6057801080930c2402440c1842208540604059828a055402c416784a205cc005412984c213d4094407582ce01d2092c4470249048e1fe81230209053e04b892e82870354069893a812b02ac04a4141815612dc312413d8122002a098c091000102161dc82e881070354069894e803b020c0428371003904be0f880f6825b0d2448e407b838e01ec082412b863a0c841c8833682530de41664125839e064208fc1cd032104760b88158822f05cc0ac4115842a03d2086c20b001501d6064807481db0fc4076410b889e0c82025c443009503be12780ee819f096c06740fb88060aa201bc201006d03de227819481eb113c0c940ed829603b2079c389078a0e1a078c44903a20642077c4a1075a0362072c443036501fe224819508ee01fa06fc44903290236046892881bb082c0c940cf87760302059c2db0576265c17a409d889a0834252409183f207c4082408d921e02ac495408188060e1c1c283ab06960aaa029c3c507a20ba2026c235010100f60e98106801f0e8c4e9400d801e052c006800f00a603aa006c00d007a055c0aa800f000e046c026800a80d3052c09d405f84b60eec05f403d801e052c09d8139001e003401e811b026e016201ec00d001e04dc01e805902320474022405980b2040a01ec137001a003c00380d707e203ac0768119045a002c1258213049a093c0388107080200fc0088927124a00f4059405987ba03aa008c0590c3a00442f9405980b217d401685f880b3009c0088632807b0b6c491402b893212743384025804a00ac31c84330cb900ae217842d0c6500963308675086218ea00ac6610c4a00a42ff4011805600a430a400d801a035c06a82df1241003606a80d700222434072896d001a003c1fb814b01d603b406e80250c5a005406f82ca802b003c1fb82d10122008c14a841502f217e400a812e804b003c06a80d7002203944b683f70296037407680eb000e00941688295084e10ac20a8179011a08d402f800b042604ea012c00f01aa035c00880e512da0fdc0a580ed032e0b2c2c5850500b1004606b80d5001e0c8c006896d121a0b4c13182ad004a052c01e88ff05620acc4b7897107f60a9c15483b10022109c17f82e88023035406b8323001a25b448682d304c600f447f82b112de0acc4b883fb055a0a9c15483b1002100f606b80d5001e052c191800d12da24341698263004a0ab406780eb024a04a44b882af12de01a404e82a5054e0ffc02a803d083e197c203865c813b035406b8323001a25b448682d3004a003c0a580eb024a04a403482fb05ae0e7c071842480d3003c0a58653084e0bfc071402581aa035c4b6800f07ea25cc1958930801b035c06a800f00d2027415682d1059616342c58985033a13c414f896f01aa035c15e88ff055a)) (q (ReplayFast.packedGroup 6 0x8441058003000e034c1e283ab075a0ebc1d4802f006a00c40028019010206f401481c500160554008c01d004a02bc0088919025a244200cc00100060eac1d683af075200bc01a83c9001a085410882030286006406980d5004a2454051801080630034017844f00060ea40008215030a0eac1d68035078e034c06a803703fa069c0fc847f0256011407f895512ae00c42428953056a0fec025808305b61982022c139000100de000800307560eb41d783a9005e00d400682150422082c1018007001600dc02281550032050a022c0d301aa03fc012817b0022245201bc16f02f200da01ac00d089e0f1c108820b000e00d40d281ab001604ac0a283f7008a03aa01ac00d089e0f1c108820b000e001409b803503e6002c022c16f02f2009201ac0e907ea0fdc095402f80060034000821501e500a622481cf0802120a00ec6590cd610cc31a401981a6035448a800d029a05640b98171003224cc009801d0cc2012c010c1d100ed007606980d505c200a44a785ff0042012a009c6250026187200cc0ab0a261894009c42d0c4100060008003003a016406980d50026011449940138006007402c8001001a004c0ac826504ce09440ca80e50319004e00680190006007402c80d301aa000448a814d002605ac0e8804712ae16340d182248033000c00e805901a603540008915029a00344ac89c500a209440cb8143120e056416f804702e205bc2c6858b0e9e1414017803511f6006403c892d012e015a022c915029a019c0a14001801a00740ab8155000e000400581c5032a06341f080908003000c006801304de00740ab8003001a001c0e681cf01f2031c0318001001a08d41198219000600740228059029a034c04e805b00d2023400b80610c1d005e06980d700d6184431586310c9e022c0b08241002e081a035c0d30932182402e8097120a025c055890080d302a430c405b81a6016c48f406781560312031c00d00c6113406e4063801a03d4079800280c319e4326808b00bb12dc4a14059801a01240068013001a06940d4800704a2002c000804f82de0fc4075404b81a603540c44045803a000c1d782d4805712dc31d80d10c490076001800d000e004c015813b003a07c41188147001500ee00680d301aa004448a8025039e038201bc3ab075a0092019c38501b2014c012402b801a004c129826500d2003406980d502a2004c0e481cb122a050c4838933015600cc303401d81ea0144079401381ee065422680f28013046402c4005889e0642001c00d000600ac01b802b0c82000c00980050012003400380d701aa0114325804b047e00ec0d2800b04ae096430f86730186130c027860503c6017400e81be809f130c06186410c9608fc00680d701aa013c33781e508d6070400ec5590aae07bc030801d044205fa027c37301be036a01dc02b0076011600180050012003400382110266002c0d280e7023607fc3028009000e0034108800b0006001409981a501ce049c31e862f01aa01142fd809f0c1a007c0278902805700140068003005606a4024c139026a010e14c8192807706340064037841606a40c6402b800a09440018009001a001c005800f834a03b2001c00d01a603540018915001e00ec03681cd039e042c3318911123a0d1448d400f81a603540018915001e002400680070c3e00ac48881cd008601bc105800b00f607ec1f081908057000c069800d1226187c41a80d5122a20c40078013000a002400380ad0056002c0ef81c50c820174302820103f607fc337863d0c5200dc10d82230c9604cc317403781a6035c06a818b139e1bec29b89c9040a04440d08485038100ae00180d3001a244c30f80d5122a082c325808b0c1a08dc11d823301ea246c015812900c60d1432081cf123900ae00682d108560f7c06e4003801e00140a68009001a001c0698037000607140e681cf0016082c3258049030e08d425480a70ce600ac02dc939018a02ac4a24049801a00240078007006e000c0e2800b000a03e431481cf039a004c31e81e701720034105864b0432034c06b861f0186090402489cf03de0074104860d092a08ec053802b0ce5012643f80ab10d1000e01b800f00260014004800d000e034c06b86410076187c061824300b6082c099800b0c5e077c024855d0ab2155c29b82171392000c31e822300c204fc0cf887f012e01d2001c1df0486034c06a81fb03fa07e4302866f0c520174263810f022205f400184090bf6021c336405b806e00ec30f800f0012010e325800d000e034c0ca818d07c2112422680a70ce602440058233046a1834015808b128900ee0078009001a001c069803b0c9606540c683e10892113406786730122002c11982350c1a00ac485814f128900ee006800f000a0024003820b0b3a0b5402f800b02420f241dc867301c6196c216866c806f003c002800902b100ce04b892c801f001400680d301aa0994108825704a2055c12c864b0c3e050c339808b0c1a2714007802b12b1004e00985fb02c618bc09a800480270014019866d02ca04d431740058c6e00140af815d0cda00cc2fd40058c6e00ec004800d000e034c06a80130bf6010c30f802702a6151c0338205006e082c108800b03be012432081f303ea18a43028005021d01260ef800d01ae03540df81c100c6017423386630c0a0804337846b0ce6) (ReplayFast.packedGroup 5 0x24c00586170c26089c0ad817703d2273c2f983a1003e04fa00bc00d00020dd406980090026000c0088619011e181c1ce80a0802b003400781cd036a034c00080090026113c1ba83210672053400a837d1272247c16f809a802b003c00681c9038a001c0aa800b0416034c0008009002603d411980fd02620dd4001804d0432073c05380f9039a00444a2892b00ba01a400b86788027004c4a283771281004e1be89688023003c00680110392073405c4011801a003c00883b5078e0f24003801302ae055405c8073002a0f841ef8443020a07fc005820b031a04d4044812301c601f200ac00d000e047c0ca81fb0219004e006800f00220f24009805f004a005405c80b7020e05e41fe80e2802b09a44e680e2802302fc16a80110176084401e83e10329004e01f80cb07720b5403840118392073405e400f8012000406980d502860df44ac4009801a003c0068007002a004c10582110016002400880a5035603b2008c00106ea003406a839b0021004e0068013029206a40214013801a005400c800106ea0354052814b0736004c008c00300210076190834f069a077200cc00d0356110c0c940158296003400a820b035208f40248040802b0004006800701aa004c1f889e3002a05cc0b3800b042203dc0084015801a001c09d8211001605e40754013801a001c004800b0422055c09d4011802225d41be894880230ddc1bc894a8007113c18f4001801a0004108820b000e004c0058003042a03cc00881a5000a07cc09b80e6802700640068001042a000c1c2800d000200640088145000608541ca83f108560e4c1c240118032003400082150422000c06980d50022050c48a80bf003a03cc07780150096008449980ab0c3a004c21981170c2900563128661002a00b408e863a803b0034000801900220854101801d000500861aa8020803b0b6406980d5122a050c00682e301e60e1404c83d1059e0b942c8835303ae02544994011803200340008211017e004400080ef0005004600081390032003400082150422082c0018007003a00440388403038a0e14081800b00a605e40bb803a803b00640068001042a08441058003000e073403780b703fe00a2008c01d002200640068001042a08441058003000e0d6c1af844f039e0494200847d020207f4014c00b02f200ca00ec019001a000410a8003079e0e12008c019001a000410a820301a606f4014801105b20ba417f830105fa03ec015801d123a24dc4a18513015618942178620805719ac31a842f0cc90076069801d122200ac49c401d81a60d2449f896702822462008c00d005206f406980cd002100660068001042a))) (q (q (ReplayFast.packedGroup 3 0x8441058005001e001c0aa813c8007003400a80d30002002400980f706ea000c002804d001e0ff4008815502660152008c009001a034c0008013089e0dd41908339001e100c00b803f002a03dc1088401014e00440b48024802f034c489891f0166246200ac0d30012005c4898945002a00340008013089e0dd41908039001e073c008805d05be189431d8661004e0ec417483010bfd005e000837d002a003406980010012004c2278375064200e400781cf039a07240e281b50672004400388ab115e25ac49c891f0156019431286150a0e142411582470a2a15e42e9825f08e2259c2018103002e080c10581850036) (ReplayFast.packedGroup 2 0x3410a801100260694028401381a603540a1837912a100460068003042a04bc08a4009801e0034001844d042a001c004815702aa002c0e28194801f0034001844d00020dd410a84a9046a0372004c00d00020dd40018215000b008c0a3813a8007003c00a8003020e000c006801501a60004004801301ee)) (q (ReplayFast.packedGroup 1 0xdd40068215089a12ac12c8013032a007403f80e0800f000c0008375001a085422684ab0022003c003819504aa002c0a2804f0275004600480030002) (ReplayFast.packedGroup 0 0x137c006800300020dd410a8005000e004400480030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17400 : (runProg 6 (evenMask 217) (s17400,get4 s17400 0) p17400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h55 h57 h69 h74 h85 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s17400 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z6020,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,(R u96 Z1458 96),(R u113 Z2616 113),Z4049⟩,⟨⟨Z591,(R Z6298 u77 77),Z591,Z591⟩,(R u96 Z1657 96),Z3050,Z4848⟩,⟨⟨(R Z984 u81 81),(R (R Z6887 u70 70) u71 71),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u112 Z2065 112),Z3397,Z5543⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z2343 u77 77) u101 101),Z3653,Z5750⟩⟩,⟨⟨⟨Z262,(R Z6092 u70 70),Z262,Z262⟩,(R u32 Z1523 32),(R u118 Z2775 118),Z4237⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z6364,(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3147,Z5137⟩,⟨⟨Z1024,(R Z7096 u71 71),Z1024,Z1024⟩,(R (R Z2135 u73 73) u97 97),Z3465,Z5581⟩,⟨Z1329,(R u112 Z2389 112),Z3704,Z5801⟩⟩,⟨⟨⟨Z378,(R Z6136 u71 71),Z378,Z378⟩,(R u32 Z1575 32),(R u113 Z2927 113),Z4493⟩,⟨⟨(R Z775 u71 71),Z6444,(R Z775 u71 71),(R Z775 u71 71)⟩,Z1860,Z3264,Z5339⟩,⟨⟨(R (R Z1117 u21 21) u54 54),(R Z7404 u77 77),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,Z2203,Z3533,Z5661⟩,⟨Z1382,(R u48 Z2465 48),Z3824,Z5836⟩⟩,⟨⟨⟨Z522,(R Z6224 u74 74),Z522,Z522⟩,(R u32 Z1636 32),Z2994,Z4645⟩,⟨⟨Z920,Z6592,Z920,Z920⟩,(R u55 Z1996 55),Z3326,Z5416⟩,⟨⟨(R u32 Z1212 32),Z7519,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2248 48),Z3594,Z5707⟩,⟨(R u32 Z1418 32),(R u113 Z2512 113),Z3867,Z5870⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6038 u70 70),Z160,Z160⟩,(R Z1488 u21 21),Z2646,Z4145⟩,⟨⟨(R Z617 u74 74),(R Z6312 u77 77),(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3074,Z4900⟩,⟨⟨Z989,(R Z6948 u70 70),Z989,Z989⟩,(R u112 Z2076 112),Z3427,Z5561⟩,⟨Z1287,(R (R Z2347 u77 77) u101 101),Z3660,Z5764⟩⟩,⟨⟨⟨Z309,(R (R Z6104 u71 71) u74 74),Z309,Z309⟩,(R u32 Z1534 32),(R u118 (R Z2784 u117 117) 118),Z4293⟩,⟨⟨Z724,Z6396,Z724,Z724⟩,(R (R Z1815 u67 67) u97 97),(R Z3156 u117 117),Z5191⟩,⟨⟨Z1031,(R Z7174 u74 74),Z1031,Z1031⟩,Z2146,Z3498,Z5585⟩,⟨Z1338,(R u112 Z2428 112),Z3760,Z5823⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R Z6168 u71 71),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,(R u32 Z1582 32),(R u113 Z2934 113),Z4521⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6508,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1870,(R u48 (R u32 Z3284 32) 48),Z5371⟩,⟨⟨(R u85 Z1126 85),(R Z7416 u77 77),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2209,Z3542,Z5683⟩,⟨Z1397,(R u112 Z2474 112),Z3830,Z5854⟩⟩,⟨⟨⟨Z545,Z6239,Z545,Z545⟩,(R u96 Z1645 96),Z3005,Z4685⟩,⟨⟨(R Z931 u81 81),Z6644,(R Z931 u81 81),(R Z931 u81 81)⟩,(R (R (R Z2027 u71 71) u101 101) u119 119),Z3335,Z5518⟩,⟨⟨(R u32 Z1219 32),Z7551,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2274 112),Z3617,Z5726⟩,⟨(R u32 Z1426 32),(R u113 Z2551 113),Z3876,(R Z5956 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6046 u70 70),Z184,Z184⟩,(R u85 Z1503 85),Z2664,Z4185⟩,⟨⟨Z634,(R Z6340 u77 77),Z634,Z634⟩,Z1752,Z3101,Z5001⟩,⟨⟨Z1011,(R Z7054 u71 71),Z1011,Z1011⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3437,Z5569⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2375 112),Z3666,Z5780⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6113 u71 71),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1556 96),(R u55 Z2797 55),Z4365⟩,⟨⟨Z745,Z6400,Z745,Z745⟩,Z1822,(R Z3184 u54 54),Z5267⟩,⟨⟨Z1041,(R Z7216 u74 74),Z1041,Z1041⟩,Z2183,Z3506,Z5624⟩,⟨(R Z1356 u74 74),(R u112 Z2432 112),Z3767,Z5827⟩⟩,⟨⟨⟨Z472,(R Z6180 u74 74),Z472,Z472⟩,(R u96 Z1603 96),Z2942,Z4569⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6532,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1924,(R u112 (R u96 Z3310 96) 112),Z5391⟩,⟨⟨(R u55 Z1167 55),Z7494,(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2229,Z3560,Z5689⟩,⟨Z1402,(R u112 Z2478 112),Z3855,Z5860⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z6260,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u96 Z1649 96),(R (R Z3023 u51 51) u57 57),Z4701⟩,⟨⟨Z941,Z6668,Z941,Z941⟩,(R u48 Z2044 48),Z3372,Z5525⟩,⟨⟨(R u96 Z1235 96),Z7582,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2286 112),Z3641,Z5738⟩,⟨(R u96 Z1440 96),(R u118 (R u113 Z2555 113) 118),Z3977,Z5966⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6058 u70 70),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1519,Z2676,Z4209⟩,⟨⟨Z694,Z6357,Z694,Z694⟩,(R (R Z1763 u66 66) u97 97),Z3109,Z5087⟩,⟨⟨Z1016,(R Z7086 u71 71),Z1016,Z1016⟩,Z2115,Z3452,Z5577⟩,⟨Z1315,(R u112 Z2385 112),Z3697,Z5786⟩⟩,⟨⟨⟨Z357,(R Z6119 u71 71),Z357,Z357⟩,(R u96 Z1560 96),(R Z2866 u54 54),Z4405⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z6416,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,Z1844,(R Z3259 u119 119),Z5306⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z7319,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,Z2189,Z3515,Z5649⟩,⟨Z1375,(R u112 Z2436 112),Z3794,Z5831⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z6196 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1607 96),Z2962,Z4625⟩,⟨⟨Z883,Z6564,Z883,Z883⟩,Z1977,Z3320,Z5408⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z7500,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,Z2236,Z3574,Z5700⟩,⟨Z1408,(R u112 Z2485 112),Z3861,Z5864⟩⟩,⟨⟨⟨Z565,Z6288,Z565,Z565⟩,(R u96 Z1653 96),Z3045,Z4729⟩,⟨⟨Z967,Z6712,Z967,Z967⟩,(R u48 Z2050 48),Z3388,Z5530⟩,⟨(R u96 Z1245 96),(R u37 Z2313 37),Z3647,Z5744⟩,⟨(R u96 Z1450 96),(R u113 Z2603 113),Z4017,Z5986⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R (R Z6030 u70 70) u71 71),Z141,Z141⟩,Z1466,(R u113 Z2617 113),Z4053⟩,⟨⟨(R Z612 u74 74),(R Z6300 u77 77),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u96 Z1658 96),Z3051,Z4851⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6904 u70 70) u74 74),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u112 Z2067 112),Z3399,Z5549⟩,⟨(R (R Z1280 u9 9) u57 57),(R Z2344 u77 77),Z3654,Z5751⟩⟩,⟨⟨⟨Z263,(R Z6096 u70 70),Z263,Z263⟩,(R u32 Z1530 32),(R u118 (R Z2781 u117 117) 118),Z4245⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6376,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z1796,(R Z3152 u117 117),Z5147⟩,⟨⟨Z1025,(R Z7119 u71 71),Z1025,Z1025⟩,Z2136,Z3488,Z5582⟩,⟨Z1333,(R u112 Z2390 112),Z3710,Z5813⟩⟩,⟨⟨⟨Z379,(R Z6148 u71 71),Z379,Z379⟩,(R u32 Z1578 32),(R u113 Z2928 113),Z4501⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6448,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1865,(R u48 (R u32 Z3274 32) 48),Z5349⟩,⟨⟨(R Z1121 u54 54),(R Z7409 u77 77),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2204,Z3536,Z5671⟩,⟨Z1386,(R u48 Z2471 48),Z3827,Z5837⟩⟩,⟨⟨⟨Z531,(R Z6228 u74 74),Z531,Z531⟩,(R u32 Z1642 32),Z2995,Z4673⟩,⟨⟨Z924,Z6596,Z924,Z924⟩,(R (R Z2024 u101 101) u119 119),Z3328,Z5417⟩,⟨⟨(R u32 Z1215 32),Z7520,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2254 48),Z3614,Z5712⟩,⟨(R u32 Z1419 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3868,Z5871⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6040 u70 70),Z161,Z161⟩,(R u85 Z1497 85),Z2647,Z4157⟩,⟨⟨Z621,(R Z6316 u77 77),Z621,Z621⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3075,Z4902⟩,⟨⟨Z993,(R Z6958 u70 70),Z993,Z993⟩,Z2083,Z3428,Z5562⟩,⟨Z1293,(R u48 Z2362 48),Z3661,Z5765⟩⟩,⟨⟨⟨Z310,(R Z6106 u71 71),Z310,Z310⟩,(R u32 Z1535 32),(R u118 (R Z2785 u117 117) 118),Z4309⟩,⟨⟨Z735,Z6397,Z735,Z735⟩,(R (R Z1817 u67 67) u97 97),(R Z3157 u117 117),Z5192⟩,⟨⟨Z1036,(R (R Z7188 u74 74) u77 77),Z1036,Z1036⟩,Z2156,Z3500,Z5586⟩,⟨Z1342,(R u112 Z2429 112),Z3763,Z5824⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z6170 u74 74),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u96 Z1599 96),(R u113 Z2936 113),Z4533⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6512,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R u112 (R u96 Z3300 96) 112),Z5372⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R Z7422 u77 77),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,Z2226,Z3553,Z5684⟩,⟨Z1398,(R u112 Z2475 112),Z3831,Z5855⟩⟩,⟨⟨⟨Z548,Z6242,Z548,Z548⟩,(R u96 Z1646 96),Z3006,Z4689⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6648,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R (R Z2028 u71 71) u119 119),Z3337,Z5520⟩,⟨⟨(R u32 Z1221 32),Z7566,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2275 112),Z3620,Z5727⟩,⟨(R u32 Z1430 32),(R u113 Z2552 113),Z3878,(R Z5958 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z6048 u70 70),Z185,Z185⟩,(R u85 Z1507 85),Z2670,Z4193⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6344 u77 77),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R Z1759 u97 97),Z3103,Z5053⟩,⟨⟨Z1012,(R (R Z7068 u71 71) u77 77),Z1012,Z1012⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3443,Z5571⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2376 112),Z3668,Z5781⟩⟩,⟨⟨⟨Z353,(R Z6114 u71 71),Z353,Z353⟩,(R u96 Z1557 96),(R u55 Z2807 55),Z4389⟩,⟨⟨Z746,Z6406,Z746,Z746⟩,Z1834,Z3207,Z5288⟩,⟨⟨(R u85 Z1070 85),Z7307,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2184 u74 74),Z3508,Z5629⟩,⟨(R Z1359 u74 74),(R u112 Z2433 112),Z3769,Z5828⟩⟩,⟨⟨⟨Z475,(R Z6182 u74 74),Z475,Z475⟩,(R u96 Z1604 96),Z2946,Z4589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6544,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u37 Z1931 37),Z3317,Z5393⟩,⟨⟨(R Z1169 u21 21),Z7495,(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2230,Z3561,Z5692⟩,⟨Z1403,(R u112 Z2479 112),Z3856,Z5861⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z6268,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u96 Z1650 96),(R (R Z3025 u51 51) u57 57),Z4705⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6672,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u48 Z2045 48),Z3384,Z5526⟩,⟨⟨(R u96 Z1236 96),Z7585,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2287 112),Z3642,Z5741⟩,⟨(R u96 Z1444 96),(R u113 Z2556 113),Z3981,(R Z5970 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6068 u70 70),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1520 32),Z2679,Z4217⟩,⟨⟨Z695,Z6358,Z695,Z695⟩,Z1765,Z3115,Z5107⟩,⟨⟨Z1017,(R Z7088 u71 71),Z1017,Z1017⟩,(R (R Z2131 u73 73) u97 97),Z3456,Z5578⟩,⟨Z1316,(R u112 Z2386 112),Z3699,Z5787⟩⟩,⟨⟨⟨Z359,(R Z6120 u71 71),Z359,Z359⟩,(R u96 Z1561 96),(R Z2891 u119 119),Z4417⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z6424,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,Z1847,Z3260,Z5309⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z7398 u77 77),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z2193,Z3527,Z5651⟩,⟨Z1376,(R u112 Z2437 112),Z3820,Z5832⟩⟩,⟨⟨⟨Z512,(R Z6200 u74 74),Z512,Z512⟩,(R u96 Z1608 96),Z2965,Z4629⟩,⟨⟨(R Z904 u2 2),Z6568,(R Z904 u2 2),(R Z904 u2 2)⟩,(R u55 (R u37 Z1989 37) 55),Z3322,Z5410⟩,⟨⟨Z1201,Z7512,Z1201,Z1201⟩,Z2237,Z3575,Z5702⟩,⟨Z1409,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z3862,Z5865⟩⟩,⟨⟨⟨Z567,Z6292,Z567,Z567⟩,(R u96 Z1654 96),Z3046,Z4760⟩,⟨⟨Z971,Z6793,Z971,Z971⟩,(R u112 Z2058 112),Z3393,Z5531⟩,⟨(R u96 Z1247 96),Z2314,Z3649,Z5746⟩,⟨(R u96 Z1451 96),(R u113 Z2604 113),Z4029,Z5996⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R (R Z6034 u70 70) u74 74),Z158,Z158⟩,Z1485,Z2628,Z4101⟩,⟨⟨(R Z614 u74 74),(R Z6306 u77 77),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1712,Z3054,Z4882⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6918 u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R u112 Z2070 112),Z3412,Z5550⟩,⟨Z1281,(R (R Z2345 u77 77) u101 101),Z3656,Z5760⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6100 u70 70),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1532 32),(R u118 (R Z2782 u117 117) 118),Z4249⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z6380,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,(R (R Z1813 u67 67) u97 97),(R Z3153 u117 117),Z5186⟩,⟨⟨Z1027,(R Z7126 u71 71),Z1027,Z1027⟩,Z2144,Z3495,Z5583⟩,⟨Z1335,(R u48 Z2408 48),Z3756,Z5815⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),(R Z6160 u71 71),(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,(R u32 Z1580 32),(R u113 Z2930 113),Z4509⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6496,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1866,(R u48 (R u32 Z3280 32) 48),Z5362⟩,⟨⟨(R u85 Z1122 85),(R Z7410 u77 77),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2205,Z3538,Z5681⟩,⟨Z1388,(R u112 Z2472 112),Z3828,Z5849⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R Z6234 u77 77),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1643 96),Z2998,Z4677⟩,⟨⟨Z927,Z6600,Z927,Z927⟩,(R (R Z2025 u71 71) u101 101),Z3331,Z5505⟩,⟨⟨(R u32 Z1216 32),Z7521,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2259 48),Z3615,Z5715⟩,⟨(R u32 Z1420 32),(R u118 (R u113 Z2549 113) 118),Z3874,Z5872⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z6042 u70 70) u77 77),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1499,Z2648,Z4169⟩,⟨⟨Z622,(R Z6324 u77 77),Z622,Z622⟩,Z1749,Z3077,Z4903⟩,⟨⟨Z1005,(R Z6960 u70 70),Z1005,Z1005⟩,(R (R Z2105 u9 9) u33 33),Z3433,Z5563⟩,⟨(R (R Z1301 u73 73) u81 81),(R u48 Z2363 48),Z3663,Z5767⟩⟩,⟨⟨⟨Z320,(R (R Z6110 u71 71) u77 77),Z320,Z320⟩,(R u96 Z1546 96),(R u55 Z2795 55),Z4337⟩,⟨⟨Z736,Z6398,Z736,Z736⟩,Z1818,Z3181,Z5227⟩,⟨⟨Z1037,(R Z7202 u74 74),Z1037,Z1037⟩,Z2159,Z3503,Z5597⟩,⟨(R Z1354 u74 74),(R u112 Z2430 112),Z3764,Z5825⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R Z6174 u74 74) u77 77),(R Z405 u70 70),(R Z405 u70 70)⟩,(R u96 Z1601 96),(R u113 Z2937 113),Z4545⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6524,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R u112 (R u96 Z3306 96) 112),Z5374⟩,⟨⟨Z1148,Z7490,Z1148,Z1148⟩,Z2227,Z3555,Z5685⟩,⟨Z1400,(R u112 Z2476 112),Z3832,Z5856⟩⟩,⟨⟨⟨Z557,Z6244,Z557,Z557⟩,(R u96 Z1647 96),Z3009,Z4693⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6652,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R (R (R Z2029 u71 71) u101 101) u119 119),Z3351,Z5522⟩,⟨⟨(R u96 Z1229 96),Z7578,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2281 112),Z3632,Z5730⟩,⟨(R u32 Z1431 32),(R u118 (R u113 Z2553 113) 118),Z3881,(R Z5962 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6050 u70 70),Z186,Z186⟩,(R u85 Z1510 85),Z2673,Z4197⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6348 u77 77),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1761 u66 66) u97 97),Z3105,Z5056⟩,⟨⟨Z1014,(R Z7082 u71 71),Z1014,Z1014⟩,Z2110,Z3445,Z5574⟩,⟨(R (R Z1306 u73 73) u81 81),(R u112 Z2377 112),Z3672,Z5782⟩⟩,⟨⟨⟨Z354,(R Z6115 u71 71),Z354,Z354⟩,(R u96 Z1558 96),(R u55 (R (R Z2810 u51 51) u53 53) 55),Z4397⟩,⟨⟨Z747,Z6408,Z747,Z747⟩,Z1840,Z3211,Z5291⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z7309,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,(R Z2185 u74 74),Z3510,Z5631⟩,⟨Z1360,(R u112 Z2434 112),Z3771,Z5829⟩⟩,⟨⟨⟨Z478,(R Z6190 u74 74),Z478,Z478⟩,(R u96 Z1605 96),Z2958,Z4601⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6548,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1950 u54 54),Z3318,Z5394⟩,⟨⟨(R u85 Z1175 85),Z7498,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2231,Z3564,Z5697⟩,⟨Z1406,(R u112 Z2482 112),Z3859,Z5862⟩⟩,⟨⟨⟨(R Z563 u67 67),Z6272,(R Z563 u67 67),(R Z563 u67 67)⟩,(R u96 Z1651 96),Z3041,Z4717⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6704,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u48 Z2047 48),Z3385,Z5528⟩,⟨⟨(R u96 Z1238 96),Z7617,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2295,Z3644,Z5742⟩,⟨(R u96 Z1445 96),(R u113 Z2557 113),Z3993,(R Z5972 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6076 u70 70),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1521 32),Z2680,Z4221⟩,⟨⟨Z697,Z6359,Z697,Z697⟩,(R (R Z1786 u33 33) u51 51),Z3121,Z5111⟩,⟨⟨Z1018,(R Z7093 u71 71),Z1018,Z1018⟩,(R (R Z2133 u73 73) u97 97),Z3460,Z5579⟩,⟨Z1327,(R u112 Z2387 112),Z3701,Z5788⟩⟩,⟨⟨⟨Z366,(R Z6126 u71 71),Z366,Z366⟩,Z1570,(R u113 Z2921 113),Z4449⟩,⟨⟨(R Z773 u77 77),Z6428,(R Z773 u77 77),(R Z773 u77 77)⟩,Z1848,(R Z3261 u119 119),Z5311⟩,⟨⟨Z1095,(R Z7400 u77 77),Z1095,Z1095⟩,Z2201,Z3528,Z5652⟩,⟨Z1380,(R u48 Z2457 48),Z3821,Z5833⟩⟩,⟨⟨⟨Z518,(R Z6208 u74 74),Z518,Z518⟩,(R u32 Z1628 32),Z2991,Z4633⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z6576,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R u37 Z1990 37),Z3324,Z5411⟩,⟨⟨(R u32 Z1209 32),Z7513,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2238,Z3577,Z5704⟩,⟨Z1411,(R u113 Z2506 113),Z3863,Z5866⟩⟩,⟨⟨⟨Z588,(R Z6294 u77 77),Z588,Z588⟩,(R u96 Z1655 96),Z3047,Z4783⟩,⟨⟨Z980,Z6795,Z980,Z980⟩,(R u112 Z2061 112),Z3394,Z5538⟩,⟨Z1254,(R u37 Z2315 37),Z3651,Z5748⟩,⟨(R u96 Z1452 96),(R u113 Z2605 113),Z4033,Z6004⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R (R Z6036 u70 70) u74 74),Z159,Z159⟩,(R Z1487 u21 21),Z2645,Z4121⟩,⟨⟨Z616,(R Z6308 u77 77),Z616,Z616⟩,(R (R Z1733 u33 33) u50 50),Z3073,Z4897⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6946 u70 70),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u112 Z2074 112),Z3425,Z5560⟩,⟨Z1284,(R (R Z2346 u77 77) u101 101),Z3658,Z5763⟩⟩,⟨⟨⟨Z308,(R (R Z6102 u71 71) u74 74),Z308,Z308⟩,(R u32 Z1533 32),(R u118 (R Z2783 u117 117) 118),Z4281⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z6392,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R (R Z1814 u67 67) u97 97),(R Z3155 u117 117),Z5189⟩,⟨⟨Z1029,(R Z7127 u71 71),Z1029,Z1029⟩,Z2145,Z3496,Z5584⟩,⟨Z1337,(R u48 Z2411 48),Z3759,Z5816⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),(R Z6164 u71 71),(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,(R u32 Z1581 32),(R u113 Z2933 113),Z4517⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6500,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1869,(R u48 (R u32 Z3283 32) 48),Z5368⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R Z7412 u77 77),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,Z2208,Z3539,Z5682⟩,⟨Z1394,(R u112 Z2473 112),Z3829,Z5852⟩⟩,⟨⟨⟨Z544,Z6238,Z544,Z544⟩,(R u96 Z1644 96),Z2999,Z4681⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6632,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R (R (R Z2026 u71 71) u101 101) u119 119),Z3333,Z5508⟩,⟨⟨(R u32 Z1218 32),Z7538,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2261 48),Z3616,Z5716⟩,⟨(R u32 Z1424 32),(R u113 Z2550 113),Z3875,(R Z5954 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6044 u70 70) u77 77),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u85 Z1501 85),(R (R Z2652 u50 50) u51 51),Z4181⟩,⟨⟨Z628,(R Z6328 u77 77),Z628,Z628⟩,Z1750,Z3078,Z4929⟩,⟨⟨Z1010,(R (R Z7039 u71 71) u74 74),Z1010,Z1010⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3436,Z5564⟩,⟨(R Z1302 u81 81),(R u48 Z2364 48),Z3665,Z5779⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6112 u71 71) u77 77),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1547 96),(R u55 Z2796 55),Z4349⟩,⟨⟨Z738,Z6399,Z738,Z738⟩,Z1821,(R Z3182 u54 54),Z5246⟩,⟨⟨Z1040,(R Z7214 u74 74),Z1040,Z1040⟩,Z2170,Z3505,Z5614⟩,⟨Z1355,(R u112 Z2431 112),Z3765,Z5826⟩⟩,⟨⟨⟨Z471,(R Z6178 u74 74),Z471,Z471⟩,(R u96 Z1602 96),(R u113 Z2939 113),Z4549⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6528,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R u112 (R u96 Z3309 96) 112),Z5381⟩,⟨⟨(R u55 Z1155 55),Z7492,(R u55 Z1155 55),(R u55 Z1155 55)⟩,Z2228,Z3559,Z5686⟩,⟨Z1401,(R u112 Z2477 112),Z3854,Z5859⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z6252,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u96 Z1648 96),Z3018,Z4697⟩,⟨⟨Z936,Z6664,Z936,Z936⟩,(R u48 Z2039 48),Z3352,Z5524⟩,⟨⟨(R u96 Z1232 96),Z7579,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2285 112),Z3639,Z5731⟩,⟨(R u32 Z1432 32),(R u118 (R u113 Z2554 113) 118),Z3973,(R Z5964 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6052 u70 70),Z187,Z187⟩,(R Z1515 u77 77),Z2675,Z4201⟩,⟨⟨Z676,Z6352,Z676,Z676⟩,(R (R Z1762 u66 66) u97 97),Z3108,Z5072⟩,⟨⟨Z1015,(R Z7084 u71 71),Z1015,Z1015⟩,Z2112,Z3446,Z5576⟩,⟨Z1307,(R u112 Z2378 112),Z3677,Z5785⟩⟩,⟨⟨⟨Z356,(R Z6118 u71 71),Z356,Z356⟩,(R u96 Z1559 96),(R u55 (R (R Z2813 u51 51) u53 53) 55),Z4401⟩,⟨⟨Z749,Z6412,Z749,Z749⟩,Z1843,(R u55 Z3222 55),Z5297⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z7318,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,(R Z2188 u74 74),Z3512,Z5647⟩,⟨Z1374,(R u112 Z2435 112),Z3773,Z5830⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),(R Z6192 u74 74),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u96 Z1606 96),Z2959,Z4617⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6560,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1972 u70 70) u101 101),Z3319,Z5407⟩,⟨⟨(R u85 Z1185 85),Z7499,(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2235,Z3572,Z5699⟩,⟨Z1407,(R u112 Z2484 112),Z3860,Z5863⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z6284,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u96 Z1652 96),Z3044,Z4725⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6708,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u48 Z2048 48),Z3386,Z5529⟩,⟨(R u96 Z1244 96),(R u37 Z2312 37),Z3645,Z5743⟩,⟨(R u96 Z1446 96),(R u113 Z2558 113),Z4005,Z5978⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6080 u70 70),Z261,Z261⟩,(R u32 Z1522 32),(R u118 Z2774 118),Z4233⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z6360,(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z3131 u53 53) u57 57),Z5114⟩,⟨⟨Z1019,(R Z7094 u71 71),Z1019,Z1019⟩,(R (R Z2134 u73 73) u97 97),Z3462,Z5580⟩,⟨Z1328,(R u112 Z2388 112),Z3703,Z5794⟩⟩,⟨⟨⟨Z377,(R Z6128 u71 71),Z377,Z377⟩,(R u32 Z1573 32),(R u113 Z2924 113),Z4481⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z6440,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,Z1854,(R Z3262 u119 119),Z5312⟩,⟨⟨(R Z1116 u21 21),(R Z7402 u77 77),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2202,Z3531,Z5658⟩,⟨Z1381,(R u48 Z2462 48),Z3823,Z5834⟩⟩,⟨⟨⟨Z519,(R Z6212 u74 74),Z519,Z519⟩,(R u32 Z1629 32),Z2993,Z4637⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6580,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u55 (R u37 Z1993 37) 55),Z3325,Z5414⟩,⟨⟨(R u32 Z1210 32),Z7515,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2240,Z3591,Z5706⟩,⟨Z1413,(R u113 Z2508 113),Z3866,Z5867⟩⟩,⟨⟨⟨Z590,(R Z6295 u77 77),Z590,Z590⟩,(R u96 Z1656 96),Z3048,Z4798⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6807,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u112 Z2064 112),Z3395,Z5541⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z2342 u101 101),Z3652,Z5749⟩,⟨(R u96 Z1456 96),(R u113 Z2615 113),Z4045,Z6008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17400 ok17400)
