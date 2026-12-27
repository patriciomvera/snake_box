import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32394 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1116991674574110772) (lf 286731) (lf 286731)) (node (lf 64324987412517) (lf 675618011847245838) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 1125984577425539098) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 1099009158747635780) (lf 3408153) (lf 3408153))) (node (node (lf 113811198828687) (lf 8043591150937750011934) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124085) (lf 1062927584633438222) (lf 4094124085) (lf 4094124085)) (node (lf 1117024664621449384) (lf 5503336484) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293509)) (node (node (lf 50029859659787) (lf 8559964864919107715080) (lf 50029859659787) (lf 50029859659787)) (node (lf 1468216364308684866) (lf 13288128532) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9298276040563618513108) (lf 134148203773990) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3277173)) (node (node (lf 57727649128485) (lf 675616914483101708) (lf 57727649128485) (lf 57727649128485)) (node (lf 43435743043599) (lf 1071939182068531222) (lf 43435743043599) (lf 43435743043599)) (node (lf 14020102025498824900668) (lf 130857722298476) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 927831143905607708))) (node (node (node (lf 1188989886728962057) (lf 1080966176089964602) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 65425170161715) (lf 909805195020763150) (lf 65425170161715) (lf 65425170161715)) (node (lf 1794261) (lf 135250265948186) (lf 1794261) (lf 1794261)) (node (lf 3195173) (lf 9224416983027188301898) (lf 3195173) (lf 3195173))) (node (node (lf 96766755176584) (lf 76968364351500) (lf 96766755176584) (lf 96766755176584)) (node (lf 16980091061) (lf 82466727706644) (lf 16980091061) (lf 16980091061)) (node (lf 68727060930637) (lf 108857154650148) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)) (node (node (lf 33537050976269) (lf 74772293926920) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 137447141163028) (lf 57729259970569) (lf 57729259970569)) (node (lf 140204444672215) (lf 137447141425190) (lf 140204444672215) (lf 140204444672215)) (lf 3244411)) (node (node (lf 59926403915789) (lf 1062926485121433612) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 108861718052886) (lf 5436465225) (lf 5436465225)) (node (lf 140204310388927) (lf 134148203774002) (lf 140204310388927) (lf 140204310388927)) (lf 963877533244899358))) (node (node (node (lf 9814001127880497659915) (lf 963883583041880142) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 8120639543) (lf 108861181181966) (lf 8120639543) (lf 8120639543)) (node (lf 8523604055) (lf 1107970178647883802) (lf 8523604055) (lf 8523604055)) (lf 3522861)) (node (node (lf 1252047977422454807) (lf 4563697697) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 17114325179) (lf 909811792090447892) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735759) (lf 135247849734180) (lf 140203907735759) (lf 140203907735759)) (lf 3359067)) (node (node (lf 105014032031895) (lf 1062924286098440200) (lf 105014032031895) (lf 105014032031895)) (node (lf 50033081278475) (lf 1098989367538040852) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905775456441) (lf 15570108484) (lf 136905775456441) (lf 136905775456441)) (lf 734172510832263184)) (node (node (lf 131403519221903) (lf 135249326424076) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158293) (lf 1107967979624480790) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293443) (lf 129749620506674) (lf 3293443) (lf 3293443)) (lf 837764099630121004))) (node (node (node (lf 774704907479523460) (lf 1144031964036055126) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 9150418326558640242840) (lf 909805195021025294) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134156258181349) (lf 134148203528228) (lf 134156258181349) (lf 134156258181349)) (lf 3440955)) (node (node (lf 13745439023113) (lf 630578720125583368) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515697) (lf 130849265975316) (lf 1515697) (lf 1515697)) (node (lf 132507124990128) (lf 16509747238) (lf 132507124990128) (lf 132507124990128)) (lf 3309923)) (node (node (lf 29140078370853) (lf 9002650696090946486284) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 1126029657402867732) (lf 42336231399437) (lf 42336231399437)) (node (lf 13946297033705294348346) (lf 129755928952906) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 878304192119652376)) (node (node (lf 16174686383) (lf 1098955282677645324) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 8781559988681230073878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 1062960569982206020) (lf 3293453) (lf 3293453)) (lf 954870335063883822)))) (node (node (node (node (lf 1597573) (lf 954870335600754742) (lf 1597573) (lf 1597573)) (node (lf 64325524299813) (lf 675618013994729486) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626072694859) (lf 84667898576922) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244315) (lf 9076707920249398837318) (lf 3244315) (lf 3244315))) (node (node (lf 113261375897743) (lf 7822320299542938452008) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094074925) (lf 8707908115977032499214) (lf 4094074925) (lf 4094074925)) (node (lf 8255283307) (lf 134148203626532) (lf 8255283307) (lf 8255283307)) (lf 3260743)) (node (node (lf 10404369013426366930954) (lf 9224065665972369047560) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 113263121064130) (lf 15838576660) (lf 113263121064130) (lf 113263121064130)) (node (lf 9298262528114529304756) (lf 1062958370958917670) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3252619)) (node (node (lf 89464347826477860678565896) (lf 7453178237092054122508) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100949364644900102929465358) (lf 10066640918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549869) (lf 134156391448686) (lf 16980549869) (lf 16980549869)) (lf 981874339434151964))) (node (node (node (lf 110511187370117) (lf 954873083104755784) (lf 110511187370117) (lf 110511187370117)) (node (lf 65425170161703) (lf 1098956382188896270) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745101) (lf 1044919782925025306) (lf 1745101) (lf 1745101)) (node (lf 3326245) (lf 1062977062656868434) (lf 3326245) (lf 3326245))) (node (node (lf 46731190542357) (lf 9529729038) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 82468875190292) (lf 4228341815) (lf 4228341815)) (node (lf 13429788193594314408012) (lf 1126008766681628708) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359055)) (node (node (lf 10478020867438799912972) (lf 111059801817096) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15570903238) (lf 135247849619476) (lf 15570903238) (lf 15570903238)) (node (lf 1144050661371822294) (lf 13288128562) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3391869)) (node (node (lf 103365905588364) (lf 891789696731234316) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965261) (lf 129752439291926) (lf 7583965261) (lf 7583965261)) (node (lf 1056895) (lf 1044943972181000242) (lf 1056895) (lf 1056895)) (lf 878296496611885096))) (node (node (node (lf 24740957888523) (lf 963886881576763476) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825541145) (lf 129751902421006) (lf 3825541145) (lf 3825541145)) (node (lf 12987084340326780502048) (lf 9002920919765170602010) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3522863)) (node (node (lf 118207768879251) (lf 1056836) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226783) (lf 1098962979258581012) (lf 12819226783) (lf 12819226783)) (node (lf 139654084813006) (lf 1099005860212703268) (lf 139654084813006) (lf 139654084813006)) (lf 3539291)) (node (node (lf 87421510402190) (lf 1062924286098554888) (lf 87421510402190) (lf 87421510402190)) (node (lf 99739700883462732043010058) (lf 129749620506644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905574121656) (lf 16509747268) (lf 136905574121656) (lf 136905574121656)) (lf 837759150552727568)) (node (node (lf 130853696299150) (lf 1044912086343630860) (lf 130853696299150) (lf 130853696299150)) (node (lf 1999061) (lf 82468875567126) (lf 1999061) (lf 1999061)) (node (lf 3449251) (lf 137447141425202) (lf 3449251) (lf 3449251)) (lf 954857689941966892))) (node (node (node (lf 1171471) (lf 1117012567442522202) (lf 1171471) (lf 1171471)) (node (lf 34638576115739) (lf 1125977980356034574) (lf 34638576115739) (lf 34638576115739)) (node (lf 66527500509225) (lf 13288128548) (lf 66527500509225) (lf 66527500509225)) (lf 3350935)) (node (node (lf 84628054252200188107210760) (lf 8707502788712033533960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 614467) (lf 3355754516) (lf 614467) (lf 614467)) (node (lf 16846348531) (lf 111055640870950) (lf 16846348531) (lf 16846348531)) (lf 3309929)) (node (node (lf 30239724216359) (lf 76968364245004) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 1126034055449444372) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204713140411) (lf 137452510462026) (lf 140204713140411) (lf 140204713140411)) (lf 981874339165716504)) (node (node (lf 11879653521) (lf 9529622542) (lf 11879653521) (lf 11879653521)) (node (lf 14430027926) (lf 9224443976037650251798) (lf 14430027926) (lf 14430027926)) (node (lf 3375377) (lf 129749620506692) (lf 3375377) (lf 3375377)) (lf 1135014320159031342)))) (node (node (node (node (lf 9463472261) (lf 981891933365026870) (lf 9463472261) (lf 9463472261)) (node (lf 134153036562613) (lf 9076473702282449567758) (lf 134153036562613) (lf 134153036562613)) (node (lf 12765696389844703002698) (lf 10335322138) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391773) (lf 9003056051943247773766) (lf 3391773) (lf 3391773))) (node (node (lf 82209907356971112272592904) (lf 7822257255745224917044) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107757) (lf 8781713106670514438158) (lf 8389107757) (lf 8389107757)) (node (lf 8255266891) (lf 5503483940) (lf 8255266891) (lf 8255266891)) (lf 3457353)) (node (node (lf 120409073901723) (lf 74772293910536) (lf 120409073901723) (lf 120409073901723)) (node (lf 44535120453701) (lf 16778215444) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528440148023) (lf 111056177938470) (lf 66528440148023) (lf 66528440148023)) (lf 3375481)) (node (node (lf 127555698294953) (lf 9002704739286475030540) (lf 127555698294953) (lf 127555698294953)) (node (lf 131405532717199) (lf 909809593067290646) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827243729007) (lf 137455329034356) (lf 69827243729007) (lf 69827243729007)) (lf 878294296917508126))) (node (node (node (lf 900812294115631236) (lf 954875284275494988) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 104465954168982) (lf 909805195020779534) (lf 104465954168982) (lf 104465954168982)) (node (lf 1679517) (lf 1125984577425653786) (lf 1679517) (lf 1679517)) (node (lf 3309863) (lf 1126027458379579474) (lf 3309863) (lf 3309863))) (node (node (lf 1243039678521868309) (lf 1062927584633036814) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228309039) (lf 1098960780235292692) (lf 4228309039) (lf 4228309039)) (node (lf 1135039063399366860) (lf 1071967769371164708) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3227987)) (node (node (lf 12684861581) (lf 130851011411976) (lf 12684861581) (lf 12684861581)) (node (lf 1663051) (lf 1044943972181000212) (lf 1663051) (lf 1663051)) (node (lf 1144050111280234678) (lf 15838576690) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3506557)) (node (node (lf 1433647) (lf 9395798028) (lf 1433647) (lf 1433647)) (node (lf 12470404365078758056002) (lf 137449020801046) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 3162371) (lf 1126008766681628722) (lf 3162371) (lf 3162371)) (lf 900827139132686376))) (node (node (node (lf 42333143965709) (lf 1117009268907638868) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 137448483930126) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 9224416956638909235226) (lf 1876163) (lf 1876163)) (lf 3277107)) (node (node (lf 100615985488019) (lf 13557047370) (lf 100615985488019) (lf 100615985488019)) (node (lf 1056831) (lf 294932) (lf 1056831) (lf 1056831)) (node (lf 1974385) (lf 557094) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 270367) (lf 8707908112678497615880) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 137447141425172) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727732002907) (lf 127556637229126) (lf 68727732002907) (lf 68727732002907)) (lf 963877532305375248)) (node (node (lf 3288719377) (lf 891789696731480076) (lf 3288719377) (lf 3288719377)) (node (lf 52232641470535) (lf 1098960780235669526) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 1071986461069115442) (lf 3178761) (lf 3178761)) (lf 981891932693938220))) (node (node (node (lf 25840603750411) (lf 1135043456478969976) (lf 25840603750411) (lf 25840603750411)) (node (lf 11585104751533025091610) (lf 9076689875064563744782) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1621361843598065704) (lf 15838576676) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473729)) (node (node (lf 12349284488) (lf 909801896485748744) (lf 12349284488) (lf 12349284488)) (node (lf 46734412161093) (lf 127550328455188) (lf 46734412161093) (lf 46734412161093)) (node (lf 1675407239156768852) (lf 130849266090022) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3342701)) (node (node (lf 1384489) (lf 909804095509004300) (lf 1384489) (lf 1384489)) (node (lf 13758980237) (lf 10066624534) (lf 13758980237) (lf 13758980237)) (node (lf 1144052860663513274) (lf 16375513170) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 878294296783290396)) (node (node (lf 1378131176279400482) (lf 909805195020632078) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5973401673) (lf 84666959036442) (lf 5973401673) (lf 5973401673)) (node (lf 3277077) (lf 1062977062656868420) (lf 3277077) (lf 3277077)) (lf 918833290969448500)))) (node (node (node (node (lf 40134926016521) (lf 963872585778118714) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772796967) (lf 78067876003854) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698504347) (lf 127553684439066) (lf 14698504347) (lf 14698504347)) (node (lf 3359007) (lf 1071967769371230282) (lf 3359007) (lf 3359007))) (node (node (lf 97316511015053) (lf 8855392017465150701620) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107357) (lf 9076897040647423164430) (lf 12685107357) (lf 12685107357)) (node (lf 62129722712109) (lf 134148203773988) (lf 62129722712109) (lf 62129722712109)) (lf 3244363)) (node (node (lf 981886983952621714) (lf 1098953083654012936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 57729259986953) (lf 5503336468) (lf 57729259986953) (lf 57729259986953)) (node (lf 1684412239320891446) (lf 1126010965704917030) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3506553)) (node (node (lf 26941055082509) (lf 76970377641996) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776895118) (lf 1098960780235423766) (lf 130855776895118) (lf 130855776895118)) (node (lf 115457138711701987074490430) (lf 5503483954) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 819744752982736926))) (node (node (node (lf 5033271307) (lf 1117004868713644108) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 1098956382188912654) (lf 1515577) (lf 1515577)) (node (lf 6376087631) (lf 1044919782925172762) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 1126034055449444434) (lf 3375405) (lf 3375405))) (node (node (lf 47830836387863) (lf 1056788) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 84664945688596) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 127550328815652) (lf 1957999) (lf 1957999)) (lf 3424597)) (node (node (lf 86441664369572614550798358) (lf 74772294025224) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 58829979623499) (lf 111056177938452) (lf 58829979623499) (lf 58829979623499)) (node (lf 113643749955258445145505848) (lf 16778215474) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3506559)) (node (node (lf 61026049777679) (lf 127552744914956) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 82468875419670) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 1098989367538040882) (lf 3227907) (lf 3227907)) (lf 981877088682983464))) (node (node (node (lf 86321394720901) (lf 981902377450422358) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622837) (lf 78070828908558) (lf 16711622837) (lf 16711622837)) (node (lf 133056209371298) (lf 108856349081636) (lf 133056209371298) (lf 133056209371298)) (lf 3359031)) (node (node (lf 963857191877664914) (lf 1062958370958917665) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564857) (lf 111055640756244) (lf 1564857) (lf 1564857)) (node (lf 132507192107241) (lf 15570108454) (lf 132507192107241) (lf 132507192107241)) (lf 3162467)) (node (node (lf 1335331) (lf 639588115450806284) (lf 1335331) (lf 1335331)) (node (lf 119860593516738) (lf 1108013059601661972) (lf 119860593516738) (lf 119860593516738)) (node (lf 69827243630651) (lf 135253218738246) (lf 69827243630651) (lf 69827243630651)) (lf 756694357796782104)) (node (node (lf 7583703057) (lf 1125976880844406796) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 891795195094941718) (lf 65426781003799) (lf 65426781003799)) (node (lf 3358987) (lf 1126035154961088562) (lf 3358987) (lf 3358987)) (lf 878300895061114926))) (node (node (node (lf 9961593097067841052682) (lf 6862999529118679597084) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 137451705696443) (lf 8781559984283183562766) (lf 137451705696443) (lf 137451705696443)) (node (lf 136905372803241) (lf 16778215460) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 32437539397643) (lf 1071931485487005704) (lf 32437539397643) (lf 32437539397643)) (node (lf 1459212463588810818) (lf 135247849373716) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104933028053) (lf 5503483942) (lf 139104933028053) (lf 139104933028053)) (lf 3457393)) (node (node (lf 57727112241189) (lf 1071933684510261260) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 909809593067274262) (lf 1695823) (lf 1695823)) (node (lf 68727732084845) (lf 130857453863016) (lf 68727732084845) (lf 68727732084845)) (lf 819744752848519196)) (node (node (lf 31339638579237) (lf 1071934784021889038) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 1062934181702828058) (lf 5973385241) (lf 5973385241)) (node (lf 3277079) (lf 1126027458379579460) (lf 3277079) (lf 3277079)) (lf 963877534721294388))))) (node (node (node (node (node (lf 141841429446666) (lf 1135006073083625524) (lf 141841429446666) (lf 141841429446666)) (node (lf 64324987412501) (lf 675618011981463566) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232909905995) (lf 10335076378) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424537) (lf 1126035154961088580) (lf 3424537) (lf 3424537))) (node (node (lf 95668115996815) (lf 7379508369780556333096) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124077) (lf 1071934784022396942) (lf 4094124077) (lf 4094124077)) (node (lf 1080992018976014504) (lf 127550328553508) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342661)) (node (node (lf 50031738740763) (lf 84671522357256) (lf 50031738740763) (lf 50031738740763)) (node (lf 1468220762355195970) (lf 13556596756) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9298276040563618513076) (lf 135247849619494) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3309941)) (node (node (lf 57728185999397) (lf 693631310845132812) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556239) (lf 1098960780235407382) (lf 61028197556239) (lf 61028197556239)) (node (lf 139105067245805) (lf 134156257230956) (lf 139105067245805) (lf 139105067245805)) (lf 954852741669879836))) (node (node (node (lf 84122371432581) (lf 1135009371618508858) (lf 84122371432581) (lf 84122371432581)) (node (lf 30239992635415) (lf 78070828793870) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794253) (lf 137449289236506) (lf 1794253) (lf 1794253)) (node (lf 3227941) (lf 9224434997425697816650) (lf 3227941) (lf 3227941))) (node (node (lf 10403111059) (lf 76974471299084) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 82467935666196) (lf 12684992669) (lf 12684992669)) (node (lf 68727060930605) (lf 1062958370958917668) (lf 68727060930605) (lf 68727060930605)) (lf 3457357)) (node (node (lf 85835946946058649289785356) (lf 9127215112) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99135164195684672269221896) (lf 5503483924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140204444672183) (lf 1099005860212703270) (lf 140204444672183) (lf 140204444672183)) (lf 3277179)) (node (node (lf 11068532865974057410572) (lf 1098955282677268492) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965263) (lf 111060741341206) (lf 7583965263) (lf 7583965263)) (node (lf 140204511772862) (lf 137447141310514) (lf 140204511772862) (lf 140204511772862)) (lf 981874339568369694))) (node (node (node (lf 1155085) (lf 981897981551394894) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 111060204470286) (lf 3825639465) (lf 3825639465)) (node (lf 6376054815) (lf 1125984577425801242) (lf 6376054815) (lf 6376054815)) (lf 3359023)) (node (node (lf 1252047979033067543) (lf 311329) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292335) (lf 1044919782924828692) (lf 12819292335) (lf 12819292335)) (node (lf 140203907735727) (lf 137447141425188) (lf 140203907735727) (lf 140203907735727)) (lf 3391835)) (node (node (lf 105014032031887) (lf 1107960283043233800) (lf 105014032031887) (lf 105014032031887)) (node (lf 58829174300683) (lf 1107996566926999572) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905641238713) (lf 15838576708) (lf 136905641238713) (lf 136905641238713)) (lf 756694357259911184)) (node (node (lf 131404458745999) (lf 137448349712396) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 1125982378402398230) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 130849266352178) (lf 3318163) (lf 3318163)) (lf 900814494413422636))) (node (node (node (lf 918820095555379332) (lf 1144031966183538774) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1531963) (lf 78070829056014) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 137447141064740) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 31337759301653) (lf 639585915219591176) (lf 31337759301653) (lf 31337759301653)) (node (lf 104466222612656) (lf 134148203511828) (lf 104466222612656) (lf 104466222612656)) (node (lf 132506990739632) (lf 16778215462) (lf 132506990739632) (lf 132506990739632)) (lf 3342691)) (node (node (lf 1315075283132653602) (lf 675616911396077580) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 59928551710733) (lf 1099009158747635732) (lf 59928551710733) (lf 59928551710733)) (node (lf 13946306040904549089338) (lf 130855440597066) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 918823944382414872)) (node (node (lf 11879686313) (lf 1107962482066604044) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215052822) (lf 9076707893861119770646) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326221) (lf 1107996566926999620) (lf 3326221) (lf 3326221)) (lf 963877534318641198)))) (node (node (node (node (lf 1335443) (lf 963870386754863158) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 7305586271203111387150) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 1098962979258679322) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 1044943972181098566) (lf 3277083) (lf 3277083))) (node (node (lf 1187857) (lf 7822230229749414133804) (lf 1187857) (lf 1187857)) (node (lf 4094074909) (lf 8781695092272004923406) (lf 4094074909) (lf 4094074909)) (node (lf 7315742795) (lf 137447141163044) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 10404369013426501148682) (lf 9127100424) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117661167575234) (lf 15972810772) (lf 117661167575234) (lf 117661167575234)) (node (lf 9298276040562678857908) (lf 1071965570347876390) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3277175)) (node (node (lf 128104984289417) (lf 693631313932140556) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929432590) (lf 82466727837718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549821) (lf 135255903092846) (lf 16980549821) (lf 16980549821)) (lf 1116982328255512604))) (node (node (node (lf 110511187435657) (lf 963880282359513160) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633159703) (lf 9529769998) (lf 65424633159703) (lf 65424633159703)) (node (lf 2072789) (lf 1062934181702942746) (lf 2072789) (lf 2072789)) (node (lf 3162407) (lf 1071984262045827154) (lf 3162407) (lf 3162407))) (node (node (lf 46732801155093) (lf 9530515470) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 1044917583901540372) (lf 4228341807) (lf 4228341807)) (node (lf 13429734148749316948012) (lf 111056177938468) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3457359)) (node (node (lf 103914386186381) (lf 9127477256) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490503816) (lf 137447141310484) (lf 13490503816) (lf 13490503816)) (node (lf 1144050661371822262) (lf 13556596786) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3416479)) (node (node (lf 129754989985965) (lf 909804095509151756) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448785) (lf 130851950936086) (lf 5436448785) (lf 5436448785)) (node (lf 1056893) (lf 1062958370958917682) (lf 1056893) (lf 1056893)) (lf 783718705078321192))) (node (node (node (lf 42333143932939) (lf 981901277938794580) (lf 42333143932939) (lf 42333143932939)) (node (lf 8120639513) (lf 130851414065166) (lf 8120639513) (lf 8120639513)) (node (lf 876579) (lf 9076707896060143026202) (lf 876579) (lf 876579)) (lf 3162419)) (node (node (lf 100615985504407) (lf 13288128545) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325167) (lf 1107970178647539732) (lf 17114325167) (lf 17114325167)) (node (lf 139654084812974) (lf 1099009158747635748) (lf 139654084812974) (lf 139654084812974)) (lf 3318163)) (node (node (lf 104464276209814) (lf 1071931485487513608) (lf 104464276209814) (lf 104464276209814)) (node (lf 99740291179273090748661770) (lf 130849266352148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056315) (lf 16778215492) (lf 2056315) (lf 2056315)) (lf 918823943845543952)) (node (node (lf 130854635823246) (lf 1062926485121548300) (lf 130854635823246) (lf 130854635823246)) (node (lf 1761367) (lf 1044917583901917206) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 1062977062656868402) (lf 3482023) (lf 3482023)) (lf 954870334929666092))) (node (node (node (lf 25839664226315) (lf 1135026963804553306) (lf 25839664226315) (lf 25839664226315)) (node (lf 67624193450035) (lf 891790797048430606) (lf 67624193450035) (lf 67624193450035)) (node (lf 1621361844068098120) (lf 13556596772) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3375425)) (node (node (lf 84628054252200188107194376) (lf 74769206771720) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 680003) (lf 4563714068) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 5503336486) (lf 2007157) (lf 2007157)) (lf 3457387)) (node (node (lf 1324083581899038754) (lf 9395404812) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12249124497688531386380) (lf 1126035154961088532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139105067229403) (lf 15570108498) (lf 139105067229403) (lf 139105067229403)) (lf 981891931351760920)) (node (node (lf 16174686377) (lf 78068681179150) (lf 16174686377) (lf 16174686377)) (node (lf 16510541974) (lf 9224480004834669281302) (lf 16510541974) (lf 16510541974)) (node (lf 3457297) (lf 130849266352196) (lf 3457297) (lf 3457297)) (lf 878301994975412276)))) (node (node (node (node (lf 9396355205) (lf 1135007172595253302) (lf 9396355205) (lf 9396355205)) (node (lf 16376070325) (lf 693632410490978318) (lf 16376070325) (lf 16376070325)) (node (lf 12765696389844703002650) (lf 108861986488346) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440925) (lf 9224434995226674561094) (lf 3440925) (lf 3440925))) (node (node (lf 82209907429036952849072140) (lf 8043618184630142189620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 9003074035555431710734) (lf 8389107741) (lf 8389107741)) (node (lf 13355992209000642732106) (lf 127550328700964) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3539273)) (node (node (lf 837756402579759250) (lf 1044909887320260616) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 48933166964805) (lf 4563812372) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826975031351) (lf 1062960569982205990) (lf 69826975031351) (lf 69826975031351)) (lf 3408249)) (node (node (lf 127555161366664) (lf 9224065668171392303116) (lf 127555161366664) (lf 127555161366664)) (node (lf 131405532684431) (lf 82468875321366) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826975227967) (lf 137455463252086) (lf 69826975227967) (lf 69826975227967)) (lf 774708756708950046))) (node (node (node (lf 900812294652502148) (lf 963882481382768716) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 135252682408119) (lf 78070828810254) (lf 135252682408119) (lf 135252682408119)) (node (lf 2072733) (lf 891797393312874522) (lf 2072733) (lf 2072733)) (node (lf 3326247) (lf 1099008059235991634) (lf 3326247) (lf 3326247))) (node (node (lf 1243039680132481045) (lf 1062927586042937358) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8523341879) (lf 1107967979624251412) (lf 8523341879) (lf 8523341879)) (node (lf 1135039063399366828) (lf 1098989367538040868) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277139)) (node (node (lf 1302559) (lf 134149546344456) (lf 1302559) (lf 1302559)) (node (lf 50033081294923) (lf 1062958370958917652) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 15972810802) (lf 2039929) (lf 2039929)) (lf 3539325)) (node (node (lf 26941189316623) (lf 108861046964236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1522263958689046594) (lf 82467935895574) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3187075) (lf 111056177938482) (lf 3187075) (lf 3187075)) (lf 918826693899681832))) (node (node (node (lf 42334217707533) (lf 1135023665269669972) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 78069889384462) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 9224470999834437779482) (lf 1876131) (lf 1876131)) (lf 3309875)) (node (node (lf 118208171532435) (lf 671777) (lf 118208171532435) (lf 118208171532435)) (node (lf 499769) (lf 3355738132) (lf 499769) (lf 499769)) (node (lf 62129856946281) (lf 13288128550) (lf 62129856946281) (lf 62129856946281)) (lf 3473761)) (node (node (lf 270365) (lf 8781695088973470040072) (lf 270365) (lf 270365)) (node (lf 981897982156300482) (lf 1062977062656868372) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68727732002875) (lf 129755660517446) (lf 68727732002875) (lf 68727732002875)) (lf 981874338628845584)) (node (node (lf 3288703017) (lf 76971317428236) (lf 3288703017) (lf 3288703017)) (node (lf 52232641470487) (lf 1107967979624628246) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211529) (lf 1099008059235991602) (lf 3211529) (lf 3211529)) (lf 1080958479508570156))) (node (node (node (lf 43432789794827) (lf 1144052854756982908) (lf 43432789794827) (lf 43432789794827)) (node (lf 138001394393243) (lf 909805195557945358) (lf 138001394393243) (lf 138001394393243)) (node (lf 136905372803301) (lf 15972810788) (lf 136905372803301) (lf 136905372803301)) (lf 3506497)) (node (node (lf 1269787) (lf 74772293779464) (lf 1269787) (lf 1269787)) (node (lf 11953868503918762827842) (lf 129749620146196) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1675405039931916340) (lf 134148203626534) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3244399)) (node (node (lf 26940786663461) (lf 76971317035020) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 82466727821334) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135045111048782010) (lf 16509747282) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 774708756574732316)) (node (node (lf 1378133375302656034) (lf 78070828662798) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5973401625) (lf 909811792090529818) (lf 5973401625) (lf 5973401625)) (node (lf 3293461) (lf 1071984262045827140) (lf 3293461) (lf 3293461)) (lf 954862087988478004)))) (node (node (node (node (lf 1188972293469110281) (lf 963877535123947578) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 31339772796951) (lf 9529753614) (lf 31339772796951) (lf 31339772796951)) (node (lf 16846119067) (lf 129752707727386) (lf 16846119067) (lf 16846119067)) (node (lf 3490079) (lf 1098989367538106442) (lf 3490079) (lf 3490079))) (node (node (lf 97316510998665) (lf 8043735281518988918842) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091067) (lf 693636807732150292) (lf 16980091067) (lf 16980091067)) (node (lf 68726792478797) (lf 135247849619492) (lf 68726792478797) (lf 68726792478797)) (lf 3260747)) (node (node (lf 1286173) (lf 9127116808) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 127550328553492) (lf 57729796874309) (lf 57729796874309)) (node (lf 1684415537855774774) (lf 129749620506662) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3539321)) (node (node (lf 59926672416805) (lf 909804095509135372) (lf 59926672416805) (lf 59926672416805)) (node (lf 130855776862350) (lf 1107967979624382486) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204578889967) (lf 127550328700978) (lf 140204578889967) (lf 140204578889967)) (lf 837759151492251678))) (node (node (node (lf 1812062219) (lf 1135019267223158860) (lf 1812062219) (lf 1812062219)) (node (lf 3825655861) (lf 1107963581577871374) (lf 3825655861) (lf 3825655861)) (node (lf 8523604059) (lf 1062934181703090202) (lf 8523604059) (lf 8523604059)) (node (lf 3391789) (lf 8781713156148537688168) (lf 3391789) (lf 3391789))) (node (node (lf 47832447000599) (lf 10067386390) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 10334978068) (lf 12819325111) (lf 12819325111)) (node (lf 61030076637231) (lf 129749620506660) (lf 61030076637231) (lf 61030076637231)) (lf 3359063)) (node (node (lf 86441664369572614550798350) (lf 1071931485487251464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50032947060747) (lf 1044946171204288532) (lf 50032947060747) (lf 50032947060747)) (node (lf 113643749955257345633878072) (lf 13288128580) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3539327)) (node (node (lf 61027123585039) (lf 129751768203276) (lf 61027123585039) (lf 61027123585039)) (node (lf 48933972369477) (lf 1044917583901769750) (lf 48933972369477) (lf 48933972369477)) (node (lf 3252619) (lf 1107996566926999602) (lf 3252619) (lf 3252619)) (lf 981891932425502760))) (node (node (node (lf 95118293082253) (lf 1080981571400237142) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 1071934784022134798) (lf 12416524441) (lf 12416524441)) (node (lf 15906709733) (lf 111055640772644) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 963870386017198226) (lf 1071986462344200300) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564849) (lf 5503221780) (lf 1564849) (lf 1564849)) (node (lf 132507192074417) (lf 15838576678) (lf 132507192074417) (lf 132507192074417)) (lf 3195235)) (node (node (lf 303139) (lf 78074720927756) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 1126027458379579412) (lf 1679437) (lf 1679437)) (node (lf 69827243499579) (lf 137452242026566) (lf 69827243499579) (lf 69827243499579)) (lf 774708756306296856)) (node (node (lf 11879702701) (lf 7453376395475658784780) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907527) (lf 8707754997987748134934) (lf 65427317907527) (lf 65427317907527)) (node (lf 3457291) (lf 1071965570347876420) (lf 3457291) (lf 3457291)) (lf 819750800632234030))) (node (node (node (lf 9961593105864873598986) (lf 8043591149838238384156) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 137451571470490) (lf 9002920913168100835342) (lf 137451571470490) (lf 137451571470490)) (node (lf 132506789159081) (lf 4563812388) (lf 132506789159081) (lf 132506789159081)) (lf 3195205)) (node (node (lf 50029725442059) (lf 1098953083653881864) (lf 50029725442059) (lf 50029725442059)) (node (lf 1459212463857246274) (lf 137447141064724) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 139104933028021) (lf 127550328700966) (lf 139104933028021) (lf 139104933028021)) (lf 3482023)) (node (node (lf 57727649128487) (lf 1098955282677137420) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523139655) (lf 82468875304982) (lf 44535523139655) (lf 44535523139655)) (node (lf 14020102025499227619436) (lf 134155988795496) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 837759151358033948)) (node (node (lf 33538661834789) (lf 1098956382188765198) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901705) (lf 1071941381091786778) (lf 8120901705) (lf 8120901705)) (node (lf 3293463) (lf 1071986461069115460) (lf 3293463) (lf 3293463)) (lf 981883685752750132))))) (node (node (node (node (node (lf 1204357) (lf 837769597188259894) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 82472901722126) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626341195859) (lf 84666959052826) (lf 67626341195859) (lf 67626341195859)) (node (lf 3490073) (lf 909835981883523142) (lf 3490073) (lf 3490073))) (node (node (lf 113260302041231) (lf 7822230227550390878248) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124061) (lf 1098956382189273102) (lf 4094124061) (lf 4094124061)) (node (lf 1117020815994978472) (lf 129749620244516) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162439)) (node (node (lf 50031738707979) (lf 693629113969360904) (lf 50031738707979) (lf 50031738707979)) (node (lf 1468220762757849154) (lf 671764) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9298276040563618382004) (lf 909835981346619430) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3342709)) (node (node (lf 57727112224777) (lf 84671790792716) (lf 57727112224777) (lf 57727112224777)) (node (lf 61029271330887) (lf 1107967979624366102) (lf 61029271330887) (lf 61029271330887)) (node (lf 16980599029) (lf 135255768875116) (lf 16980599029) (lf 16980599029)) (lf 954870333855924252))) (node (node (node (lf 110510650499205) (lf 1144016570873266234) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633258023) (lf 1044913185855143950) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072795) (lf 84666959151130) (lf 2072795) (lf 2072795)) (node (lf 3260709) (lf 9003083075740035301450) (lf 3260709) (lf 3260709))) (node (node (lf 10335994003) (lf 9395511308) (lf 10335994003) (lf 10335994003)) (node (lf 16980091053) (lf 891795194289242132) (lf 16980091053) (lf 16980091053)) (node (lf 62129722466349) (lf 1098987168514752548) (lf 62129722466349) (lf 62129722466349)) (lf 3490125)) (node (node (lf 10478020867438799962132) (lf 9127362568) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 99135754527527676485877768) (lf 127550328700948) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805995245751) (lf 1099009158747635750) (lf 135805995245751) (lf 135805995245751)) (lf 3342715)) (node (node (lf 130304007577741) (lf 9395552268) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465169) (lf 10067001366) (lf 5436465169) (lf 5436465169)) (node (lf 140204511707326) (lf 909835981346619442) (lf 140204511707326) (lf 140204511707326)) (lf 981891931754414110))) (node (node (node (lf 24740152582155) (lf 1135020366734786638) (lf 24740152582155) (lf 24740152582155)) (node (lf 3825639449) (lf 9530130446) (lf 3825639449) (lf 3825639449)) (node (lf 8523604047) (lf 8560199061995336056858) (lf 8523604047) (lf 8523604047)) (lf 3408175)) (node (node (lf 1252047979033116695) (lf 1056806) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292319) (lf 1062934181702746132) (lf 12819292319) (lf 12819292319)) (node (lf 132507191861423) (lf 1062977062656868388) (lf 132507191861423) (lf 132507191861423)) (lf 3440987)) (node (node (lf 105014031999119) (lf 9002920909869565952008) (lf 105014031999119) (lf 105014031999119)) (node (lf 58829979607051) (lf 1126010965704917012) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905708437688) (lf 15972810820) (lf 136905708437688) (lf 136905708437688)) (lf 774708755769425936)) (node (node (lf 104465417232526) (lf 76970377756684) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135043605) (lf 891795194289618966) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326211) (lf 134148203888690) (lf 3326211) (lf 3326211)) (lf 918828892922937388))) (node (node (node (lf 918828891648401540) (lf 1080983770423492698) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33539064487963) (lf 1044913185855406094) (lf 33539064487963) (lf 33539064487963)) (node (lf 66528037642281) (lf 409636) (lf 66528037642281) (lf 66528037642281)) (lf 3506491)) (node (node (lf 84628054144109948558278664) (lf 78074452492296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 565315) (lf 137447141048340) (lf 565315) (lf 565315)) (node (lf 16577896691) (lf 4563812390) (lf 16577896691) (lf 16577896691)) (lf 3178857)) (node (node (lf 1315079681179164706) (lf 693631310173995020) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 59928820162629) (lf 1126030756914511892) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204713140467) (lf 134153975529546) (lf 140204713140467) (lf 140204713140467)) (lf 954852741401444376)) (node (node (lf 11879686289) (lf 78067741655054) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 1098960780235784214) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 1126010965704917060) (lf 3211535) (lf 3211535)) (lf 981891932828155950)))) (node (node (node (node (lf 1597587) (lf 963877534855512118) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593222676) (lf 7453160223793056235534) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 67626072694811) (lf 1125984577425555482) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293467) (lf 1098987168514850886) (lf 3293467) (lf 3293467))) (node (node (lf 9346855575561) (lf 7527109346167288709164) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 9003056021156922195982) (lf 8389107765) (lf 8389107765)) (node (lf 8255299691) (lf 108856349327396) (lf 8255299691) (lf 8255299691)) (lf 3342663)) (node (node (lf 87421711769747) (lf 74771354386440) (lf 87421711769747) (lf 87421711769747)) (node (lf 117661570228418) (lf 16375513108) (lf 117661570228418) (lf 117661570228418)) (node (lf 2023543) (lf 1098987168514752550) (lf 2023543) (lf 2023543)) (lf 3309943)) (node (node (lf 128105521160329) (lf 8559982881516640485388) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405532717255) (lf 82467935797270) (lf 131405532717255) (lf 131405532717255)) (node (lf 1139548161054703804) (lf 137454926381166) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1134996726765027356))) (node (node (node (lf 756688309946753156) (lf 981894680869027912) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93696104730989123407757334) (lf 78068681326606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745053) (lf 1098962979258777626) (lf 1745053) (lf 1745053)) (node (lf 3211559) (lf 1099005860212703314) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 909805195020738574) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 1062931982679457812) (lf 4228341791) (lf 4228341791)) (node (lf 13429788191944845393964) (lf 1044946171204288548) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3162451)) (node (node (lf 10537361549) (lf 127552476479496) (lf 10537361549) (lf 10537361549)) (node (lf 127556839325832) (lf 909835981346619412) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117028513516011702) (lf 671794) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3441021)) (node (node (lf 129754184654988) (lf 76971317182476) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583965201) (lf 134150485868566) (lf 7583965201) (lf 7583965201)) (node (lf 1056889) (lf 1098987168514752562) (lf 1056889) (lf 1056889)) (lf 878300894658461736))) (node (node (node (lf 42334217674763) (lf 981901280086278228) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416639157) (lf 134149948997646) (lf 12416639157) (lf 12416639157)) (node (lf 194620672196642) (lf 1098962979259039770) (lf 194620672196642) (lf 194620672196642)) (lf 3195187)) (node (node (lf 118208171548823) (lf 13288611910) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325151) (lf 1125984577425457172) (lf 17114325151) (lf 17114325151)) (node (lf 131957436039342) (lf 1126034055449444388) (lf 131957436039342) (lf 131957436039342)) (lf 3375457)) (node (node (lf 104464276209806) (lf 1098953083654389768) (lf 104464276209806) (lf 104464276209806)) (node (lf 99740291233316286277107722) (lf 134148203888660) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 69827377979483) (lf 111063962566726) (lf 69827377979483) (lf 69827377979483)) (lf 954852740864573456)) (node (node (lf 3288719405) (lf 1098955282677383180) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587207) (lf 1062931982679834646) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 1071984262045827122) (lf 3514795) (lf 3514795)) (lf 963864889196724268))) (node (node (node (lf 43432789811215) (lf 1144034163059310682) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949019) (lf 8781541969884674048014) (lf 67623924949019) (lf 67623924949019)) (node (lf 1621361844068098088) (lf 671780) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408193)) (node (node (lf 101715094462601) (lf 74769340989448) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 111055640772628) (lf 1630403) (lf 1630403)) (node (lf 68727597867093) (lf 127550328553510) (lf 68727597867093) (lf 68727597867093)) (lf 3178861)) (node (node (lf 1324087979945549858) (lf 76969169551372) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12249124497688531337228) (lf 84672461881366) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140204578857179) (lf 15838576722) (lf 140204578857179) (lf 140204578857179)) (lf 1134996726496591896)) (node (node (lf 16174686353) (lf 78069889138702) (lf 16174686353) (lf 16174686353)) (node (lf 135254360244374) (lf 10335059994) (lf 135254360244374) (lf 135254360244374)) (node (lf 3490065) (lf 135247849734212) (lf 3490065) (lf 3490065)) (lf 837768497676632116)))) (node (node (node (node (lf 1122313) (lf 918836589504331834) (lf 1122313) (lf 1122313)) (node (lf 16376103093) (lf 84671925010446) (lf 16376103093) (lf 16376103093)) (node (lf 12765696389844702937114) (lf 111061009776666) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3473693) (lf 9224471024023693590598) (lf 3473693) (lf 3473693))) (node (node (lf 82209907429036952849072136) (lf 7822338320538517733428) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107381) (lf 9076861011850404134926) (lf 12685107381) (lf 12685107381)) (node (lf 1941613) (lf 129749620391972) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 981871590655615122) (lf 1062924286098178056) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 57729259987013) (lf 108856349179924) (lf 57729259987013) (lf 57729259987013)) (node (lf 1684415537923154006) (lf 1071967769371164710) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3424633)) (node (node (lf 127555698237576) (lf 9395535884) (lf 127555698237576) (lf 127555698237576)) (node (lf 130855776895174) (lf 1062931982679588886) (lf 130855776895174) (lf 130855776895174)) (node (lf 115457138711704186634616894) (lf 108856349327410) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 783715955963707422))) (node (node (node (lf 1006739467) (lf 981896879892283468) (lf 1006739467) (lf 1006739467)) (node (lf 135252279746710) (lf 1044913185855160334) (lf 135252279746710) (lf 135252279746710)) (node (lf 1135026967093543068) (lf 909811792090791962) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3424553) (lf 1099009158747635794) (lf 3424553) (lf 3424553))) (node (node (lf 1243039680132513813) (lf 1107963582316724238) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228243487) (lf 1125982378402168852) (lf 4228243487) (lf 4228243487)) (node (lf 1080994217999302828) (lf 1107996566926999588) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3293523)) (node (node (lf 17044242358287) (lf 135249057988616) (lf 17044242358287) (lf 17044242358287)) (node (lf 58829174317131) (lf 1098987168514752532) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528440393833) (lf 16375513138) (lf 66528440393833) (lf 66528440393833)) (lf 3359103)) (node (node (lf 61026184060967) (lf 111060070252556) (lf 61026184060967) (lf 61026184060967)) (node (lf 1522266157712302146) (lf 891795194289471510) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 3195139) (lf 1044946171204288562) (lf 3195139) (lf 3195139)) (lf 954855490918711336))) (node (node (node (lf 42334217805837) (lf 1135023667417153620) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 891790796242960398) (lf 12416622761) (lf 12416622761)) (node (lf 1990851) (lf 311332) (lf 1990851) (lf 1990851)) (lf 3326259)) (node (node (lf 118209782210711) (lf 1056850) (lf 118209782210711) (lf 118209782210711)) (node (lf 96718788214909369626001440) (lf 4563697684) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 111225898279995991998988336) (lf 13556596774) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3514795)) (node (node (lf 270361) (lf 9003083039456151584776) (lf 270361) (lf 270361)) (node (lf 113263389532354) (lf 1071984262045827092) (lf 113263389532354) (lf 113263389532354)) (node (lf 68727731871803) (lf 130855172161606) (lf 68727731871803) (lf 68727731871803)) (lf 981891930814890000)) (node (node (lf 3288702993) (lf 1044912086343778316) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003847) (lf 1125982378402545686) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293449) (lf 1099009158747635762) (lf 3293449) (lf 3293449)) (lf 1116987276527599660))) (node (node (node (lf 43433863536651) (lf 7822230214356251344912) (lf 43433863536651) (lf 43433863536651)) (node (lf 138001528610971) (lf 8560199055398266290190) (lf 138001528610971) (lf 138001528610971)) (node (lf 136904835899593) (lf 16375513124) (lf 136904835899593) (lf 136904835899593)) (lf 3522881)) (node (node (lf 32437673631771) (lf 1044909887320129544) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953868503918762827842) (lf 130849265991700) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1675407238955171892) (lf 135247849472038) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3285391)) (node (node (lf 31338833174565) (lf 1044912086343385100) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906480269) (lf 82467935780886) (lf 15906480269) (lf 15906480269)) (node (lf 1144052310303523002) (lf 16778215506) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 878297595318222876)) (node (node (lf 1378133375436873762) (lf 1044913185855012878) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5973385289) (lf 84667898560538) (lf 5973385289) (lf 5973385289)) (node (lf 3326229) (lf 1099005860212703300) (lf 3326229) (lf 3326229)) (lf 954870335466537012)))) (node (node (node (node (lf 1188989885655154697) (lf 981886984287633466) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 34638307680295) (lf 78068681310222) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003407790235) (lf 130852219371546) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522847) (lf 1107996566927065162) (lf 3522847) (lf 3522847))) (node (node (lf 96766755192972) (lf 8855419042361449857082) (lf 96766755192972) (lf 96766755192972)) (node (lf 12685058221) (lf 82465788182548) (lf 12685058221) (lf 12685058221)) (node (lf 68726792478765) (lf 137447141310500) (lf 68726792478765) (lf 68726792478765)) (lf 3293515)) (node (node (lf 15944730714125) (lf 74771354402824) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 129749620244500) (lf 44535120437257) (lf 44535120437257)) (node (lf 140204444672243) (lf 134148203888678) (lf 140204444672243) (lf 140204444672243)) (lf 3187075)) (node (node (lf 33538124849165) (lf 76971317166092) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071970524325265550) (lf 10066739222) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140204578889919) (lf 129749620391986) (lf 140204578889919) (lf 140204578889919)) (lf 878304192522305566))) (node (node (node (lf 5033287691) (lf 1144026466477916236) (lf 5033287691) (lf 5033287691)) (node (lf 3825655849) (lf 9529868302) (lf 3825655849) (lf 3825655849)) (node (lf 6376087583) (lf 1071941381092048922) (lf 6376087583) (lf 6376087583)) (lf 3457325)) (node (node (lf 47832447049751) (lf 10335821850) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 84665750994964) (lf 12819325103) (lf 12819325103)) (node (lf 13503521126143666798638) (lf 130849266352164) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3424599)) (node (node (lf 86441664369572614550765582) (lf 74772294172680) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 58829040082955) (lf 1062960569982205972) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905775554793) (lf 13556596804) (lf 136905775554793) (lf 136905775554793)) (lf 102265520676922)) (node (node (lf 11142328850567662002190) (lf 130851279847436) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 64327135158341) (lf 1062931982679687190) (lf 64327135158341) (lf 64327135158341)) (node (lf 3260675) (lf 1126010965704917042) (lf 3260675) (lf 3260675)) (lf 1134999476013858856))) (node (node (node (lf 112710479126669) (lf 1117010366271782998) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622825) (lf 1098956382189010958) (lf 16711622825) (lf 16711622825)) (node (lf 16443580645) (lf 5503238180) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 963870386419851410) (lf 5682227753418909384712) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548473) (lf 127550328438804) (lf 1548473) (lf 1548473)) (node (lf 132507057856689) (lf 15972810790) (lf 132507057856689) (lf 132507057856689)) (lf 3228003)) (node (node (lf 319523) (lf 639588117464072204) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 1071986461069115412) (lf 44535388921925) (lf 44535388921925)) (node (lf 67627146502203) (lf 13556662346) (lf 67627146502203) (lf 67627146502203)) (lf 878300893584719896)) (node (node (lf 11879702697) (lf 909804096046317580) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 9076689879462610255894) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 1107994367903711300) (lf 3178765) (lf 3178765)) (lf 918829992434565166))) (node (node (node (lf 96217938927759) (lf 7822320292945868685340) (lf 96217938927759) (lf 96217938927759)) (node (lf 137451705688218) (lf 9076707889463073259534) (lf 137451705688218) (lf 137451705688218)) (node (lf 136904835670185) (lf 108856349179940) (lf 136904835670185) (lf 136904835670185)) (lf 3227973)) (node (node (lf 50031738724379) (lf 1107960283042840584) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 409620) (lf 1630279) (lf 1630279)) (node (lf 136905641074869) (lf 129749620391974) (lf 136905641074869) (lf 136905641074869)) (lf 3506545)) (node (node (lf 57728185999399) (lf 1125976880844013580) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806791) (lf 1044917583901655062) (lf 61028331806791) (lf 61028331806791)) (node (lf 14020102025499227619388) (lf 135255500439656) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 900809546141335580)) (node (node (lf 33538661834773) (lf 1107963581577723918) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973286937) (lf 1098962979258662938) (lf 5973286937) (lf 5973286937)) (node (lf 3326231) (lf 1099008059235991620) (lf 3326231) (lf 3326231)) (lf 981891933230809140))))) (node (node (node (node (node (lf 1335429) (lf 918834390481076278) (lf 1335429) (lf 1335429)) (node (lf 33538661720085) (lf 675618012786769934) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905947) (lf 909811792090546202) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 9002920943954426413126) (lf 3522841) (lf 3522841))) (node (node (lf 113261375783055) (lf 8043618178033072422952) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107771) (lf 1107963581578231822) (lf 8389107771) (lf 8389107771)) (node (lf 7449976939) (lf 130849266090020) (lf 7449976939) (lf 7449976939)) (lf 3211591)) (node (node (lf 10404368998033204142090) (lf 8559982879317617229832) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 118211393167559) (lf 15570108436) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150688575524852891828) (lf 108857154650150) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3211639)) (node (node (lf 89464347826477860678582280) (lf 693631312992616460) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197523471) (lf 1125982378402283542) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980599021) (lf 137454792163436) (lf 16980599021) (lf 16980599021)) (lf 963859940924637212))) (node (node (node (lf 92919001325701) (lf 918844286085726280) (lf 92919001325701) (lf 92919001325701)) (node (lf 65424633258007) (lf 1071934784022020110) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794205) (lf 891797393312727066) (lf 1794205) (lf 1794205)) (node (lf 3309861) (lf 9224471026222716846154) (lf 3309861) (lf 3309861))) (node (node (lf 29139004497941) (lf 9396297740) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 909809593067159572) (lf 1564735) (lf 1564735)) (node (lf 68726792233005) (lf 1107994367903711268) (lf 68726792233005) (lf 68726792233005)) (lf 3539277)) (node (node (lf 10478020867438799962124) (lf 108860778528776) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 128106595147913) (lf 129749620391956) (lf 128106595147913) (lf 128106595147913)) (node (lf 140204310192311) (lf 557106) (lf 140204310192311) (lf 140204310192311)) (lf 3375485)) (node (node (lf 130304812884109) (lf 76970377658380) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 127553416003606) (lf 5436448841) (lf 5436448841)) (node (lf 140204243271870) (lf 108857154650162) (lf 140204243271870) (lf 140204243271870)) (lf 1134996726899245086))) (node (node (node (lf 42332338626571) (lf 963886879429279828) (lf 42332338626571) (lf 42332338626571)) (node (lf 8120639541) (lf 127552879132686) (lf 8120639541) (lf 8120639541)) (node (lf 8523603999) (lf 8707773014585280905242) (lf 8523603999) (lf 8523603999)) (lf 3457327)) (node (node (lf 87421443301523) (lf 557089) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325175) (lf 1071941381091704852) (lf 17114325175) (lf 17114325175)) (node (lf 140203773255855) (lf 1071984262045827108) (lf 140203773255855) (lf 140203773255855)) (lf 3490139)) (node (node (lf 855771350710796430) (lf 1044909887320637448) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99740291233317385855918146) (lf 127550328815636) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136905708339384) (lf 16375513156) (lf 136905708339384) (lf 136905708339384)) (lf 878297594512916496)) (node (node (lf 130854635831471) (lf 76971317280780) (lf 130854635831471) (lf 130854635831471)) (node (lf 12544308436063486623812) (lf 909809593067536406) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3350935) (lf 135247849734194) (lf 3350935) (lf 3350935)) (lf 927836092177694764))) (node (node (node (lf 918828892453707908) (lf 1117012565295038554) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 67624059232307) (lf 1062927584633323534) (lf 67624059232307) (lf 67624059232307)) (node (lf 62129453998121) (lf 557092) (lf 62129453998121) (lf 62129453998121)) (lf 3522875)) (node (node (lf 84628054252200188107210772) (lf 7453124191697502322696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 581699) (lf 311316) (lf 581699) (lf 581699)) (node (lf 16846332147) (lf 108856349179942) (lf 16846332147) (lf 16846332147)) (lf 3211625)) (node (node (lf 1315079681447600162) (lf 76968230027276) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 44535388872717) (lf 1108019656671526932) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204713140443) (lf 135253487173706) (lf 140204713140443) (lf 140204713140443)) (lf 954870333587488792)) (node (node (lf 16174686381) (lf 78067875872782) (lf 16174686381) (lf 16174686381)) (node (lf 16510542022) (lf 1107967979624742934) (lf 16510542022) (lf 16510542022)) (node (lf 3244303) (lf 127550328815684) (lf 3244303) (lf 3244303)) (lf 1080971124630487086)))) (node (node (node (node (lf 106663500726404) (lf 981884785264377910) (lf 106663500726404) (lf 106663500726404)) (node (lf 12617973941) (lf 675618014934253582) (lf 12617973941) (lf 12617973941)) (node (lf 67626072629275) (lf 10335174682) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375389) (lf 1107994367903809606) (lf 3375389) (lf 3375389))) (node (node (lf 82208726765350394861289480) (lf 7822239241346715402292) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094009373) (lf 9076842997451894620174) (lf 4094009373) (lf 4094009373)) (node (lf 7449960523) (lf 111055641018404) (lf 7449960523) (lf 7449960523)) (lf 3424585)) (node (node (lf 102815008792731) (lf 909801896485879816) (lf 102815008792731) (lf 102815008792731)) (node (lf 1646665) (lf 16509747220) (lf 1646665) (lf 1646665)) (node (lf 69827109511223) (lf 1107994367903711270) (lf 69827109511223) (lf 69827109511223)) (lf 3342711)) (node (node (lf 101166882300040) (lf 8707556834106585333772) (lf 101166882300040) (lf 101166882300040)) (node (lf 113813078204559) (lf 891795194289373206) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089087) (lf 135256305746036) (lf 2089087) (lf 2089087)) (lf 1144003926019784732))) (node (node (node (lf 900803498022609028) (lf 954875282128011340) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 135802102669463) (lf 78069889286158) (lf 135802102669463) (lf 135802102669463)) (node (lf 2072781) (lf 1107970178647736346) (lf 2072781) (lf 2072781)) (node (lf 3260711) (lf 1108013059601662034) (lf 3260711) (lf 3260711))) (node (node (lf 1243022086335823893) (lf 909805198712061966) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341883) (lf 1071939182068416532) (lf 8523341883) (lf 8523341883)) (node (lf 132507057823949) (lf 1062960569982205988) (lf 132507057823949) (lf 132507057823949)) (lf 3195219)) (node (node (lf 12684861595) (lf 129751499767816) (lf 12684861595) (lf 12684861595)) (node (lf 15570903176) (lf 108857154650132) (lf 15570903176) (lf 15570903176)) (node (lf 1144050661371592886) (lf 15570108466) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3473789)) (node (node (lf 129754989961356) (lf 9395650572) (lf 129754989961356) (lf 129754989961356)) (node (lf 50033618231379) (lf 135249997512726) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056881) (lf 1107994367903711282) (lf 1056881) (lf 1056881)) (lf 837761900606865448))) (node (node (node (lf 24740957921293) (lf 1080980471888609364) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 135249460641806) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 8707908122574102265882) (lf 1990885) (lf 1990885)) (lf 3227955)) (node (node (lf 118209782161559) (lf 13556596769) (lf 118209782161559) (lf 118209782161559)) (node (lf 516153) (lf 2550431764) (lf 516153) (lf 516153)) (node (lf 139654017433774) (lf 409638) (lf 139654017433774) (lf 139654017433774)) (lf 3408225)) (node (node (lf 104464276177038) (lf 1125974681821265928) (lf 104464276177038) (lf 104464276177038)) (node (lf 99740291233317385788735498) (lf 135247849734164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69827377979451) (lf 13288226886) (lf 69827377979451) (lf 69827377979451)) (lf 954870333050617872)) (node (node (lf 3288719401) (lf 1125976880844259340) (lf 3288719401) (lf 3288719401)) (node (lf 65426915254343) (lf 1071939182068793366) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 1099005860212703282) (lf 3547567) (lf 3547567)) (lf 981879287706239020))) (node (node (node (lf 43433863553039) (lf 1135039058432458864) (lf 43433863553039) (lf 43433863553039)) (node (lf 11585104751533025091634) (lf 9002902898769591320590) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1621357445551554600) (lf 15570108452) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3440961)) (node (node (lf 12349284502) (lf 9126969352) (lf 12349284502) (lf 12349284502)) (node (lf 1663171) (lf 5503238164) (lf 1663171) (lf 1663171)) (node (lf 68727597867061) (lf 129749620244518) (lf 68727597867061) (lf 68727597867061)) (lf 3244397)) (node (node (lf 1324087980348203042) (lf 76970377510924) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 15906480331) (lf 693636810550755350) (lf 15906480331) (lf 15906480331)) (node (lf 1144052860663513306) (lf 15972810834) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 756694358065217564)) (node (node (lf 32439284441139) (lf 891790796242714638) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 84665751076890) (lf 5973401685) (lf 5973401685)) (node (lf 3178773) (lf 137447141425220) (lf 3178773) (lf 3178773)) (lf 900818892459933748)))) (node (node (node (node (lf 22541666230281) (lf 954865386523361338) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 693632412504244238) (lf 1499191) (lf 1499191)) (node (lf 16846119115) (lf 10335436826) (lf 16846119115) (lf 16846119115)) (node (lf 3490077) (lf 1044946171204354122) (lf 3490077) (lf 3490077))) (node (node (lf 79724190736521) (lf 8043735278220454035508) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 9003083042754686468110) (lf 12685107373) (lf 12685107373)) (node (lf 62129722712141) (lf 130849266237476) (lf 62129722712141) (lf 62129722712141)) (lf 3195211)) (node (node (lf 981886983818403986) (lf 1071931485487136776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 40136939708425) (lf 111055640870932) (lf 40136939708425) (lf 40136939708425)) (node (lf 1684415537923153974) (lf 1098989367538040870) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3449251)) (node (node (lf 1417261) (lf 76969169682444) (lf 1417261) (lf 1417261)) (node (lf 113813011087502) (lf 1071939182068547606) (lf 113813011087502) (lf 113813011087502)) (node (lf 115457138711704186097745982) (lf 111055641018418) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 878300893987373086))) (node (node (node (lf 1812045835) (lf 1080976071694614604) (lf 1812045835) (lf 1812045835)) (node (lf 135252682399894) (lf 1062927584633077774) (lf 135252682399894) (lf 135252682399894)) (node (lf 6376087639) (lf 84667898822682) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 1108019656671526994) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 270356) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 84664811470868) (lf 8523341871) (lf 8523341871)) (node (lf 1135037413527748780) (lf 1126010965704917028) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342675)) (node (node (lf 86440483642843358226989070) (lf 137448081276936) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 43435877294091) (lf 1107994367903711252) (lf 43435877294091) (lf 43435877294091)) (node (lf 113643749955258445950812216) (lf 16509747250) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3383707)) (node (node (lf 61027123585063) (lf 9395912716) (lf 61027123585063) (lf 61027123585063)) (node (lf 1522266157846519874) (lf 909809593067388950) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3219847) (lf 1062960569982206002) (lf 3219847) (lf 3219847)) (lf 954870334661230632))) (node (node (node (lf 9887797121271134789642) (lf 1144030866671910996) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12416622745) (lf 909805195020877838) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 4563714084) (lf 1990819) (lf 1990819)) (lf 3391797)) (node (node (lf 819742003801809042) (lf 16778215457) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564861) (lf 108856349065236) (lf 1564861) (lf 1564861)) (node (lf 111225898279995991730552880) (lf 671782) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539297)) (node (node (lf 270353) (lf 639588115316588556) (lf 270353) (lf 270353)) (node (lf 119860459299010) (lf 1099005860212703252) (lf 119860459299010) (lf 119860459299010)) (node (lf 69827243630683) (lf 134153707094086) (lf 69827243630683) (lf 69827243630683)) (lf 734172511369134104)) (node (node (lf 7583703085) (lf 1107962482066489356) (lf 7583703085) (lf 7583703085)) (node (lf 47834326425623) (lf 7453376400973216923670) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 1126030756914511922) (lf 3326217) (lf 3326217)) (lf 1135001675037114412))) (node (node (node (lf 43433863667727) (lf 6641539521041959993372) (lf 43433863667727) (lf 43433863667727)) (node (lf 104466222637210) (lf 8707773007988211138574) (lf 104466222637210) (lf 104466222637210)) (node (lf 136905372803273) (lf 16509747236) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 50029859676187) (lf 1062924286098046984) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459208065542299714) (lf 134148203528212) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 139104933028069) (lf 111055641018406) (lf 139104933028069) (lf 139104933028069)) (lf 3342703)) (node (node (lf 22542605918217) (lf 1062926485121302540) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756131049612) (lf 891795194289356822) (lf 129756131049612) (lf 129756131049612)) (node (lf 2072701) (lf 129757942218856) (lf 2072701) (lf 2072701)) (lf 810737553593761820)) (node (node (lf 1482805) (lf 1062927584632930318) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 1044919782924910618) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 1108013059601662020) (lf 3211543) (lf 3211543)) (lf 963869287243235380)))) (node (node (node (node (lf 1188989886728896521) (lf 981891933633462330) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 34638307680279) (lf 78069889269774) (lf 34638307680279) (lf 34638307680279)) (node (lf 137453651968154) (lf 134150754304026) (lf 137453651968154) (lf 137453651968154)) (node (lf 3178789) (lf 8781695125257353756746) (lf 3178789) (lf 3178789))) (node (node (lf 96766755192968) (lf 9298113886230101524552) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685058205) (lf 10066509844) (lf 12685058205) (lf 12685058205)) (node (lf 59930564993069) (lf 909835981346619428) (lf 59930564993069) (lf 59930564993069)) (lf 3342667)) (node (node (lf 33537051025429) (lf 909801896485896200) (lf 33537051025429) (lf 33537051025429)) (node (lf 48933166948361) (lf 134148203626516) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905775538359) (lf 135247849734182) (lf 136905775538359) (lf 136905775538359)) (lf 3219847)) (node (node (lf 59927477723173) (lf 1044912086343516172) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465229) (lf 10066886678) (lf 5436465229) (lf 5436465229)) (node (lf 140204578824383) (lf 130849266237490) (lf 140204578824383) (lf 140204578824383)) (lf 918823944785068062))) (node (node (node (lf 5033385995) (lf 954876383787122766) (lf 5033385995) (lf 5033385995)) (node (lf 3825655833) (lf 9530015758) (lf 3825655833) (lf 3825655833)) (node (lf 6376054863) (lf 1098962979258925082) (lf 6376054863) (lf 6376054863)) (lf 3506477)) (node (node (lf 1252030385236410391) (lf 1056804) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325087) (lf 84666958954516) (lf 12819325087) (lf 12819325087)) (node (lf 13503584176538449985582) (lf 134148203888676) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539287)) (node (node (lf 87421577519247) (lf 1044909887320522760) (lf 87421577519247) (lf 87421577519247)) (node (lf 58829979639883) (lf 1071967769371164692) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905775554745) (lf 671812) (lf 136905775554745) (lf 136905775554745)) (lf 734170311808974864)) (node (node (lf 91277957943850287122137102) (lf 134149814779916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 1098960780235522070) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 127550328815666) (lf 3285391) (lf 3285391)) (lf 810742501865848876))) (node (node (node (lf 112711552966797) (lf 1135024764781297750) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622809) (lf 1107963581577969678) (lf 16711622809) (lf 16711622809)) (node (lf 16443613413) (lf 130849265991716) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 1253401) (lf 76974940848136) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 129749620129812) (lf 1548465) (lf 1548465)) (node (lf 132507124990184) (lf 16375513126) (lf 132507124990184) (lf 132507124990184)) (lf 3260771)) (node (node (lf 417827) (lf 639588118403596300) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 1099008059235991572) (lf 59928551710789) (lf 59928551710789)) (node (lf 13946306041455445884986) (lf 127556905664586) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 837759151089598488)) (node (node (lf 11879702673) (lf 1044912086343893004) (lf 11879702673) (lf 11879702673)) (node (lf 103366625961301253300994070) (lf 9224263832052555104278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3244301) (lf 111056177938500) (lf 3244301) (lf 3244301)) (lf 927848737299611694))) (node (node (node (lf 113810124972175) (lf 6862999530218191224862) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548349) (lf 1044913185855520782) (lf 1548349) (lf 1548349)) (node (lf 1117024664621449416) (lf 111055640870948) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260741)) (node (node (lf 32437673615371) (lf 82472499068936) (lf 32437673615371) (lf 32437673615371)) (node (lf 47834058006599) (lf 557076) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104664330421) (lf 130849266237478) (lf 139104664330421) (lf 139104664330421)) (lf 3178869)) (node (node (lf 57727112241161) (lf 82472767504396) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 1062931982679572502) (lf 61028197556295) (lf 61028197556295)) (node (lf 14020102025499227553852) (lf 137454523727976) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 918823944650850332)) (node (node (lf 29140480991253) (lf 1125977980355641358) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 1107970178647621658) (lf 8120901657) (lf 8120901657)) (node (lf 3375385) (lf 1108015258624950340) (lf 3375385) (lf 3375385)) (lf 1080962877555081268))))))
set_option maxRecDepth 524288 in
private def p32394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ca2f0c6cb0bc1175636585d489271bec24945c58df61712355c6fb0d551a8e37d86a28c8f1bec323463d8df618f235ec7170d791ae638b86b88d1f1c5c347465b8e2e196a361c72b0d851a8639586a08cbf1cac32f40418e6e0102360c7370d811b8637a87008c171bd430545f18dea17c2369c7090ddd177e38485de8da31c7c37345d38e3e174a367c71d0dfd1b3638e86e489271bac249444d8dc21132224c6d3089119ce36884488ce31b3c22445db8d9a112216ac67305a9176633882d48083176402045c58bb60102001c5c500050ece17583b2876f0bac1db413982a204e209dc151027504de0a88136812b055c04a4e6f82be39ba0f9c15f03e505b60ae816c82d705740b5430585ce0c1209ec15102793a7e2468e9e8cdf055c781463582b63b4a1aac2ef06a90c2e176830a86130bb4184435985de0d621a9c2ef06a50d5e1778356830f061c16a866f0e2e18d236bc5770ae519d616a84490dae19d2335c66b05a93c8e16a86770ce93c8609f80849e3f0e4c1864f1d812e0192741c15d1d053c6e24884891ac13a7e2438d8683970b9c1ea8e9e8393072416d81ca9e3300fc736c35f1cd918ce17386328c871cdc3214f179c8e1882319c15d0c653a260af8e889d3f102474f4721891a16443904f1580223b8276ac15b1da91c2e37a870a82cf056c0b347238dea1c8a0fac15f03e90c0617383009dab059c30fc44d1daa187a773c15b1dcd3c4e2438e769d4b00fc2de4e9585ce3a9471e46f38e121bca722ce3f0cf51b6e36d8e948e43158c72287209ccf057c73346df876e122436f416f85ce05740b74ee982be3ba2788c0a3027e0372727c2e71c9d3c3e36f83b69e1b18b40b64e59827e0222371c6e308991b7636e8e589d5b05747564e49889a3924180469382a602a412480ea8c0f03ac19286930c0d3c2e0f2809c89af16bc26b4f09819a053a783c2930afd3c1630c85fe9ddf11dc23c803086db0bc41d3836c86470fd41788322962b08041058b148c6718cc0b646938cee1a4a37ec0a91ddd17b637e86d50bd93c0e0ec83ad01253c060cb80669dff139477ec45d08b13bc67788ef90b013bee1498581024a3be639886178daa185a77bc4e508b10bce172815b05e51876176838f06b1173e2e7861c9deb117c25943f787ee054c12580a901d6184409246378df618da777c1551ddd3bce16a80e90cde180e38b86029d8f19bc16a46a58d4a0b5232cc7370cb11c660a980f7087a3b1c09346058e321b543024ef1852604a22f5c44901261b4c2e5c5cb0bd5186639b86189ddf03ac30881289ddb146c775c64d0e0f1c7c3834ee984da399a773c2fb1dba0592388c65d0e213b96724844c9c8319e417d46d98db21132348c44d1c820d2a308c6110e561802285c6fb0d211416285844f0a093b8e008800e9dc3028c0074edf9cb61a12394c72b0e510bce17986830c52059a76ec6270d031b2c3404edb8b9e181a76cceb10e253b5e17b8679889a19e476ac71d0db11ace174803d06951a1e1db85bd80061acc37a85bc8ba31c742e8416f8c5a05ba319c6330d0e0c0a769c20b02cd3b4616a85390b9219ba186c2ed06193b3e22485950e6a1b32766c4e708b13b2e1a883968cdb19b416a44bd89a612f2764c2ed001d1c5627485288daf173c36b45c98b921c52763c4490c221cac36741238b9a048a352c66d0c771cac31d463f8c7e1b5435247358e6e1cd22fbc71f0bed3b16661840b196d195e39586569d87042c35886098e121822760c26d135d1a5e34b85f69d7f13a422c4ebd853a084275dc45b08b1173630b82d50b9a19ca75cc48b16111a5e38f86969d6f1a6435845e78e12179a75ac59b0a61197639b865c8b3316a422285989d6716a42cc4eb18e56184237cc2d50df21bec3384eaf8e121c8235dc4490d821cdc36646b58e6e1aea354c7370d51170e35a84f50b861c0a376c71d0dd93ab6316816a9d571b6c2264ea98c5e17e637a85f88d171b2c3454ea79ce618aa2e3c5c70c653a9631983050d0f171c34645b78b6e0b9c34383049cff0bac74f45e58e3e1792328c15d1cfe05ba2dfc6510b7e3a8e2de80029d430bac1ea8e9f860a0edc74ec6870e3e1aba34cc7090d313a6e01b8e9985f616ce33c85b30b6316c40014e978cf21c743254e7982ba39e274ac487089918a62e38628876b0bac1da4e939cb61ab2729c0031ca6059a2f7c71d0bdd3a160ae8e849d2308941ea8e889d1f1b2c35a46df8dbe1132746c44d076a1b7e36f8e8b8dea1aca316c44d0c5a1c7c36d4e8985d60edc0fa8e878d6a1b2c3294e85837205ba741c17902d93a060ae82251ccf113473381f49cff18b42db864d03e939f608e80b49cf738fc3264e79844a07d273bc6df089939d63258e738e3a187a738ce6f1cce1132737c20103e5177638e85dc9cdb0ba424585ba9c83390434c4e6b840639a622681f31ccf1b7c732c6f50ca1398e04b80869cbf397c1a7469d8d961a72730c2e906be0d322ddc34d0d3216ec2dcc5b90005397e72286989cbb1a5472dc71d0cf13966174844c9caf05bc725ce4b0c59395622686e10b83170c2e080029ca7187c38e85b09ca3047402b4e4f860a39363438e4b8b6e16d62da80029c931b6c723c71f0d0d39162dd8e438dba1132720c7090db938fe38f862c9c7b05740b741f182be07c21d8c2eb0761) (ReplayFast.packedGroup 6 0x17d435b4307860e0e5a847d08b05f542361ad82faa1173a4c1da508987ae39fa843c31508de0c0434586e8a10b031418285fd0d19420e2cd8528a103001472385d31c7e0c0c010816d079641fe06f821701b541f6248840f069d41ee1748e5ea0f338fc72383030a2205b27f1c15d04463f8a1f9c0a707e6039a83bc055094e41d60938ef90afd41ce06580ee8a4f0b1c29385a2a0e3097c078506f87ca0c3213ec4d90999027e033806303ca027a13dc4d90969085613d82d704f9084e10a82dd042541b6200837906b141ae3148164a0d30d6c833c37906a941960dc8650a0c700d42e0506185f6417e3408702a0bb13d41da905b9d1e1c0a82cc1671e760ed282bc2f920ab3b740b2505386f20c02828c2e51ca9406620090189d9f111c15c8ecea09f0ae42cb504d877a1c22821d04305f5412e1768458a0933aac3688f7ca08f1cd42cb5045812e00ba337c33b1ca9172e093866f0b961852821c15b0cf13c360ae8f0ca08305fc0b5503f85d23a3281ec35f1df60d3281dc22303e140e617286e29e3b004478e44ef82b613ba30fce7302c913be277861f02c940de20583b4a06b1a64819c03f069d40c62e48672a05f0c3c17c502d877a0be2815ce77205339940f850278d020be2812c2eb076a1ab47458e5b1cee127c17d446788ce058a7c9cf9305f1408e71e813303620222810c3d91e1d407e7398166a03b0ee417c4ef1844e3bc280dc48703723ab280cc3cb076d405e0bc816aa02b082c0b24fe99fd207ca753c17902c63a9c0b5501385d216ea808c45f08b1403e0ad8ff0a01b3d5c182500b9dba059a804c68b0601401e0b8819702c540161ad82f6a007189c0b150018ca607d22b1c7230ac53ffe2468e549ffb06e40b54ffb807617027fcce8f0d020ef47f98ff79f360be27fac48d0dc53fce1de83b08dbb123c0ae803906c21b727f8c67905f1009601280a09fdf057c2264fed88120eda7f5c2231ccd3fa674383b49fcf058c7f2c6211c7e05b27f1ce4b02d93eae71f8faa9fc3007c18085d70d193f7e1b983549fbb0f5c7944fdb862a3f5a7eccedf06013f5e1808fd59f0e1a1276bc3151dad3f4e12985469fa30b240a64fcf83be02827e6c5330a313f2e74783b69f930f541824fc781fa015a7e2c22502d93f0e115816c9f8319a43324fbf844e07d27decea30c16041a7cac2e91f293eee1af8f288a6b14d42384fb989ce13fc2b94fb7877a13d27dac22503e13ece0b8816a9f630d8c1af89a69f5f1c2c3174fad89a211ba7d5c21702d93ea65dd831517653dd61ec8f749f4f0f541814fa58d320d327a0cf410dd53e8e1e5830c9f430ba42d98f469f3f10041da4f9d87663e6e18783cb06153e6629985009f2f0f2c1824f958b723e0c34c871e9d2f3a5c0f94f8f80ca3e3c0314f939dba058a11bc80b046b08dc16c82349f230c5417b43cf86260f3c1814f8f854606aa7c6c10300f53e2e1138e668e3f0c3c38f4a07845608945034f89831a15127c3ce5b05ed3cc61d986b10d5a1a6472d834b1e620bd27c2c30f06113e0e2d982f69f0307dc0f846dd86961a6436e4f7f9d6e0ed27bec4d308dd3dee09681149ef30f041d94efd89ce3bf279ec40b1e793dde1138f609eeb08ac06245e38bc61a0a781c30d06160de41878f029ee705dc0b14ee59dca0dfc1824f71845638f27b7c5f701893db630d82d49ed7186c33246ab8d5611227b4cee506051a46174835f0d213d9e20083b69ecb3a2c3754f638402059a7b0c20103e13d7e28c846902d93d7618a83029eb7025c0184f598a6a13ca38ec71d08993d5e74e83b29eab17047a9c65303e1142e09f808284eb09cc13a43258892142c1924f51840607c213ac27505c51c4e38987290af93d3e1c08e4e9e9b07dc0f9471f8e3e0c227a5c3bd07822b527a4cc99077e2b8a7a3c35f077e0bea7a2c18502c53d0e1a78f4187960de41864f3f88160c24185837907963cf61a78eb70dd53cee74786269e7307fc7924f378782080c79ac3b31e673a1c0f84f31861e0de41844f2f89ce16142b94f2d836213442664f2b95ba3ca61df87089e4f0804792c1f11e0f39d40b34f0386963bee72e82f69de33aac769c7070a313a461de83b29cd715dc26884a88c8f191c2ec473785d6000a395c35f05f51c7e1bc834a8e3b3a3c1d947179d6e0d32384c3b30e033a4c17d46ff86c60d2a37ec34b1cba0bd237dc1f50caa1a7a37ac35f05ed1bbe2c785148dd7102c1db460787020c121fec3fd0c0d048e0a981228dcf057c73546e582a63bc236ac15d1d211b2e1fc86fc8d8f054c77d469387f21a4a191c3a7064519de2d58f0685f70b9417d453b8b5a14ea29cc5ad0a71049e0a98126824b054c092412982a604a22cac5a90b29165e2d48596811f055c047409182ae024217ac2e505e90be617282f885ef0b9417b45378b5a14da0b1c15b02c50c0e173830282cb056c0b2409382ae024a075c15501d503960aa80e481cf055407340e982aa03a22bec5ab0af916062d585808af716ac2bd457f8b5615fa1a5c2e906950d36174834c86930ba41a4434785d20d1a1a7c2e9069d13562d784d48ccf19dc33346498cee1922320c6770c8119a636a86c68c371b5430d40038cd2000a32ac6690ca917f633485fc8beb19a42fa45e38cd2178a2ebc6690bad1836365860c8bf71b2c2fd45f38d96)) (q (ReplayFast.packedGroup 6 0x28ac7d58a42a05f1a048174faba3c2291c0bc815b05ca19bc24891b114a20bec75a8fab0cf519be0ad82e50de619bc74651e182b60b941e583b30d5a396c17d91b10e39477e1e5871ca3bb1ab472d91b105f5476e89c8a1b237247664f483c51499475e193830a8b77102c01f85baa3ab0bec19d83b4a077080481d48e7861e0c9c82b817711cd474e1058e730d9e18d42538fb6a3a300fc2d851cf82f208040b24e45862a405c72282f8a39b122c1af86f2a397122c4fb51c9844640aa8e3c201238b46fc8e1911785f61a0c33f86290dc2445c0b351c3893e126c0b391c1a35a13d28dfc15b05ca39dc37186f30dc218a427a84a702cd46f683b86e2a377082c4f451b982b6290c8d58a48a36f124452851b587ae3da28d9c345216546c619c833d224546be24f849b02ce3edc8d6c6e10c4946ae17291a9891639061af8e40a34f06c480b51a5881212447465139a27229128d1c179062a415a8d0c3cb042e14cc2965185878a279a89cd139232e10048bb83b50d5a396c17d835b230a0d528c4d0a122fd44e68c491772271467e10b8eb4a273465c2008a1b147a45cc1da83cb0d6e3ad432a8217227207c28c4d1772142286c8c4835706aa10041bc917f076a461c357845b1c8e0c048cec315148d466e2008681233342341ab519786e20d5a8cac31702ee415a8c9c26d081a3a228c8c2012319463e1eb9172a31b09b42068fe8a317108c1ac518986b60dcc379918794a212245245185871a29028c1c35506b20d6c200908ea2df0d548b78358a3031adc864517f9d1a1bcc8bec40106b60d5a8bdc3c504160b9473b86e30de617c4314835b22f302d431a811b1e0145de1de83bf13f545d61de917387661abc3568e471cb645c617d9069060945be200835b216518e60e68638a057057c81544bd890e12f2778c15f1de11c76175871c9f070b947c14f3f807e3cfa779c1551de53b460aa8ed08d0f057c3434f4f807a3d3a738c15b1ce13b3e0a88ecea093121c824469189161a421fec15507f945360ea914ca297055c8a5503182aa40c28b6c15f223d45ae0ad8f12a2d30b942dc511b82b61702372c2930dc93b9e1728ee681270764049507785ce446a1f9c24507e5411614890768d8f004482245398b561b1a0cac3ff0a71064e0ca82e10325459e1ff8536a0e70944839507d807e41f275ac4e91d69420e274908281ab0b1406a5165859a168a0a7c2cd029d458e12f8548a2c3097c0775079862a41e42384f579f4e0f547ab515f86420be28aec15d05ca0c540b686311c7e1a2c3408eab06020cd417a515b84b603ba8acc4d90901455e0b29139840207fc4fd4e95870e06e474a4093875a024c2f69138a2ab0f047464639837a18e40d15153858607128a8c2e105be083a32cc0e9045a19642ff4539849614e28a7c0690735453602981a2a2970a0c0ea8f22a2930f941854ef387fe092c77951478e621602350c6710d420daa8a2ce7b02d9450e73e85ef0b6121ee07a887a8b8708042e183b28acb116c26c8ebb227a159425851418cce1cca89fc37920f544f626c84caa2770e441ac513983b213522c8c5910a3544de1b98356a26b117429e847ea267117429e84809d6f3adc1a6513187aa4032768c24b07fe3b42827c48b1ca9111e223904e8e271c4c29d512f8ce61af41f050318b5a092c1ff90310a7144b688d868d060144ae05682faa253108c797512786120c34892c30f079643127a4cf4b1e91448e2de83b4a24305540a883d701813ef60a981511f793da617383151ed1035606a814aa23f00ec001511d8d6e0eda88dc15d00053cf601f8f3c9cbf123c01e8e5ea233056c31a820b089a445e24e84f4a22b0a74107511389ca4042888c2a503b606a2887d0d9081a3b0a886c4e70b0615ca885cea30be23994884c0b5220f03f40f94e5f85d20e0c72f51058d3e0d3a881c1ad0f8944061df90ff85f219fc74590f8a1fb0ef47ac50fb85ee0cd418050f9877e0ed287bc4870db1410e2f886248de70b9482144bd9c861bcc25e4e8d85d63a327b5c2ad04e23dac09d50f584c63fa22dbc5b70d5d43ce0d08162a1e30c1474e83b0a0b307fc82c50ef8b361322876c26303e53fce1de90c31fe543ae1eb82231e6d43a62468e76a1cf0c3c0b884849e0f3c1c0f950e583fe07ca871c53d0a050ae622382b902754386149857ca1bf117429e8484a04f409c32950dd8b7e07d2055ce5b1ce60be40558164a1b70b942e050d9881a0eda0d7c327061106b60d682df035d135e0ec83ad09ad435e17682ef09820e5286ac45508a2140428382a104aa0b8a869c2ed0651434617683e6a19f0bb41778396a19b0d7433950cb82b605943138e730d02170436c833d05ed14de1258536a19310341da50c78a9214aa862c3b321873a4c17c50c1871e0d5285fc39106a942f62e8801ea1770f5c1d950b9859a053285bc3171fad42d61b48fdaa1670ef484750b1899e078427150af8bea02d282dc3b520b63d62856c32105ed42ae046801ea153427400f4da99b520c5c6cd50a7878a2bf2852c6850d9a3df2331c3e501b518f631e8662a1470a7c03350a182b6057c632509f8532018284ec5d70d05426e2048fd2a1330c5417c4fd3869e3ade75b83b68a3f094c7e985490a3e404284bc2c501aa053a31cc6430c7142560f1829705c5424e1e282f8a123) (ReplayFast.packedGroup 6 0x14d224ccf45093211ba916c3171dbf0ef476f522b862e48a61df8edea2b7025c002915aa44f0c5c1805225877a448a911c03f20f5392618c8e48a247102c01f9122a443102c01f83c12245487e0d591eaa43b122c79e515b8d8e456c018521b81de00b290cc4871ad9485e1e28cd7232a24aa90ac31707b5484e2138062a42310342468e8ca41f0efc580509d890e3552255c18501c20c848af909d0041119e23384aaa41b117c22e90b18b3642c4877520b87ae0c12878c3d721e139fe175815b07ae0c1473f8e470db62d4a904c19701160192903c37308c148161e0835708020ed435685ef1ce645e6002820b22f1480e1de83bf166922c61eb88b0a40303ec05a45b787ae16dc85d5199877a0efc58650f1860a43c434284011cb646628ffc3c508c20c547ef91fd86f20f6a2d9c5b322bd466e226919b1d1947ce1df91829f4b0d6c84745bd8b7a42ea33ecfa50cf93df626983151efa421c37483790d0247cc1aa51fb877e0c5476fc2f91dbe47da8fcc3151ce6396c36681631f22129423751f787ae0c0a8fac6210c4e22b672388ac9cff39fc18284010d0a0d5c72d91f386b63e428f8c1e5035547be02181b5147d47b61df918e80bb0174213835689ef13dc2b851eb80c210c403251e9807e28528f3c6811d1e3e767ce82f8a3cb122436c4679891619e28f1c35f1f29417e82f84f2a3c300141938032a3bf0a740d54ee5891e3b928eec32123b946de8db8a42a3bb061482b51db891219e28e9d0bb062e430a8e5ca43091629228e1c5790ac146fe18a82e51fe146ee78b8300a35f113c5375117a37e46bc88b4e879d0e0eca805c31720ad224e80582fa91030b94787487f807e0b944738e550d1a1a0c87d487b8d1a0c0a43cc2bb05c521de43c887b10ee03f4440487b820621ea43cc879112603dc43f40bb83e202ec05951b98b3615ba8d6c68305f116fe2df81f28a3f14c428f8528a33b018c1518064a313121c2264a5da37627ec0ff8a5ca2af05948ab91bb14b945ce34182faa2e30594814d0290c491c6e15c85cf0e35457608d8066834b069c0d282e2a04f409c73750cb8dc213ca81fc3151fb3422c17c4fab8d5a3d9e7398e5b0d9e0594541c2f908d213ca540d0f9062a430a53ec1f114f3194c53bc6811d1e29d617d917d076929be2cd852a94db102c1a64a3184020ecc2e186ad1ce6396c0b384a705f5289e72d91d305f5288685089ef85ca122c33c8f46879f0b94226868113de45520dad1d90369081618b82f8836b0f3c515815d036a28845138a83150a29cc2478204944f289c5184a3b85f228de18791df0615289e5258a2702ba0b94226871d0d023fda518ca31144e19bc5214a3587aa1c72518c15d14f22a5c53691ab1522116c54591a30402296a513c48f148528860ae82e5144e288c510848f115311343718681207e0bec19d87368413189c0b241b59456286c0da8a44840b0b9473b844d0dc61b84340862905f228c48df84f302ca2a04234845b14fd06d6526815d079e45fc52584871492116c89b8401076a1abc3568e3f1ce6291c45588a902f2405c0b2816d02c606d4158820504121a940d14a31841627ca4f7c401233123a6210842906ad0f3e8ec83ce8a6b239c35b86ea879f3eac50d89ef079e14d452048e7807e000a29aca3b149e28c452683cb11ce4734474845b06160c3c17c867b0da2291c0bc853493e3102c87c48e985ca11848eb88e9061627dc0bb830f0416432a473c30b13e20c3c105905711ce05e453a4a31879628e4518830b061e0be433f86e123b63d6451a845b239a28da51dca6f14fa293451d8a73239a2a0422d8a7f02f227cc1059015235a3d6251dc15b0e3a28ec22d83b30d5a1b3c4578a7513e2082c87e4a3b82b61c7451d8fd914ed29f651c8a3114660ecc3568e5b0d9e1cac51b845b146a476c87e4a6f94fa2a1c0ad88af0e3927be1e78f671c8a29bc1e289ee9ecf0f3c7b383cb148244e61c6830ca0f308047da4f679ece39145354f67a0f23d9c537507994820e341ac830908020c3c7f94fd99e52082c8d74f9388020d5a7b3c38d06b20d54200835b07631c041d84e45871a2a661ac8a9588460d521e7ca1b1f5647641e74a3ba39627c2459c49f02c522c62008e7e915b3a3c355c3050c730de47b38358879f28ec1e7845b115a1aac31c8a8d02f20c5417c867b0da241e231cc45b1486125425c8a4702f20c548d18e451f26457410482290c7122b622d8fdf06f246741ed46ab95322a3c8f091a287b73f6417c43cf949a12e435591b9150e0f3c1ed8a808d43114c2288ee287b71a8434082fb07b6082c8e146a185ca189c381911913e50f6e17d91c3040227aa1e7c33102b60b9422686f30d161a0489c83cf05f20f6c18891bb237e22cc45886a08d5745c454a83d50d5622b453bca77115f056c17291dd076522b68e68a428d570f540ad82e51cee11343798e8b0d160ec41e78fa7060a0c441998439071222bc45686aa952b29f48e68a94a2e345c48b9506d85f619ec33f8e471d160c1483683b0a2e70b9454a918922e61a0417d91c323c3082c4fe51738c4e1c0c88c89fc947728ec51c9173146e116c51a831505f219fc37091db1eb145ce8b98a32a3b7082c4f35173a39a28c48b8c3d522e544e6345868122e13eae89c91db1f56286a8c2d18514713eae522917708b6))) (q (q (ReplayFast.packedGroup 6 0x2466112863291e70bf448890a111e60dcc1ad82e705ee3e0c33d86810076391c22691f706060c041ea837923e624642448ac512a3028c556491986b224644a5ca9b083a2ad248cc0a3159a483456548f3a14211741b982fd12220b9c48c88f3062a320c6628cc7070e121c22686e30d16482c5be80a322da2fda479c45d05fa244448c837321420d6c479494187ae47948fb48f385ee19ec723830106f223ca48cc37306b6252c18a89411b9a24641c3831521420b9c226917f1caa1a2c1df803b241625447d4494186b6252c18a830f21420dcc1738a1f06f2250451889551cfe2d52518c00503fe0efc77382fb02e21a0c01985f501be02ca50fc2e706b247cc200895521120e1c5aa495596a62d5424386e322da254e555895181462b0a4a5d0a105ee3e0c33d803b1c8e47dc1808379070e47cc4a4caaf01462b1a4a0d0a1062e0c544a98950927b336c2438cdc9243121c69949199b9a121c6e5491788ba2d4a48ac3bd0402445a489cb6716d211ce8778473210524461b8809e91e70b9c47948f9872247cc56848f781462dca479c2f723e6396c57090f715bd1b7e1ad8fd68db70de48c1409f813e0d541bc839111c623cc22e845f0db63244920893d1bce37ac7f08de88db7117c22e88f724820d541c883792142001447c831706021a1472385d11ce61b6c0c286de8db70b9c71586db1c5123e61aa83911292252c4a38f7d02f2248247bc45d08be0d541c88379248232f44888cb91976134c843817f18b923ce471809f248634fc1aa837911e623dc495831706021a142e88e731cb6255418b923f0116007c0c28af1246a348a47bc8f308c212541aa8379122a23dc18083db0d0a174491f808b003e23e4664817f18c123e61e28ad091ef246448991ff11d523ce1aa837908b623dc479831706020f6c34285d11ce6255447c835506f20c5c180868b07b60b9c8508d1d078a11342438af291f30d541c88d25078a2bd2479c355072242844a588f9129a00148bd88f291f3121c4a448f786aa0e4465e8911062e0d541bc83010d0a396c72382e7214223dc91a8cbe91ef1b6c56f48e3813e0d541c8837911c6117422f88f72482428447c8917146237c46ce8941030a287c5934a3185ce482248bc9250632350247cc2e7121a325c64a8c93090e392247bc8e308be027c1aa839108ba0de41ab90a12482245c1ab840111f223dc18b9101146123de4a88315220223da47cc35506f20d5c200839105ce23e418b910106021a147238e731cb63aac17b8487093e3d145aa48f986aa0d5c200839105ce254c18a8fd9077e0d541c888f9209223b60bc88ec92a7254c243917f077e23d248bc4012142245c48a910115bd245e1738917062e44041808e471d56121c5704917922e121c74683bf11d5238e04f924311c53f8618c8185214a0c0250fc30103fe287a518c35506f248fc5a9808b063206147f048e386aa0de41ab84010722238c8ed8a30a4130c047238eab23df121c6a251db9a8e481457f4a31a14228c418086891d163d241da4a319e923a34518890d0632324c22d8c949463121c64b4955800a05dc7b99209003d238e1ab840111c646647ec493b877a2c32471c35708020d541bc839111c624ec18b831512aa4814499495591ea116c47b493b85ce428449d91db12aa121c8bf844d077e1a2c91388fa92ab255418b8a30a3b708041de849c9277428449d848722fe0efc721c3bd163d24ee49d8dd5062e0ef41ed4a31a2022d8a512c3bd146128261de8fd891c742844718f49076a3a3435684871cb60be448ac317062a245422d891291c7332c48b83bd062e3f6204fc09f1481119e2268e430db21a043698e7308ce0bda36fc01f24123d1224cc6af1d1217dc1a8c0ff0189027e8f786df00ba0d4453190a123de1b7c02e835b06a2288c22f845d14b229fc17383151f2219ec34186810da218a42268a0903fe27dc471818509310176002923f00ba027a36fd243144a0d4436f8a62943f187c34246dfa48628941a8835b14461b7c7c886830c52296450481ff13e528260b28179145527f61bc8fda93db117453f435186b60d441ac8379147e3f6c36fc45d148d0d461ad83510802287c36f8a3f05ce117c22e90a123e627d44fb8f910cfe396c74590f7076e27e41ea920d13f91b7e173845f2142476c4f68a6714d20f5c36f49eda14227b48ed80a31411287e4f291f3143d27b6173845f2142476c52989ed248a299a8edc2e708be11748f989f513ee27fc8ed8f90a48b07fc50b8a691cd309b42448e68944b28945225091877e43e40ff90910169479674e83b6944b490c22e835708022894173845f000a109c0338417032e49141ab84012486117c22e90a1000a109c0338417032e47948c38e8d077e27d40bc89e6a48b294c4f68a6714d207fc92251e582c6189c7398e8f21f227dc8f289fe944b279450f8a25207f0efc81f4ee7877e07fc773524f890e472291bc20b078248da926d0430165492e79482fb07ae1a0c5b985f52493080c0595243a48647ba923c043036a298a80fc6550e4912761da8e8d20ba1ab424e901ea48b122476a510b8006442c35b83b4a4870dc4920c097247f00149098356a47b0d7c33e8f46a477446c10452399e76405291bc0b32086405291ac317212548ce1de8aa2a46318a480a522f877e0be229ac3d705ce) (ReplayFast.packedGroup 6 0x28c4a889131546258c226836923fd0bce04f835b240a07fc6e68c19130a30441798c1a9b9b07fc04f80a323ea37345cf897f17520bce1df831503420bca6e6c3d70c723ca43188dcca40b2c1c55d835b01462a7c4838afea3ff1a0431c8f91154547d66a08fdd174d47be81d91db9cf62b2a306c10b0c1a194a663c65303e524466338653198d027e488809f1a7d331e81d8cd09223027c4888d2c91630c543458681116111ae368846a922324446639243013e35c46368201242e2c128cfcae720762a7a692cc1908b6306a663c09f18da027c4888d71160a080c1e291c51a4a331c8a74d25813e24446b88b05078a080c8e280a31a4a453e6b5845b1ad9445e20e85729fcb3f947ec510f86f24212878c6311c7942962438e54a0db18a47ec5067878a416610591c49ff70f148e24fe1883a0d62316c62d15953f660ff81649faf07fc7eac2231f5305dc7b7cfe502c93c4e01d8e549c930c547c1491185fa39244884ee983fe2c22738c8e31a7d27f61ad89fc9c93392404f8c6c9c93027c7388e7f198e349c57f81ff214230447be86271c91331e8508315198e305a73fc45d1ad539c622e80a31ad634fc692c8e30b8e34b45d28acb19ad331e01d89531f061a34571c35b20ce0c02471c3150d1a1a0c458c30120d23e42373c4891dd11b5e2b9852d1c0512762998470813f22c417e849d0dae027c4718c94813f1b5c7d48ae31a4a428405188b105fa3dbc04f8fd48daf3ea424e8ae3214222c4173844f1fae331c7a48c9718f6326456684871e26080c3739155193a1b8413184010dae13d2663cfd71f5212542308463093a2b8c85088b105ce39fc0ff8de91a8e331c1e08e7122aa17cc07e80b49cff42846cf8da1090e39fc8aa4fd79a4a028c4588c109f5322c463388b11a4e2b8c22f845d093a428445882e703fe37a46a086e30c5239260b2817919a112764588c67093a392457188b11f523f566ce8f2b1b413ea66928ae3093a22c40518e491ede428417e809f9f52027c1b98d429f5307fc173803b1efa442c31383c102ca34040bc8dea9efb0b9c7fd4f6f987630fc795c373240912764588c671c921254230846315c642844588c4f0782082c24e8e7f8802465a724c8b108be350c4588c671162349c17388b11a4a028c5718e4908ba350457181ff116233440bc81650c4247d471f83cb07aa05b48cf8d489c93428469381ff1a9639a46084dfd82f20592471c3731fbe453c4714b5387aa2d4a6f5cdeb1bfa116c6fa4deb88ba117c6f84de9a3de350a692c8b1173e2b8c45886391a4a319c31c86311a4e37365658cd09a4b0b9c691ccc71a82332622d8d42998f1c0c3138c67197a313a662c45d193132f61e09118989f35045f7c45d1a8d2e1e11181f4959705e4565463987ae1a2c747863924152d4e7da88ad8c9a22b43294b279ede1932571c8b115fd2b867548f74958f09b48874a1f812e00b24a9c2e7223d1b7e04b80608d130c548fb86891d160f5c31c894108021b7c1ab48f3877a2d5a458c8b105fa24444798357143e10048808315077e254c17390a1158e116c22e90f90d5a1adc72d86cf00060bec01d88f71d1a2b845fe8bf90406126c7db4ae1814610745bf8489170d2b1e5be8c8301462fdc87c916d0d6d2ab6723920a943f2b444a9caad05fa24444798953143e0b9c0ad8357080243e490286b700062eb401d80a3183d2ab6479835512a60efc1bc90f092a723cc17e891102b60b9c1ab8401143e22c44a9803b00061adc1ab840112760ed24a9ca9b158e0ef422d8fd9062a254a50fc45f11e6287c22e82fd12220d5c2009101062a22c40ad82e7174e028c556803b00061adc87c4aad877e056c6148c4f204a416250fc45d02b623cc1aa837905fa24441738a1f007616d47238301062a2c1a518caa101462af250fc8f306aa0d5c0ad82e706f211744588953062a0c04345845f089a244c4a5c0a31575244e5568489129522c6479835506f222c41ab48f391e6481c231835b05fa244417390a11226287c1df8f2923e60bec74c83d507ae0f441bc86830cfe00ec2fa86e111ee0f6c1888ae101462ff41018a3101652b861df82fb0cfe1b8479483d107ae0f545c1924b040628c681884f2943f0bf448888f32142481c4898a311e920b9c1ad8a1f15392b3620684891d192a7654e80a3156d28c61eb80b705fa24444799207122642841b98ae3077a1c742db837914620d62565c22302d928c60528adf083a12245724913a1420dcc1ad82e71462244c1df82fb0d0619fc340862900061b8401d8acb0146307c88c8c1a95972eb488c8ba8922728c4850837306b60b9c563803b00061a0c17d83bd05ce428401d80030d6e1a341b9806905fa395435583cb07aa2d7c243848916c6244c7659196958f2a6c55a80a3157a2b0e48a8ac4956b2ab448a8aa095372ac40518ac894630d6c1eb919920d925561df86db8db60f6a483c31512033f548fb48f391e60c5418b830f08ba0d6c17e891105ce255455a8a9b160e0efc51882fb12021a0c051916d120d2a6e18a90a105ce3ea40518b1b153630a255ac31506b60f5c7948b06955f02dc05240c18182031411f80ea95571a3435b86aa92ab23cc18a90a108ba0d6c17e891105ce25545be80a315ba2fdc54dc3bf143f00ec74c495588ba23cc18a835b07ae3caa47bc8f717dd)) (q (ReplayFast.packedGroup 6 0x241e24a809f06ee241c27582010792084c489835f112a25d61de923e922713ac1e48201092a027c1bb8913078a22541b4891513b9244e04f89151671241e0af8907122645bc489815f209e00e44f789c89227027c7cb80a3013e357418a8463077e48a44a8490782be241c8b7904f007225d422e897a920f028c04f8b4116722a9c4b8845d06d2241c59d423d82be027c1738913047a2fcc245835f153a11745fe8ab7078a390254ec15f05ce3b5c5fb423d9226057c04f82e7014608f454e83c5235232ac5bc90eb18b52a7604f8ad915b63d2c8d5423d8146244c0af809f05ce08f418a8a9d189232ac9148b78953b057c04f8ad9153a2b6c24591b4847b244c0af809f197208f48d58cb308ba32b2489c15f013e386c8bd891322de30528bdce1b02be027c0028c15091645ec55d519f9ff62b0270dc0a31c36481410092170ca63fec8cf521784021a0448a921724871cac91fc3c51609485e04f8ffb1671386e18a80a302be027c8b78ba31aba48a45814e179c2e117470d520582be027c1738f97091647342268681240a11748cc8d70a40b35ac7a38b06a2df0b9c624c48b06be3b5a622c09f188a057c7384c4598921174622506783fe2c0a827c15f013e39c47cbcd5f1cff11746b24e7185ce413a6e9cc9508be3262090ccbf08be32ea04fc121013e31b265cccbf08ba32e26e5c3c51ecd178e2f18056989b485c6e24b4997ca028c62648b1969a117c5a4488b9116117c22d8dce9117372c22e8dd2813f48fc902812111622e940518c17006e027c0ad82e7000639c204fd2050242027c73f84eb040235ac69f845b1ada06b41e48213160a06841e2888a9c670de47cb4b47959605e4561c62b1ce63f62458c121116234fa550c65303fe27860f8822319ad277e22e8e3293972d3422e8b469393278422e89de916322c44e48aa102b6048417389cb0c4e2b0c47185f500062c641e2916e9397056c2f986810b822c6410589ca95872c646df909108b63702550c8b102422a848f78cd6954327244588121013e2a84561845b1ad52a86100815b05ce17cc34085c1160a272e1e280b500960bea4e4c8b1013e272455091ef1349272604f92431396116c4e449cb813e22c44e5906712d9490e04f924308b626e2921c8b10402027c4dd8ffb12d54816090809f136d2b0e100865320762b0a458ce7f1162481491fc1211a5948163188121159635c404f845f240a0484582521788ba36fa73fce7f024235c273fc1211cfd481e22f89bea40b07fc56151f58b3615d265ec7030c4e32f28e2cafd139b082c69a4121939a04846934e438416374a55ec3bd21752a8604f89ae939b048417391f508b611744e68e43157a2a828a1c03702b6082c8a14abd877e428455e80370b623a642f783691cfa374c1058c84957b0efc47b8abd0416471461580a317792af65df80a318592a8617390a1163e0ef458e8aa106d2028c55e8e989c8747b4721918e939b027c8ff896d132e272c82c89cca4032e740518c0ea3eb04849009205240e0efc8fa8d2e9d370da474d5207963642849035209806e000a903c2e71542238c0518003157b00dc55e5205a3da04843448b1aa403048404f896d077e27248fac315216945be1058635009202d2848c1a10c6916f60af82e70b792ad655a857e9dbf47dc74e90ba913f17bc325423d877e3d2422e8adc8243048422e845b047a057c04f82e7132a31c463a8c6706d245bc1de82fb113e1a0450d844d0722121c639499f862a3b7a090c121047a319a479c3bf077a2d7a44fc2e7006a424243ec3bf11e51b6e1df8b068243267c11e91f5062a04847a486da824308f44cf91f5062a117c090895515bd048611e899f23ea0c540af82e706d23e4433f86811d1611342448ad109d60cc417e83bf1e5243e41e8840106ae10a42178431065221f444f811d02422ad42be51f585ce2b741df918f16fa028c5fb80372121267e11e899f062a47d28ffc3bf077a25ea8fac09f12aa259a85ad1fd23e5267e04f899ea123057c74c80031f3f0d6c35b8f9f06ad39d673a81f295e72bcc22f8af685e70f0485d423d85e608f474785f302be027c173909103fe170401b89b1077e480487c509988be351a848c15f05ce2b144b5503f86d23e42691c20103fe2c3211ec6530c4e0b9c11e903f03fe3f640f981791a4607fc0af83bf221603e40829090a07f027c4b58aff006e41dc4718b0708b611745848dcd922a2c3211ec7030ca6189c04f8ae703fe3f64561816703e607c466888c3118a08f424a845f0506074c1368269077e337c33684f50e5215fa564c3bd21312b1601b85c09587189c0b38abf99b6258e0d089a49227306422e8c1e85e70bcc22f845b1226258c6a38d411822028c5cf91ef19a12ad639386c10829258e0ff83bf231e25440518c192346300a4a8c1ff174e468c5c4491395fe252c4b18a9e85e7027c179845d04260f244a88ab5014630440ff83bf130a06b44898c1a956b027c55a8d47173e18e44884ab583fe0efc8c781ad12fe244c5d4495185e611744a88ac915862afa4a8caff014625444b1c93b231d254655a8ab09227068444542f385e60d5c1aa840106f242244898951183240fc6084951813e028c6e68b9f12fe0da45d4491385e60d5c200835506f2027c8448b071226259455f90b51589244e0af809f05ce) (q (ReplayFast.packedGroup 6 0xeda4bdcd8908ba35e249ccd5708ba3542445c717160602dc05290a10832222c1ac8379071e24e417284bd13d206e4573493986b20e34585488b813e2c0238bcb0708ba2c32255d0c1071e462a1a0c48b0e2d0bce01f840b0916398211ec03f14d9027e11e82f3190212ac1798341047a027c63f8c8511ee2b4c22f845b191231ec641888b159112ae76b82f3068208f4642845f08b6322463d899f19050bce1a082f3047a370422f845b1b8a36fc6cc8b1904160f148d18cea85e70bcc1a084aa911719fc74589f08957056c11e809f05ce12ac5fb8b131b2e488455644ab82b608f404f82e709560efc49c845f08b625ec5d4893908b612ac11e82e717764884445497b877e36d46dc820b234633a249cc4ab077e08f404f8db7177a028c615840b12722a044454939847a027c6db82e7244112ae11e809f162e2c7422f845b163e2c6c564867f1d16241c51842f3a09a0bcc4bd815b068208f417380051b3a3a9418a8fbb08be42641e2820b09560be41ed8683070217d43148003016a18d401c811b032e26bc0309247012e24e284cc23d1b893eee11e8dc09d4b08f46e0845b1b7d367611e8b18915f117c6e042f392f6056c1a0823d115e36745fb82e707820bcc1d885b70d6e0d0c0014d9d915e08f45894bf79b3a117c6d048af915e25ec0ad8bf6989f2c7422f8b1e98533a9462748af868225ec1eb815b047a222c61483bd115e0ec2614cd9d08b6366a4bdc97b013e08f41a08db708be116c6dc8d97133e36d25d9c3c107690d061a0823d013e31fc2458bb311ee2b4c01f8c81081648f463d4c2583da07ac0184bb3847a0d04640809f068208f463f83d715a63eec63d471786be1c5a4cec03f0702254c88245bb857e052a1a0c09f047a0d042dd8d97133a2ab65d980a3184916ee556835f091630a411e85bb1a5930a611e92008b77056c17385ba97772eec0518c2886830d04826c23d1a4d0d0611e8aad06820d7c4808d2c86830d0476bc23d1a592ab611e809f1a5526760ad899c92030f5c82643b187ae3b5a1a0c35f02b608f41eb8901062a42641df8f471f420ec433d83411559426658d845d163d3896697845d1a69387e712845d1c3d3f765fa80a316f524461ad8f1c847b08f44888c669daf0b9c226868b1d1e482c1db83411ca92ff60518bfc97e32dd40518bf09cff176c354838892233f7473f909902be0b9c76b92211221426684c823d209d467e3518448a2f72f3422f8bd0a2df2e8c0518c14a283252c54f4911922208f48755099922208f404f909921d72e7c0518c10a133057c1738d3d19a2122c01f91bca0a733f422f8d00a09f42646a15037987e117c61d45af8b5e16b42364ffb81e6029265cccb91ac13fc659381f4989f0f5c3754911989e39fc4888fdd847a34fa488c23d05e63a3c4884f65890e358a557c0f3155d313e73f8c4f168e08f46684c4f847a313a76bc23d013e34f273fc23d15fd39c65bc80a317e539360af83bf1fe12d2632181be92a30efc38e4913877a1c72057c15302aa02ba43fc1950c0a03a21bbc31523ed08f611e837712a2244c7268b4910fe048270dcc7108be31d243fc31502be0b9c1e2820305f21a0c33f86810bea1954370844d016a07c40f984f509220a4c33b82a90e4e197443f82709693244c5a48e4d062a057c43f4b499c36117c1bb81ff1c9a25447388b49078a468c66b4e719c9a25441bb8b4719ad393670d845b12a235aa70dc951047a35b2489c951013e244c6554c498bea195471449139c36117c6248377013e07fc6b283c5122538a605a80f903e525461bb815f05ce0efc714895117530c5417c867f0d023a2c22690f9067e0f6a4a8ce2906ee0efc0af82e71752116c7268c6f1ce225440519221183139c68758cd89c9b2ea4724c45b08be35ea5d4ce2906ee08f40af82e71c9239345d480a324423492726d0eb19b5392611e8e419aee11746c14e2986ee0efc11e815f013e0b9c624831505f21a0c33f86810bea195474586e1089a43e470d845f1aca080c05a81f103e63edc14982a90aba03f433b914104e1386e11e809f1ac1312611e809f18890dde1bb8b0493bf277c22f845b1c59277e4ef8e2886ef08f40af8c4906ee2fdc1bb8b09153e117c0518b0d15762b2474989069973117c6b24c49847a2c1c22d8b08988b358422d8d5e97ef0c541eb894117ee0d147b44917922e117c22d8b56922f245c5af4bf785ce39348fb4ac19682117c59e4aa79582028c5534ab798de117463a4a9d87ae3d9238bc03f08161c5c483c3bd206d08f60af823d120e267601f8e708d670b9c8b683810d3e1aca4cdc2e71dad241e483809f18d608047fd8b029323080c7fd4907813e39fc483498d8c423f62483c90712f7027c6ae4907813e0ddc1df890718d607fc489d1a319a9241e04f8d5e912b414c7314377813e2c0a11ec15f013e0b9c11e890706ee2fcc4c1848b12f50dde24a809f06ee057c17380a31226122c1af899109d60f2444a8adb133a0f1401c8e98912b13ac109815f05ce3d2c44a82031319264604f80a312260d7c0af8991133a32e401c8e489323027c05189130916057c4f782e7131b259c4bdc0391ca9244e4cd8cab15b22de41b48fdc920f08f4483891312f62aec1e291cc92f7080404f919e9227057c489916f1226311401c899108ba2632489c09f1829) (ReplayFast.packedGroup 6 0xd9618d836505ed2cbe1ad915c95432c244f6c45f1619277e7dd8d529397392c7fe49c986be122c01f8f94915f383422e8e0a8c5b0f3c6968ac10c5a2d1c8e6462d879e2b04457862d06be027c59789cb03fe088c1e7800503e22a8432585fb0d0239cc17b8fd9061e05c40bb830b0796030c06f8033128e11744a648af93be22c45a388ae8c5b0f3c04f8c4d0c5a369c6d984ab14b118b66268ac1079e027c597862d03fe2b0411183cf1e7207c40d0864d1c7e2b2c70b89c9095627b49234c4d95820f3c172809f1c56369c6d98c4d1c8a05e480d8dc29c570f3c04f8223165e47340ff81f10c9a38fc4f88acb1c2e3914715845d1c6947361e78b04965f3834597845d168e382a8bfc1850c4e3f6281ac6810d3a1c7e38f82f6922f245c6b64f9f89563572708c41d226d22be4578dc4989f056c245835f1d852cce1e7887c95830f3c66b491788be35c243ec09f1a9d18b659c84ab13e50f3e850862d077a0f3c172887d22f23e7c226487da14218b41de89168c5b2ccc22f8c75079e18b41de8ac122f2194c313887d189e40ec7088179202a2bf2708c3cf15822ccc43e862d077a45e4329845b189e40ec6974c4f877a056c1728ca3189e449c6ceca2b07263372627c09f19a52b0631683bd02b6245e56083ce8c5b2ccc22d845f079e18b466f917f22f218c46bd8acb1a6918b6316815b1666117c04f83bf122e313c5a3888b1b59313e1df815b1666117c04f888b1a19245e0ad8b3308b6117c04f888b1c2118b6599845f0c5a0b9457b891702f23f8c69a487d90fa0ef41e7803d21422b0617290351d3121f656083cf007a0b940ad80030d6e21f41de83b51d320ce4337487d85ca0f3c01e815b0b8218c443e80031666117c7268d9c90fb2ccc22d845f0c5a0efc43e8c4f15962bda8d9c15b11170b9444541b5836a2582306c60d03e945e63408e8f23a940d600191b10dc5398601f8c1a8cfb19f417d4b339cc247348938b33079e18b45248393206a42662478d80a06b473431690a123122c227cfd1b123653e4e1bc8c1b1492102c1c990f91b02123c81a86b09e57056c8284e618c5a0efc5844daba142000a599cb33079e00f417290a10006170472683bf1d721132651c48f08992cce316809f079e00f41728ca302b61704329862d013e2ccc6d581ff1a1207c265cc41d06ad2b063168e1a9133113c2cd85870add0f3e73083cf113231ac73083cf158222662558a1b1e5632e4257c4ab08be116c53b8a4d0e06189c474821314ba455c2798f9f1ece11943568899076a12bc7c94f9f8956291a795c4ab0c5a292265cc62d077e12ac84c845f13ed0f3e73083cf18d62b06560862d1c9a34ac65c8655177b40ec66a43cf9cc22ef485091790c5a3cac17291831c9a3e7c5f68e1b071a000c639803515a226541e79137091a107463c51798c5a31c2795c3bd1c352ef6730917f02b60b948c18e4d071a17d400180350c5a29dc902806908be29dc5de9179135e3cac57e517994ee194c313903b15ce26941b99178977b18c46c48bbd1a6948163188d811a6227c466d517f8c5a0efc584845f23312b0631683bd077e2b02730c09f1cc235327ddc45f1aad398604f8d291f7618b48bf845f1b3a027c634809f14ee194c73051cd8c5a45fe04f8d529f7718b404f8fba9a13088c6844fbb877e480c22f8b328c5b18b4245917f1f760efc8e691271eca48141c98a428c5b3eec510862ca47b4784481522182ba4622316c62d22fe3eec04f8da5242f42848c445e38342178a902c62d1f7645fc7d0d0a11f4234aa8e6c62d23993e8601e8fa08bc700dc2f1517f9f760efc8bf91830c5a47341c68920a39b027c694517fa14245fa8dac6b71d3245f487c51a9836a256a2f1c369023a178c17d517fa3523eec1df809f22fe31a28d5c63102d946a68c48fbaa3170b941b480351d3146261728c8308994416172911f1c9943de2458b02a13312ac8ec42f5879610041858357061e0d6c17a4f9f80760b9488f8f9f1d31413604b806288db121c236917e9fef105c8cb4fbb8c5a2bf2489c3cb1225222e0018e4c8c5b057c44589ef0c591c5e1728e988c5b2b440af888b09161c5c172862d15cd3c661af848b1f292ea62058f188e2f222c1af8717077a1cac3848ad10d020f645d44f87821602f40fa4f318c16042a37ecf3107960c2c186830f06f21bf276bc23d1e7e1a541878f8693eb27ec22e89f49d8700f47ca40bb9e520bec34185f50caa02ea752ce8f0e192cb60af82e521ee1c7472d8ff6944f04d476183b49117222c5968203144e320c32981f1044e088c62a8ba9877a28941e58ba8944f027c63483bd013e289c3258e61a076334a6cec09f1aad2ef652689f119bd222e4458bbd1b3a31aa726c6b70d063e726cec88b177a027c7cb8d4d1906189c7ec817919a9320e1df91e6977b47cc5de8c83071a2fdc6394c83977a027c6344bf7890e28de1df815f05ca28dc7264bbd877e057c172809f03fe29dc32981f10446334c722918919b92cb65968ad097770f6438e4b2d877a027c51283cb07b22ea43408a7705f20c3c1858b2c9753080422786530e0640ec0f884f3042e14cc2968ce0950300ec85249f184463a12254c4ab149511b61dc82e521ee1bb43668e7309a64124236816505e214cc0fb89f1095129b61368d5a93e315dc282499f8202))))) (q (q (q (ReplayFast.packedGroup 6 0x14aa88bcb890146300a236c3e508d944161ec8e871f7d42be01e8a2a99070efc6414959807a00e44ac400195a2000463683bf18d6122c1af8f190dfa00f4639839314353d1e5f680a316e10006568848718da0b941df8c6b06be3d1c34086fd0002328a84cc4e51dad401624392169fbb0e347c9cc1d01462eaa7b3ce4516153d962448d8c9e330efc8934f0389d22c4276bc53d0a0d395e1df85791a5538d6006800b1dfd38a611190dd0caa3d42560c0051581386e2439220994b14f42944c83840602ea5fdc32717f647825ffc42b0a052ff62c2850297f745842424bf7872606ba38fc35f007e1c7a5f4c2230dcd2f8616382308b4f15bc16085a69707305c5bfc0a317492df601e8a4496f305747894b33807e4142596c48b1ab9264624589909543122c6b4499186be00fc78147218aee1c82457c30f200921f61368c788e4307dc284467d84da1c82254c2231cad0f3e1f280a48243027c1e7812116010f3e04f812109520f3c0518c128953027c25481211a5112a6090809f095219f46a9845b1aa119f6090809f10fa19f448a89388cfb048404f8991115d12a6090809f0cfa21f40ff8d4f077e12a44ef8f670d5a241c6a649f58406329233ec121013e19f443e8d4f077e12a653b8cd30c4e12a24f2c64b0d9e3d6243ec09f024231a233ec9e5007e122c1af867d024221f233ec3bf081619f24f2c09f024235322bcc40b007e122c1af867c879f04841e7809f174112be17291228243048457e84af024215e401d8b328af315e44f249ed87ca3c7a4f2c1211a591cde1df915f0e6e1a0a4e5c62921b915e61df91b30af123de0ad8179139515e60908afd02420f3c47b812119020efc85082e50af2448c63f4579824232041df90a10956441450e44af82420f3c90042f5a142447a090c3cf0242450409082f503fe12bc1df90dd0bea18a40598fd901be15e405189e51fb205c46018177247a30624f2c179180515e617a81ff095e43743148fd9077e17d405980df079e15e433248ff8b5a3bca332c171174e2e248f0817711fd15e617a84af21ba18a47ec83cf02f22e22257c121095e0f3c5d244af8146305a17ac2f5077e437464186550e0612bc1018f5109e615e4299821702420f3c33288b101463492458cb7d08b62dfa332c70302420f3c87e89ed16e115e617a90dd0caa12bc7a8820303e60aa464187031f6e0efc2fa80b5050e04842bc88b109160d7c37e82710072199430b81269163279417a8c830e060efc257820309e614cc86e86551ea2085c09088b113db028c48b8bfe93cb0bd46418703077e12bc10184f31f6e437432a8f510a2228dc24d8f28922f113c1f2852c916312bc17a820319061c0c7db857921ba19540f98263077e15dc8938121079e113c0528e71071a2fdc5f0911717d112be17a83bf02420f3c4f288b1122e0f3c257912709160d7c37e803d13da028c5f649ed97560e4c50248b185ea2fdc70d44af895e028c45849e588be2ff45c1491796fe028c5fc48b197e639145fd44afa1322de217ac121079e3f72090c15f05ea00fc25791a902422c12257c12105ea00fc0af84af1542222e245835f1dad12be78c88b088db42e4298412185ea048425783c503fe11b44fa845b1ad63d9c172815f23a112be090846d08be125448b8e2b21ba18a466f84a982f23f62090c12113ea31b2090c46d092a0bd401f815f02420efc445446d85ea12a417a80f305ca11b448b83bf21ba449c8b68f92895312a44fa8d6c8953080c1e2803f09160d7c71a872b0cfa1a0c07e90ae88db0bd401f815f1e310bd62368b2d13da0ef471482f505ca12a48b684ae89532cb44f683bd1c520bd425584a905ca2792714c4a9160527b625489ed08db12a42368b08965b12a458245bf82be080c17285be895311b425483bf21ba17d4314865513ea386c71581ff1fb202bc73e80b502ce07cc0bc81830302047c352c1a304d2231435249f5877e057c17282031c5112a62368d5d122e0f141018d6d18da12a422d8f671ad512a6255815f05ca291401d85b088db3d94254846d23990bd635b8683076a0bd41d9446d95a224547228b0b15a22b9c255815f05ca27d40bc846d165912a67b291cd23e60e3486e82e522da28dc24384a8a04b059c0f980b501fa40928e6cf650956057c1728e451ade121c371916d14893d967b28b02a3530ef44454f659aba43741df912705ca45b451b84951eca0e4c8e5515d82be4142233c2e506d206842334e93876e3a4c17b49f582be27d401d90a516c611745aa4b2d82be0b9424386e3165a45b48bb49e5a2da2792596c487165938a68858c8321ba194c2fa8e28a1bb0efc72650999c8a2e0281ac2e502ba3a6274dc2e51d35406e01b90a49eab088c7aa4a838c9a194c3258e3f0d021b3c541816c9cc3088c86e4e35878a080c74b872a8c5b080c81543cf8c5a0f3c6364911832e2442599ce351c8118b61e7862d1a592b0604b812d00c518b63168b33079e2b0481d864d1c7e2b2c8a74c479cc2311a627c48f0dc52cce31684eb1666313c560822320763c9c32981a10d0246a425583cf24863572627cb33079e313c560903b0c9a38fc4f88d5d1f7739146b74e4981c202ca720c03f1a5538d62558a3c9c5739247204e17807e3592706d0991ac1382e01f8d609b87122c7b24da786be40d2626c03f23c5) (ReplayFast.packedGroup 6 0xbe42d9867f1d160ed42008345168a12ac89b89ff006a25f24a7c00b0242003422c84e5129d01765ae89f9006a25e41b9805c9573057c49d919a954f0ef45b14a9b85ca2cf44798b5d22f2328a4a7c15f05ca2c1c22686812332457a4a6cb03233200f4893839313d1252e343869f1e85225e1ba8ac08ccb000456f449d83ee127428345bf877a3e721a3c66515364524187906f01460d1c2df815f02420b94006800b08b213a4272889704da253c4a584ab071a2a9c0ff81f30ca6192c3408e7305f23f641e2817902ee38b4193894c954f2d2c4f9494b8792252a4a7caef1a3a0f148134897861e34845a88e3903fe0f1482b817902ee38c4193894e8ccb2a6c0518c17068f16fc0af812105ca0034005845909d21394332834720de45241bc8897081a24245048aa709560e344fd8b6322da3fd2553c15f168212449114897861e0b9444b84ab1cd24374514d16d14a1225e10983c901e6107c55381ff077e437444b85f50caa4422484c3bd232119960058121001a116427284e90b7e19940519149061e28a44848e1b228124261878c53077a080482b817902ee3144193890894532ae46058dd7181919965c4914103fe0efc86e85f50c5202cc7ec80df02f21992504c1ff077e46324a4c3cb227e0c322dfc121001a002c54d80a31292116427484e50792305c6ba826d129612ac5828d71148a00ec2df494b883e09b410a8b051aba35c420783c51135252654d9149061e41bc1bc812105ca0034005845909d213944a584ab12923b0c2068a09161a43e435b916d14513b0e73483bf1b22080c86e82f90bea195433f80b503e63a2c07e90f89cd30b945b489ff077a45b48d649498146057c68c89491c37307c6ebc3bf0406437417c86550cfe07cc74586e121f215547db4d198146308a4a5c3c90146107c4a58dd7081a34641df90f9231a1ac4101869920fa32ca68cc40d04da34645a083bd042a226a68ccd191619375e6b48d191b212a9e5a28d1916d1252e0518c23129630541df840921fd2a6e5d283479ff6369c0af8121001a002c22c84e5154e2ec44a48a9b02be002c090800d08b213944a4815f068d2a6e78c848d1fb9252654d83bd233639142468948954f057c5d88aa7231212448b74aa7954e2a6c24884091bab0ef47464da7824200340058ebe941310345044d19877a430c4834cbd881634625a5cb4b00763ffa626c48d17612b36340915e939300f4001492183ca477a445d24d02c90d1e1df919a80032724722888b1a5a27244458921068e00040ad812105ca003400583bf23122b342438dd708b229dc2738cbd1ba92726445800102b624844e48d2a97072e241138ce0965b07cc0f8826d176227861118ce28e3f122c38f488b91160d1c490800103fe056c09082e5001a002c72289e119ae35bc243902b1cd208946d349e1800224841a381ff02b60efc86e85f50c521954812471f8d061a7c38f488b93c22484000815b111635745968c4c91170004490834703fe222c86e8d6719aa19547da49e1800224841a380f3014a0f944c881ff024200340058d5d077e463475f8d68924327844908d2c95eb171c0b649e180020d1c4908af505ca39140ad8d6f090e27845c1492195ea386c1a38f19071a00040ad89209c370d1c86e86550c5217d478c838d077e000400281ff03e2059c05a81970342046c70d80bb04460d6c03389a49c370d1c7c98e1b222d386611182271a3d2bd67618af51a59373629e8bff1dad2bd67618dcd068e000417281ff15ea3dac70c8487239234427b5cec31ed6373250fc005143d3e168148fd89ed7122c1a3800102b60b944f0c9e10dc52bd67618d5d1d86373457a835f068e00047b589e183fe19544f04f6b8d06291417b83931f093b0e6e683471e323b0c7b583930002056c1a38921924246227b5cf6b1f42295a7b5caf514793b0e1a383bf000207fc05d835b06d20d7c86e89ab83fe00142fa86290caa02d40b381f10236065c1118067135537365c18001068e056c4f7916e868f0d1c57e4353a0320d4a6d3cd751d7e35ca57ac35f091600040ad8ec2868f0d1c582499f933e3dd2373c03b026a4734751467d9ad2139c6b24347868e478c0008121001a002c172867d044a245437384591b4e2c3233ec34723c600040ad8121001a002c1728af50cfa11646e68da789ce2c4257ac34711162c0c7228af48e170f64112815b1d021b8c2268e77205639542fe85c71d1e1c2c0fd8f751ee20edc28d843d00e2156c7b54347a3c600041a3914107b228945864b65882a3f04138434780160484006845923c600040ad82e509ce450411383d9068e121c73b870b0b222c421a3c00b0242003422c84e7068e478c8a083d9044e00040ad82e51b4e2d942448f8b089a39dc747870b1e630edc2ad851a9b4f39145814347a3c645041ec800102b60b9424583471e62100c2268da7007a056c37186550bfa089c7df902b018a07ec7b551e3961e002c090800d08b213946e6cdcd00013cc6204834786be122c1a3469b881a09b434ac03b026a3cc475143479d260de41a386950d36396c74582f71f360eda749c309061a0c3c1e58e92a3370b948cd4c2f985e028c5e051d59eea3dc40388002a3a30eec33a51cd8bf2031233ec40d0cf946ce1b8805ca00b39dc3858590800331b40008ad11c8a401463951a98a7a)) (q (ReplayFast.packedGroup 6 0x38c6272853d0a01342624491c297b734245ed47219cca1c8c0f987210ac138a62448d5296a3103487c8e8b214203241728e310192103487c8e8b21420b9471480c923e60e446948b51148138c668e8e769c53332c73b4e1b932a3f7c6384dd781922c026cec40b1ad134766ad8ccd89223532665cd5b091a3552631c6311ff9267e4cf85c093570f644d54c4b877e0b9435b86830dc643e419c82fa96c3102c81949c980722612064c0c900ba2d8469589c9016e3fec0008d31095628f469990a105ca303c57e83bf21ba000c01a89af226e100420e83b51a723a2c8744b6180ba27245b08c4a935708ac4d549c980ba27247228d2a9393017457e90a105ca3c6486e8393139228f25fdc40b0d6e1a7c7a09032819301740648afd21ba2fec85082e51a5612ac88f8a3c9897485c57e4bfb80ba48025b0c48f1a6527ee1728b6083fb12445d840c9819201741df90a105ca448c90040c980ba2bf2057c4d909050176625805d015e032470c80b703fa048463681ff13f607c43268e3f02da05c40bb8bfb1255032662581fd015e01746b98ba5044a31b40ff81f10c9639cc7ec817102ee05e449580c91ad531462c18c5e989702bc66b4b45878a3d62562c2e5158919f62478d6e83fb02bc58240f997c6028c62540af8cfa0efc057805d05ca03e405b8223014a03cc07189f718ed038e111815f07b20ecc35786b70bee38fc383865500063dd40618f7102da146c7da8fbf02a20ab40718071039e16a415c81fd1ed903e61df815f05ca2d140ff90dd0bea195405a8fb503e6000c07c8b63975e028c6104b45824200340058c77044a11647a390dd0caa39e47a88c7509ce21f254dc20f04b214024cfc3d90bf63a3c4cf467d95a202bc0af812105ca00340058b4504462a6c1ec8c6316c6316c8c986e7007e116433e84ab18a229425b1cb4515a22a6c63183d9015e088c0af812105ca2d8c5868b030d4a39145888c0b16152d8e586870b0d4a12445884b4595a202bc0af82e5153608948a08ccb16c62c2c58184ab168a27a25b1cb631605332e8a0815f02420b9420580bb09222c443528b0d04023fe43298fb49967423425b4c6387b20ef47438f7698bf23a428441e983d2064262dc3d9044e057c75186870bf2399406281031f7d314e113815f1caa399c0829020815f01740578ae7016e31545c189f698a31a945264c0b891a4012352c00d00163b32064c0c923ad047e2738eba815f2b9c1df8001222e31540ff90dd0bea18a432a8e7d015e02d40598fd902ce07cc0f8811f047e074c3524b91a24631aa5b1c38d06b20d54200835b1d252d8624780ba96b7057c1728fe30cde3a647c1868702f605f4134826506362d561e991d096a30efc0af82e5007645b48da45a78b06169c8864b4b877e0e3c860835906b610043804b4580762ae2572c5830a112b061128e849573392c7424a9b80ba2c3a51dc3bf16051c0638090f893ff27246ce49ab8812164475283b692f303840614949980e028c5c840c98192478205dc44d1d1e02ea1a3c1051ca902ee375840b007e252202ec00b024200341a3805d01763afc722894e868f27fc02ec00b001a048405d8ebf00ba0d1c4bc8f1921ba11641c6865509ca26ac0ff81f1044628da4d5c9ab091a317c7148cca946f338c2468cdc93c3123449b40bb81760484006800b13c202ec4ffc34700ba0b9463681ff2392335a4fdccd7168e35aa4fcc4e51b99278622c84e9122502ee02e834702420034005897908b213a427289e1017627e462d49e1a1ba195424889ab03fe27840f849ab999a38a463140bb877e07fc86e80bb0bea18a41ad80b502ce01544d549f99c5232ca4fbc1ff03e2195486e4979946e01724a7cd75091a35ba4a6ccab0922330a4a5c03f007629ca489cd5d092235d202ec05d160923ee21284b091e70ef4257c15f095d23c66b4848d1ac5225e78d8d86847b102c7bf823c8cdf057c730466582be0b948b48ea30d0e14963048e651f0d01760058121001a11642748347016e0004052805d0a4a39142d986648a4b002c090800d08b21394274815f05ca14941de8e4d00062534588848d09222cfa332cb61091a2d72292cb6909222d0202ec05d00160484006845909ca0f241a380b7014a057c4a785250b660004479919a8a4b23ec0058121001a1164272894b0cca25e44788aed1682475c11183bd0a4a084c56c8201111d19960058121001a116427288fb1296057c332866f11e22d0448991d68cdf002c090800d08b213940af88968ccb00043328b3d11e619ba4a7c347016e029400a894f22ba16cc255800113ee00d48d9897692f300f44f4494f960623ec204800b0242003422c84e502be4664746494b82be0b944a5800316820ef4726405d80ba23ec24684911ece2c0a47dc00b0242003478184588b670dbc20c835680bb0d1c02e894f00160484006845909d213942d980b7014a057c8ae8ab900020b9454d8979089a1a0447d8409007a37544fd497985ca1134340889711f72d041de8a3a912f0b942268409007245e46ea91ff112e23ea4a7ce4500160484006845909ca25348ae494b8812057c001894a8b672d6c5b48ae523de2bea02ec00b0242003422c84e509d2057c00082e5002a253c4bc848d09222c0c2558e4500ba2d545b183bd0b6525e600082e516c22d6c5b48321077a) (ReplayFast.packedGroup 6 0x324090800d0016334c2e18d188b9f0efc31386250be63a3c73280b5220e43e22e1c37705a207fc1df815f019200141128fb51e72194c32a81970be61a046258e7d016a0bec59789da86ef0b440af8c4885a3375c1bb83d505a20b945a88b028adb0de480642d185a22b42225c3590ada1322168c27d0242003400582d11d9a2c32168cdd706ee0f541688a2516110b4613e81210d4a24ec6eb837707aa048471c87090c520d6c58682010b86059c2bb82d086ef09f4090800d00163afc58743138d6e1a0c1de8a7485a3065c25b424789ce2b92060c2e5048e0efc189844b1dbe0f5c79491b101820b4413e90bb0d5e391c1bb8db51d1e1adc2e78dbd18fd173e006800b1dfa36e2189cedf048e0efc61342d19dbe47b4123cafd01833b7c1eb8aaf05ca0304380833f048e0efc8fd922b245216dc85d85bd231e0c3c18986af0d5a1adc2fb87070bde39cc32a8eed196a089c79b82d0848f0b9476f80c1067e091c2e78aec848f1c0476f83d7155e09f42a5918f0d1218e41de83bb0ca61c342ed82271f7e146c28c81f1055e091c29d82810e21176e006800b16b23bf45b345cf85ca3b7c060833f07ae09f411185cf0bb60ef438d8e8715b10cfe1eb833f06860d14844433f82be393c19f86868e3700340058b3b1dfa2d022edc5b70b7a0d0c58145cf9dbe09f4006800b231e1a241de8b071dfa2c32060c15f1dbe0f5c4a880c085a3089c28d851903e2031412380730e3614ea060c15f1dbe0f5c557827d0a960b941d8871d1cee113472a83bb0bf23a2c3459121076e482c8fb843907420c5c20a86c90d823b6c2e785db01820b44039813a9dbf032476f8d2891530b944544edf84fa0324090800d00161c046eb8d5907b2089c79b8ecd1aad36f638186290bea056c1df8aaf04fa152c1728635041644647db80b5052215fc3988617024e01240014261831a0982081c5f902060312593c3d7044e316c24c810502022c9c7df449987ae12641db4db183ee39f26d3c5090a0207dc29981f11dd6146268ccebf1ab11c066d3827c8abb0efc2ae46d58cba09c22aec345067a1c0213ec6d504fa346413e855d1761309e1eb8a828abb09f42ae8b21077e03246d883d721420b94384871d231e46c46de455da14215741eb8c27077e16f485d8e8b1dbe0c3c18b86ad0bde39cc77685b704fa0b9473b918f068632da776c3bf16861c222c9c2270ca61c347df81f10a36146414081f90b2614ec388c71104e13a1e18a81790c65309e13e8b10941314cc242455d941209f636a827d0aba480259fcc2701462ed2058c15302aa02c253bc3d51d0e39e22aec55d04fa2cfc1df86d5214246948b7455d8aba1b5413e8f468abb3bb459f83bf21420b940ff8e3914ee17d4314865503e611342ae90f90d5a396c17d82f9061e0c5c5a14eed84fa1b54641c0c91826028c5d040bf82a2055405f4bbb88123bb2541d0a10e3909f613e8b3f077e4284172855921763a3c226918f092234aa2acc0c91a5109f68508b3f15060b941eb83bf21763a2c35787070d6e19542ac827d177633822acc2271f7e146c2ac8e76977747ec8508bbb001a002c66f8eff19b12eee1df90bb0d5a1adc32a86cf040613d40f985550aa645525a1c35b000a07fc7ec8167016602d40b8819700aa037c08d80670066237a13ecb3f077e2a0c85d86af1c7e3a2c8fd90a105ca088c8c78e770b6e38f478d849106f206c4478827d1abd2a0e59f83bf214203245418d59044e0f645dd8b4307652a0e59f8a8319053c0e0648c68990703246694a83877e0324090800d0016320c77b82231aae080c5418f509907088c28680c9001a002c6058d571dfe3542605c3bf04063cdc6418f5107a6194c32585f30d021b3c05982f909e60e9c818455f8b5216ac2af4b3f95fa1b548a08b3f1bae428417283d718162c245878227091211347558e671d1e1c1c7984c0b82420034005845909ca3c0a59fcafd1bae1b548a083d705ca3c64605914121423d0459f4f19801a002c8898f039bae0f5c78184911e313bc62fe85c723a9302e58782271e860f5c850812105ca3da4778844d0a662c1c34584d91ed52d0e35786b70e0e195428d85591f7d2cfe1eb83b1089a1a2c747920b076e0de42008359167e2d0c1138c0a9ed711fc18791f69e87155c35786b70e0e195428d855903e93c665868f1916053d062468b0a9e330ef48c74f03a14224ec38e4eeda1161caa2abc3d9076e15742ab8eed03e93a4e1ea83b29cc30e4413e46d58daa2c441df8d3921420b948918d6918f231261df82e503fe38e4624910a9c970bc417f83489c731a0c35b8a7496a300fc2058686941303246ad46d59412123424886d516a210348508afd1a5634cc87c91f30d6e0e444a98a3c94131b5420690a11c722bf236ac6d518aa1b54390ca0915cd1b565a8840d04da1b547258121001a002c3908ef718ed04f630c813c8e432d44206826d0daa392c006800b14121c842448b0f22262c22390ca0916a2103413686d51c96428409082e51d1a39dc1dc872109ca2c3a725cb512142392c7308e93077a4634761c20315a13a9617292089d2710341728b0d077e43e489186b71aca254c5268e69872247ca730c40d214239841de8dd5231a12341018b0a9cc310346c48b0d091a38e2725ca0912122c3271cc3bf1d192d460648b511601))) (q (q (ReplayFast.packedGroup 6 0x33841118c0b161d0b461de82d08e2b19941de80f905ca35641ec910507661abc66985f701ff3dd407f8c5a8ccb03e46ab82e51b1e199470b8c5a8ccb057c1ec82270dce12ac52643479f023b5a07cc34701f202dc17286650a7a1174274815f16a2448c1e583b90e2a14b476b859d049a08c2332c0f902be0b9433288f3244a31d2479c15f05ca48941728b510796475c4998cdf007e0b944b1466581f2057c172920322450d1e07c840b007e0b94479866508ba13941a383b9077e3b5c49d81f712c22bea332c2e5068e19941df8b6892c705dc7f14665881600fc332493b89221174136893a8ccb09b4332496182be3d521a3c15f224503e607c834712c231ac231896308ba35941de8201177a194c32586811ce61b3c17d81671f6e129c622496389d2258c72683b9077a35942c28e3092c719544b18bbd1ac9258e32a8cd5044607c40fb8dcc92c303e41a38d4c92a30ef410084f3076646840f846098a7a420a1a3c34712a2182422e84ab18ea0ef40af82e51c9a447c50d4609868e254422d845d08c612ac1728609077a39147fb815f12c225ec5408e2a92c32a4c54b901b12c125461a382ef09d23afc255890912c625441dc8ed703ee279c62a4951895625424b1c4ab09d225441dc8ed71c6207dc2c1815f05ca279c5158cdb00763fdc4b18e5293cf057c172822303e2194c2e08ac50076276e7fb895a92a3057c1728e4d223e3fdc752895a9213242444dce4501e602dc2558149039231cc62a889b1435242607980b70956052430483bd1c8a07246c48cdf149a226e09a81b90f2918260af82e51c9a195488f8609207628aa304c15f1fee3a944df4347816e182429e834707d2420a1a3cc690c12117427482e5068e0ee476b8e3103ee160c352cd5519a6493c6a943478c1202dc17286a51aaa334c6a98223090e0d1a352c53d08ba13a42c180c903ee1a9410b871b87d214b2352c1f11e4a194c0cb86811965193e0fc91d08c13355c1de8cd318d20b4653c903a81f30b4407c8d691c8a356a168c0f905a21174327845b08ba118c304826d081a226c86483bd12710b46136840d01f203cc168841f0c9e139435282ed08b2085440e4701826a1e92352c53d09ca09b405b8d050446464c0fa83cb0ca614b42948e8f0b42432411883b9049a3b5a327c71b04da0b9432783bd1a2e088c8c9866f079600ec78f8a7a8c9f24241c98f1f224a0c22168c26d081a03cc1688e4505de3bdc10a881d084224ec71885891c510b4616884ab0c9e0ef4352822319bd1a961c68fa32325193e13690c9231a1a9435b865503ea088c51c820313cd1826255826d081a24248bb803b026a2b1c08583cb0c121c043278b86921309b486486a50d6e19540fa82231432242451c489b816e1ac435b8eaf0caa07d41118bdb1a123432168c26d12a2088c0fa86531d1e480c86440f985a2363416880f908b6117444d8e27196e2454711489b88b611740af82e511363a7c2558f1314a1226e70a8ca9122a384a168c0f908c60b4444d8e1f121232c244dc45d1aaa12ac44d83bd1b11226e3528a4a85a303e422e846301e60b4420f821511360ef47cb489b84da10341e4889a8e37327c4848e0685a311744ed84ab04da10340af82e50e360b424edd20305a1254662c89091a1903e607c8d8d01f209b4206895107720ef46c48e31127612242c48d8092a309b486486b70caa07d41118cdc8d4b09b4206803b144d03e607c83bf0d4a2c424a4c0b702be3a8c7328b2c8d4b03e41de83bf07721034136848d0d4a2d0449dc4e51dae38c40fb857703e6407c2b0488185de003a38dc69522ed1a96172826d091a3fac20683b9016e1a941e5870109ca1c4629e8ed70a5a14a41268be08e030ef4686855d230a00ec33246a5891a10340af888081f30b4407c8d6907960b946ad855d145239322aec38f061903e61688d6905a2057c07c871c8ab30e3c184434782be3a341a38e6685a3057c90840f987661adc0af82e5199612ac88f8a508193139487140c185a20304900855902be030416880c90d4a1c041df80f90aba445a07cc0f912920f541d986b70caa3ed40ff8e708adb0b94772455d98960efc454855d20ed09f62c184b6819309f416880c10e0230bc0648b3f07aa28c41df856c8cc30f542b6c56d23e511fe26c847e84fb09f416880c1222d09f635282d101823d1c2ac83bf04fa0b44060854b03fe38e48f991950bea18a432a8379016a02cc7ec81f103e640341428249043a0f3413880e90c061982352c2d10182320a31cc68b15c5156616880c122810b4685085590c720b4472b85590c720b445d48b168ab31a941df827d23e615641688121001a002c1bc8ebf226234da352c2d115f918e61688afd214218e41df82e5224634aa31cc2d10ab22bf41df90a11a6238e48f989531d4a0de451e89af07b60dcc92083171245156616885588bb7448c6b345c384062d121bbc4e718a10b462e1837705a20efc0af82e51721170e16883bf04fa47cc1bc85c306ee0484006800b1d7e40342e7c3d518ed170e78183778b860b440ff85cf077e09f4090800d00160ddc2ed83d51e520ecc86286ad061e0c5c2f78b428bb73afc670437785a207fc2e78167032e0ddc1df815f04fa0484006800b05ca4654891910b007600dc4948a43136a3afc78e8d6706b60f5479445c384fa) (ReplayFast.packedGroup 6 0xd641ab838d06b60bdc18786a5137235e489b86e3090e35da352c30b016e1a6c0fb81f10c9a192c2fb8e730186059406f81710066465c46f469b961a1a1e22b84531dae0faa332c5c713d227c47b3434785ca0d1c1e5913902be12bc01a85b51c7e27c4292cd7923ae24c2257c8e507fb475c52343478182088c03c82e502020efc1a3803513d10d1e111815f0cde16d434382630bee1004062813304cb046455d423799a602dc11182d1046e0f2c1ec82651c720ee46a88d5706ba356211bc223241e040207cc2ef0182003c25580f918d212ac66984ab04460d1c1fe8655046e38e21fec1f103fe2cc21a3c2d107b20f2c25580b7068e38e41dc83bf166a2cdc1aec45708a61c421a3c2230956099632a81f1048f07fc5804237877e2cc2080ce39218a1c242fe8655074e030c0f8824503fe0ff207cc4ab1aa20bbc060800f095631a466982d11aae12ac669822308ae114c05b80f907da08da07cccd3044601e460982e501f204041dc8e311dae07dc352902b0b06332a080c15f0e121c741ad8cb9199503e61c8835906aa10041ad83b70e121adc1dc8655068d01e603c80ff01f20c548fd894108162c0a07fc0790d1203e607c80790202336203cc07906ba0b94292803f04ca091c292826505ca00fc07c815f01fe16d46be8e3f159631da132c2e5095e09b4131826519c613a40af89fb19ba193e2cd8575084a15c2132c2e5095e0994134826d081600fc07c815f12c2239c89185b51f7a07dc34f83b9077e0ef471f82f30c562b2c7f1817d02f6083432b88bf0cd918ae6bf8d7b1c5635dc2748ae48a4b149466a45db852e09da292c0f91abe31ac5a38b0289ef160c2b7435d80f203e40af82e51a9a00fc20584af04d209946698d51119a232c4b08fe316b6448c5a8824302f60d745aa44a982be12a2257c40b007e057c5a885b90a4a3a8a1b2c1ff166d0d4622f8ecc836b0c840c290aa80a7014c00f41038076290203cc079020606d41b281bb06a10d96722838f05ca0d4401b8ce119ba269462984871fbe336a1a8c2e5048f316c67041b599a6040e03c80f905ca03fc6be8c77168e2c3a03cc10300f23152081c1b500f203e417281030956091c1b2835102be16d471f83d3943627c46394247848e0d4601d8a1a820701e40da889b05de3afc1728079048e00ec01b82e518f22fa4081424790fa19ba0dacc6900f303e41728079048e0d4425581b506ca28ac8b686b70e0a00ec227815f05ca3a8c732895119be117c66e90a519b50d96255844f06c906d6255844f01f20b440da8365871a166c87784cf03c2071416c82c3057a431c27b91ae836b0b940af8365159605e43188e3f1fc62b14755803b036a292c22f848714910d967158a47150225ea1a8ccd300f203e4172822305a212bc49c88cd1196277c1348265159605e4318862b0c5e3f8c7f385fb0d023a3c7398e65020a066c1a88365076a05941e9864e80f30bbc12384e90bb63afc25586651c8a1a6c03c81bb807628aa03cc0f3016e12ac0a484eb0392152c0af82e5118a28ac66e813522da42942e085b91caa1e5471c8cdb0ca6179c0dd84bb0772160c03c87a70a1215ec0fb87331ca607c40f9821b22951a6e12385db05de242475f4665895603e41728665007600dc4ed466582be3f8c2e081790c62291c4f88e451af1176e66980f91aa216f65a38b00848f03e417285bd048e338c17280f90e42091e1238d7f02f23f8c01d84ab14a1091e111826d048e464c0fa83cb0c9a157471f8acb148d16f607c8d5b04da334c257c22303ea476c6a84499864e24da081ce1b18d20e3c50d40f9820603e408082e5164e3382080c2e50201040e07c815f05ca30a40808cd505ca03e40808103123648ac573410385ca03e42578499020200dc4d2803b1456230c46284e508ba0f5c231801518aa040c1dc8ed703ee2aac2fe86290caa05940b3835103e6074c10d821f04ca061a24cc4e508ba16f41dc8e311dae07dc2c289488207025c00883d721761c2486286ad06b60c3c7398f1d200e00c2080c3d70446040c24c810502023fc2081c22307ae057c7518687020619ba257c0f907ae176c25783bd157a48b42de86af0d6e199448d44af895e0b940af8c2907ae1a6c1de8abd245a16f435786b70cca247a34dc2e502be30a44a2922b1681176e17280f902be30a41eb85db1aca0ef455e85bd0d5e1adc66a86658bee195411183508bb7176c25783d7077a2af448085bd0d5e1ab435b835b007617dc739865506a2088c4d28a2b1e3a065c7b18c5486a30d440fa44af99be0f5c11184af09321004080910f06b112be83b868d0d6e12ba2edc037233216f2257c3d70d55091e0af869a81f312bc07c82e50cca091c1ec80ff0bb62d4466a45db81fe057c1ec82270dce12ac51540ff87b2057c4cf8c5b0ca63efc07f81050bee1abc1db4247816e08d4670845d02be0b9438a8d670bb600fc47383b912c219bc34f81f704da0bcc6c982471b091c5611182ed01e602dc38a8d931dfa12ac0a48a4f026a1e6238ac22302be103413691930d2a0f2c2ae8a4e8ccb12bc07c80b7046a0fb46ac83d9044e20348c9880b1dfa356a257c7150cca0ef407c846305ca12bc47985db07b2089c79b8b0291e70ef40af82e511e60f64113910507661c2437386af06b617dc86080ff1455176e0af85da91e7)) (q (ReplayFast.packedGroup 6 0xbc419c871c87a709943fd43ab999e099462a43779712333c670823517060f64405418999ae10a4668818906bb212c169c3bf15cd0b4610a8279057e0452167cccf0016098c1368247822e300a0c4c18919aa10a42298457030e10bc280850904b2335c204840b19c6300c7978273041d0626214824719ae31541b7837103110ad614a820e84cb07fc573424799a20d6c66b83cb1e522b9a122c26308ae15dc2aa857319c508361368ce2836f333c22b800b049a096412b880b01b614b45c14189934a06b466d81a10f9e1f241d787cc830f33441098ccf18aa337c100815d07921fca0bec1671e0226920aec15d19bd05ee33c86f482bb0f14573413ba0aa0bda07ccd4503723342061c15d006a2ae205fc0351479000e061868905ca030c111815d01f225840018ea30cde3f8c25482810bf205e40bd817d055602fc45f866d1c72195c1de83bf041903e606180f91c8a16f463440f9818603e48f783bd230638e41e980ff871e31a207cc2e50186088c07f815d01f231a46098d57159618bc71f8e651d5607d4665909d04c610748868d5281f30b9406180ff02ba03e425581870dc604ec5f68a1b06ba057a09dc2e502ba030c3718487091a04ea0c3c5c715960f4a09dc22302f22d1c8b88b0d16222c240fb810188be0dda07cc0c318e62d1c58540eb871e3f82071c3912305030e06181890201030e111810107ae18cc07f80f905ca057417782d1036e2aac2fe85c70caa000c06180c51c7a07c40fa8245026606c403881fb13d202241bc83910b6e038c1dd80ea8203040409d8e4518d104ee080813b18d1057e01a8994827704ec1df815e827704ec1de815f89560f4c726413b81f2088c07f82e502ba0cc456e84ab07a6286c35b870f0dc639341dd813b07b2057c2ab851b0a3210ec20a86c90d8a19a433385c90e7214ec16782d30b2e09c4832413b800e0bbc63b8eff18e9040611181b7020239145804101844603e40db82d1000e03fc172815d066204040bb824702da45c47f18fe70c6218bc71f85c703ee07ec2ea85fb0d023a3c7328eab1c7207d41dc8b0b091a121c715813b07960f64255830b030e0c3c01a82f7003e0eac8a6863f06d5061e5238a4d2132293a09dc0c5076e0ab421e8b648203088c0db82d1000e03fc177810101c60f2c1ec8187095604ea0dbc1ff077e29f209dc2d1000e088c172815d13d23a143178e3f0b8e39947558e39161e07c42468487077207dc715830b0c561a6c24c410185de03fc16880e304460b940ae8101077e0eec1328069036e04ec15a8f2522e20a0c0ba80ea856b07ec0fc80ea8277001c17785f90bee17ec73b86af091a0edc2c984010c3a061a075c0c3018a03ac15685ff0c32197409d8271087a123478741b784463a240fa81b70c9605d40fc861e84cb088c0ae833104ca27a474286310c5e38fc2fd8e8f1cca3aac06283b703e21234156843d03f62d92132c00704460bbc7338e890ca212342438401037229447158a49149a3afc27385a681c7001c1728d891af23bfc6c58b0b077e038a0dbc22303ea194432681b70bee030c06280eb087a3c1409d40f981f206241eb82e504ca12e431b8aab044605742fe85c70caa000c06180c5017e38f40b681f104920ad403881cf03f606f432188ab0cd518de132822307ae0e4455585fd0b8e408c062418987ae088c07f80c1155617f42e386550186031405f8e3d02da07c40fa824902660ad40e78263050222fc5f685d9023218dc20081890f2b0c5c4a043d38b8e0f4a132c3d7044603fc06082e50f2a2aac2fe85c70caa031471e81f103ea04cc0d881ff04c602241bc908908020992319c31702ee18ca3cac79507ae088c0ae8aab0bfa171c00180c51c7a01c4525479587ae088c74a8aab0caa07c439bc1ff13d11c860ae87368e2b0ba4627471185d2328a385c2e70b811b9e17488e68dcb0b9c89646a58b523b3a34dc2ef1d7d1a1e7058c468ccb16ac37240c988ba0322292c45d1c6112be01e91e8871b116c8ac423780223d6a07cc0f918d201e4172823682bf057c1ec8ef122390d76243848d18e2384463c423797da391463984ab143606e42548035071a265207cc0f9046e391417780c1001e12ac0bb801503920d745238d79032606e43d5435d82ee088c8b881f7040207fc25783d906ba0ee457a8e4c895f0bbc060800f08ae114c111817722e207fc10081f7161a3734587435d85de030400784ab016e199435b8683076e10041ab835b05ee0c3c34d830a868f00d4526424782ee088c8b8820105de01e41728d511aae061c3858efd199508de07c822302ee091c8b841879aa2356477f8d5681f3061c62a818701f20bbc060800f00f231a41118bed121631bc50d91d71c8a0f2c0e483d318e618c40dc8e8f0ca21f6c1db8263212e100408c418781f20bbc060800f046e0d1c17780c1001e01e46018a2b030e0e344d2418799b2246c8eb88c3118a02dc0af82e5006a000c2d885c11c9a39cc32983b9077a337c34381f71ca607c40b28199033a086c10f8186868f0bbc060800f016e088c1688347079644e41ae438d8832465a1aec1c902be0b94257852503723a143ed862f1c7e171c11a8e651d5639340f88487091a0ee40fb862b06ba475c4994347868e088c08083b9077e0bbc060800f05a2088c0af82e50cca1adc34183b70802) (q (ReplayFast.packedGroup 6 0x1a32413c6990b71202e1c083008fef14fc31347db85ca0f1434446358c6a0f1476e82fa83af42840eb47aba142418a1d5d0a107551e768508e6c82f742840bd4799a14228d22b6d0a10ad91d8685088a88ebf42847524741a14246f239dd0a120a11c7685090388177428405d4717a142469238ad0a116651c468508ba88e17428438a46f5a1423752373d0a121491b8e8508e9a8db342848c546c9a1421c42362d0a11339119e8508466876342841d846c3a142266a353d0a11ca51a568508f7c8d2342844a94689a1423a6233cd0a10e1519be85086e68a6b428429a4669a1423da2333d0a122a9197e85091b08cbb428472a465ba1423d3a32bd0a11cbd19468508e8c897b428425e4649a14241ea320d0a1209118fe85090128c6f42847ca462fa1421a422dad0a10b6916c685085b08b7342842dc462ba1423a8a30ed0a10dc517fe8508e768bfb428436c444da14211322fbd0a11d5517068508e4e8b7b428486d45a7a1421a522c9c3170aad159e27491b88aaf42847c1453fa142170228cd0a10e2d145685086830cfe1a0432a86e1089a07cc2a984f489ff030466844f981822bfa24dc2d7041d126616280db0291125e1478285111911fe19984158ce21b0c20a44718ebe1d8400743d38f361e74007405b80b63c2a083c40b020d0ea614f820e83af418c8d5415b85ce05e40ad83151fb6421c1e983010d0a391c739816505121b9402681d7067a3aaa0ebc3a903ae0dac353864103450f4e7ed84a5210d0f36126887887570bac2e04377884244321aec7071c7e391c1ea82251ebe3e9a169c3d5123109be13782cf859e102c2068de4859f37bc2078dde84df310c61b84091869091e1228c0117ea10245f942459d8a103c2068caa845b08b46908c09081e3442116c22d081a1024603422d997a30320aec15d19f234041e08aea836f095c06b41878cbe09ba0c0c14b010505f614082430cd50566324873a815707b404e40218ba205dc055802081df116c23f404b82b646fa015c18102c9006600c84210032100401583cb19ae0edc3568e73084a0eac00c8c55084e108c169402b875600640c38c5508ae001c0ac845319ae0bac12280ef19a60c2c213830f084610940be8cd10a02059c3138e730d020bdc0db832f0056018c4d28e53008e012c3a041b782b2114c23b84b119b61b6424d849710dd03be077837919ae00642008187036e08b47508ce0845b109429241b785fa3364194824681df091466b83ab061a334c1168b8907ae1fdc0db80ee845b335c00c8401059e02dc1868cd3199e002c22b8cd70756061c35786ad0d6e1b443838e5b0caa07cc0f88217055203741ae850d0a5a14cc29e8cd906ee0f341e8822d048f091c6688315105108b662a801911862314187842308e20d540c18cd119aa08b47c8865b21990dde123884686bb115c66b8019030e114c67083d506ba163c8b285150ace3e621aec3ab0fee098c0c3845710c2143c42e84fb10be15c42a78ce2859f0ed4123c24719ad091666b82cf048a0064573820f222a0a7c150842302fa33441df87c8859f0eac3f9824795ce0efc66842458016115c66b818708a6091c283853f04a60912123c4570016093412c852d048b036c1bb418980720d841a6401995ce0b3c6718c55199e07fc122818906ae33540c3801904c63ee488687f119b60d7c6684019803217cc3298c5521ca333a00ccc55199e07fc12283b9016a091c73a8187048a315466781ff0236062400c84ff05a7059c0becc55000e114c0cb8067096e2afa00cc2cf19c6315466781ff003206241ab8cd5030e115c00384530a061fc42c18cdb06c605f2123c11b05a6002c13180fd048d0b3e62a8ccf03fe09141dc835d0be2399405a82cf03e50d760c4835719aa124417481591ced0b4e66882d319c6061c1228c55199e2b9c0ff87fb09fe062441a83b906ae3354229835f19b612dc0cb829d222a059c16c862704f217cc40e80b5059f046c16742d3830e091462a8ccf15ce07fc3fd83b91f72098c7f48cd6848b00640c4835719aa061c22b84530a02334466b82d306be336c2c18ce308120d7200cc189030e333c00c830f19a20f4c0fb84fb093220d441d82f7048a3a5a24cc3d304b2061c27d818908a633441ab8cd506be336c88a84b687a7115c24c8cd70312114c668835719aa061c6678c550a1213e41af8cdb0b06338c20483d289f31264169ccd703123344169882e893306240c38ccf18aa13f424c82650fe112660c384fd09f22b9c1dc818906ae33546678c5503fe1fec401824519ae102420581f30ca6192c2f98e73016a41140b3401999ae12641e58cd100320b4c1d9401983120d5c66a80190812338c28c8ce109320f2c29982e9030e115c0ac86af1d161c1c73b85150916163c27b8cda8033333c24c83cb18aa001c0c4845319a20d5c66a818709d60edc41a882d0d5a0bc41b0835f1ce6212c4d28cdb09f213f425b886b0ff6065c0ff81630cca05c43c4805b00621d4c00c891a8a3312641e5818919a20d5c66a82e9030e056429e8cd90a320edc41686b71d1e0c543888cd313fe0c2228cc187093214840c48cd106ae335422b81590812338c2b7858319b627bc5734499831233441ab8cd5030e05641858cd719a61264670853d19b20c54416882706760ce4828449982b20f5442c882b1066) (ReplayFast.packedGroup 6 0x1c9c39886430c2e01f42518837092e049c09480f5050a1e7c8a890732172138c270880700d211e425c84c305521ecc3ee81d30379125e0d08c6d18ce2fb43888c6a80fb1a1c11c80f50f3e42e403489bb048a1d2c03e87dd039a0aac6b08d6d13de06f223fc45303b2005c25b80070752019c0aa8435094e11fc20b8229137511fe2538155002e0ea400381d900ce114c25b843507f6361c24b89bb0452106411c826d1a6111a622b857108d211fa24bc4a50ef511fe40a883d0a9e361c4e181a118f111a625384a50f1e1dec2a78d8687f70a5400b815508ae114c54d82128753115c00b815508a6084c280825907510fde4d889af06be09b44da841913090cbe13589ae813b1f14028836906c61d1404e90bf1a7908e60508bf8844310041ac85a50722130404e814d10421d243cd83ad009e1c6200bc213084a10bc0aa84330542076427d85890b0a005c10740a1930a068460d4017800e019c1ab800b05b20b8411c825504ae093413c8117002e1f3c3b4884b106a1e24054805512e225dc1af896e802f001c0338247045a005c3b9878b0ede1d5c3bc877b0b5a074c0bb817905520a0c768822b1de5005e137801701420054110832f07f620e43b18497102a03f41fb43fb80aa0d841b4875b01522cf2197c7c900aa20ba110c221065e205c07e898f1312262c5dd8992865f002c00380a9077e11c407e898a802f08b41238007005a005c3a2874b0e9a1cfc3a1828f00aa05dc365401784de08b4123824504420cbc40b87650f6a03f400b88dc865f02a41df875902ee2382142c82f01521d8a122c04f00a21f12110c97112fa103c4b241d98426088421784330b120762110c29d02aa115c2298a9a8353114c0d481ac82ab114c214842b0442010c0aa81ad053a06a625881e7035108863898421085a10ac21488e903ee001c2298221042612dc25884eb09fa065c88a829d03ce0b6411c825504ae09340d48063048a1e243c687570ede1e2c3bc83fb07fe15ec39685c90c06459c29d850d0a22118c23487870efa0fac19780b7002a03a2122c4eb08ae002c0a9876d0a1e20ec43588710b5a0ffc122827704f203cc08a854b08fe15ba122c8130f7a21ac0a9800b1e5e045c4118245048e08b414282a9024e05cc2e6450f89d60a4c2c0872d0e62172430b812701e609dc7978245101e219c8b3850d0a1e168c436424581fa03ec122873d0d4d1db600580070ed21db414985810e62185c09380f301fa09dc2384713885a10a424a871303b307640d6447f88fe14dc42247d58a961554123822d02ee1eba29bc07f09820e6223fc439073e11fa1fdc54b0aaa09e43bd4221885a10a44dd81d9800e018c490806682ab055421487c50e26114c21584b7044223a4229842b085212dc38981550f8a07641dc81f71bc2059c31386250be61a0473282f90426114c2158429096e23a43898db71a2610b40aa87730fae0a4c1dc81f709d613f42c08b3d0faa1cb405983fb1f6a172429b4713885a055421587d708521f1422984b7000e019c21088e909421f4c8a884e10e262a061b483631a7921be13181168e2726d43eb84a10fa61f3c22b835f0666274c3e38409098215bc4ec415582aa084a232c48b0e821bf463442299ac208861b08d4283b332541b08cae82ab114c2158429096e001c21680670842002c0ec8155052a3cbc08b8229044220ec435882300aa03f44c742219376015441a8221102908a63c4878d0ef608862aa8d8682ab076427e84eb08a610ac21484b7085a083c11c825504ae0934232878d0f161dbc3ab87790b560a442c081d302aa1cb43998f230b92459c114822119dd1196107825503b2454427e84eb08a610ac21484b7000e10b40338421051e21bc4dd8055106a20e438987b308c61194271883690df20ec252c055137507668a884fd09d6114c2158429096e001c216806703b20a3c540883b10e20154252886f09c6118c5508295041e0b6411c825704ee1db407983ff024e3b6429d4aa1884210ac4358429107610b4474800b1e5e045c411826f01fa0d7c4c44a81885210ac21681d9051e454427e84eb08a612dc0038067084223a400584a7094620d441c883709c6118c38982951e5e045c40a82470aaa03f40d089928e27083c16c823904ae1d8c1ff87130a96155413c881483b31e34253877e812b076404a4a7d827e036253dc00b013e116214cc115053209e253cce3d1d52031253ac4e923e928e62c48508946b102432448979e362a8444b4a318c5e32ea514c03d07022522513c03d1b5528960908c66943312442048eb693ff0b9417d89fb9cb617f24f7c48f13cf102c31f49df827e3c4406c825101e10d3e174834e93b7122c32e499f9b8638324cec89b24151a5e34b80c493370c542ab497b85ca0d6c3444963890e113213ec45f04f9254e1728daa9293124484d434f86f20d3a4a2c6290c3925061879056927713a4296493986be18da37fc03909161bfa48fc3bf218924660bb816492130f2c44648cb85ce232c0b548f38706239e2478b60919b0efc2f148cb8a7e18c2446c2eb111922ae74585fe915314fc878489b9c8e17da446c82b076d21ee0ff8e7c90f314fc7a9486183fe3e12413c2e7104d21760bb923a908f0ef4805483382ee05aa416c3cb1e6920ae6d586b6904f36ac43d434f904e0d3a414c3011b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc401845700161fb42b9809c825335c46c1801708ae114c09488e9085210ac21684211aca12dc3bb87fb0812013c2b98d908253005c3f9811da332351a027c457052e02f42b782c1009d03ee229820b014e02b43b28429084212dc3b68043035103de07b81ff0416373a07bcb5704022c6a07ac0f503fe390a07acb1d04022d7a072cb2104022da2027c27701e6013a05ec00b05a102ae193914880a30a5c08b404f802e1fc440182930a9609cc82286770f7e1cc40d486170086049a00bc45708a6055400b82130a020964028826b009d01f63de85390edd013e0288423075201f405580f5009e15543c480bd04da047457e40bd80a2108c0aa80ab01ea013c2aa884b07521e2403e800b0452045c0f6821309d6305c05e84950a720efc60840bd80860282027c0f50752014421181ed045201f405580bd01f6010c0058117103a1dec027874901ee03941b780a181422fb207bc81d0016001c207840d023a03dc1e990b900fe0d6459c40f587520144211822900fa002c08b8c2301ea07b40558291042613ac2be873300160ea402884230452045c03e8c230b5607dc00c88d71a7231e4134819903a503ee00581170f1e21b441280fd0aaa308a05ec0ab075201442118229017a153c2a6881c817b07b405582910b5601f400583a900a2108c114811708ae005c0aa84530426140412c84eb03b215f439387330e6a308c05e80f58ef6047458840bd88ae114c28082af0032235c69c8c791aea06640d080bd1e46361c3c481750966013c3dc875308f207a205ec2af08ae114c21d80fd0b2a1e0c11283af1b4d02ae00583a900a2108c1148117002e1e34411886b01fa02ac439855b184502ae00b815510a60144211886b00160ea4114811708ae208c3c680fd182e0ebc42f84530426140412c85210936168a03ec00b075201442118229022e07b422b801702aa114c109850101561e34429882310d60a3c07e8127182e01f43078405075e156c30c885f10e614841f585a322ca02dc15381390f4d02ae1d48051084608a40aa80bd0156205c42580fd0aaa01f205ec3a900a2108c114877b0f12155403e89c306e236746ba407d80160ea40288423045201f2055c1ed052201442118457002e055422982130a02096407d80ab041e0b5c09485550a9e1e8c43682ad01ea168c09385210a46183c42c880f0c32110c05e81388253115c00b815508a6084c280825901f602ac10782d703da0a441d48051084608a440e879b0a9a10f407b8825024e168c307850d0a42148c35a8819100a0ebc05e83ef07c1039660a8409182d02ae07d81ed0522002c1d48051084608a408b8457002e055422982130a02096427581d9000e454410782d7029a052c05b822101560dc4142818f01ca1804758812702520c8c16a40e581ca15543b482490f710c8e07e826d0ed202a457e40e58016001c40e84710f5e1f5434940ab8522002c00383230c26185c07286030e6200542c0818f092a02ac76084710f5e092605483f90492039a191c00b000e049c0948ec105ab02a423840e58522002c00386130c2e180c3988581092a02ac760847101520fe4072422180160ea402884230452045c22b801702aa114c109850104b2083c16b814b029a07b414884eb03b203c406682850442049c0558617092a451a110c457002e055422982130a02096410782d722a203ec0f682910b56002c1d48051084608a408b8ec1103a20642a6840f081a0fbc412822113b903ee0f682910b56002c1d48051084608a408b8457002e055422982130a02096427581d921c21c9c39687310e521ad436086b90c2e049c09480a9041e0b5c07d881d0ed203d407887a3029a270c142c0070dbd03ee0a9800b000e03ec07e80f708e20f4c8b080cd016e206421b83af07de19c41ef84111a420f1c1bd83110dc907b602884230752005c0ec87d7050a07b215acef921c108a60058228850b005c028845702aa114c109850104b209ae15a912883db002c0f687c104530a5416841ed8f9e1dcc0058263013b03f42aa807d822e308a028c3a9002e07640aa800708a610d403384b707f601f43e287d70ee61f0413580510e8a08a425087d303da027427042298452350c1b08d311b0e35841368419183508a620b8a81045109ae0ec801700fa1f5c1d4877305260fec3e081550f921f1422984b7000e019c21a84570426140412c84eb04d6152c2b890e10e5a1cc43478617024e04a407a89bb01521e4c25091510eb61f4c27184e122c203c40668477098200543e687c30f8e0bfc191426b84d626ea03ec3fb08a6076400b84b7000e0ea40338155086a01f43c6883b104601544dd8245082e09ae1fb89c2848b26c41af89b4815702844c1407d87f6114c0ec8017096e001c1d48067042613ac0fb829108fe1dfc40a807d015616044dd8d870e66054c14885ab003231c4698819904d6074e7918175043245c2055c07d07f611fc40a83a90efe055400b8213000e07640338453096e11a414885ab08ae140400584a3106e074c12281a10e96319463c81ed015609b42718bed0a7a044c0a185a283a720544e1832f0efe054c0058019132a26bc0cd826d0142049c089861722ca0b542918219100d01f61fd847f102a0ea43bf8155002e084c275800703b2019c22984b7086a11a414884570a02152c20b841b21c2) (ReplayFast.packedGroup 6 0x46c876811682a70c9c49241518162234a083c15302a2041a1f0c491146902c605888c6867312441c08a34816322dc1df80b10be219fc17d835b016217bc35685f5077e1c741da833908020d5c46740b1877e02c21efd0ef099e07848a942bb85760b140894055862a01521e9c3151f4d0f3672c8e331e210d066a98d4d1a9e304c6ab83411a750f1e7e8841f01022a521d6c1ff1b8a0efc6d0428b852a0f32092c0a705160fcc308812487531384240437b85d616d21acc82b07650cce20583b5007e0bac415432f840627947da432383e2227c72442d585d220aa168c2d705be071215cc431022901be037816a856b0c648dd8f4485230ca4019428f8922364209dc31702ee04ea146c48b06be1b0a142cfe113fa32e2139c68b0d020c0483482f684d713cc36785fc80df01bc00f4269859a052a0dfc59b099505667598159037d092616585a2848b12c488884b4847b08947f2423985360b8a04ac4d70bda0252114c0390d1102a605380a90fe908861d78437225d07b6065814a83b3004478e82a300c502561d68094835b31a46a981a1136506a6204863e8333136426441298ac617fa057c45b015d049e39c861b057103f61128b7281f704fc06b40bd976a0f545dc409d9b520c641908d9480fb2e3c5cd83d51725015644d8300809f0c5c0104019862a35f200bc2e90cb9002e24c814c800f005c003842b08a610a402a800b096e23a41dc807d003231ac6368c7118ce0ba401c836308c9001e00b842900aa002c003842d00ce01f44ca400b802e23a4216842b0852108402784570016001c22980fb052e02f424a84b10352152c2b7804300c60b0413b80f3022a027429b80fd0f021e343bf833308720a3455a40fd813a005c2158429009e0a2c09386150c2e1a8c398867710762114199839f06d5027600b842d08561084027886b0f120a3483a4055802e23a4216842b084201f422b800b022e15cc07e881d03b231941368bec802f01f400b842f084a10cc1ab812903d2212c02a87c9054a02742c381ed03590276005822080ab005c217807d000e10cc09481e9105e1e0c0cb805500ce0272094c00b002e10942178357086601f42c281990b1607b405e81ad022e091c3c488350f9e207402a824504723b046c3409d9346013c03e89670406265a00bc457002e114c284804f00fa31947618c74809f01f400b8129009e10c421387f106ae319c1af8c6a809f005c03e804f0fe62b4411e8c66809f08a400b8421009e027211ec22900fa005c22b845307720f142848c74845301f400b800b085e1094215843306ae1fec3f981e90b0a162c110c247017a045a0f4cf49192232fc1e28ada83b3322c43e8c00809f005c216877708521084401845303b2125402784b683b3005c216877708521fc403e800701f61efc03384a700aa268207dc007035a0a5c07d40fd88ae002c08b8573048d01f60ec80fd00fa125400b842f084a07b43f88357035a1efc0d0824483b303f400b845708a607643f884290a121fcc08ec18f023a35c20ecc01701fa200c03e849508ae114c25084a70ffe1efc0f384e303560a8c14b809d084214243f981d923320bc43f78477100213b46b841d9831e351a07ec1e90442076407e81ff03f6080403e801708ae114c6918509077210b457f8b0506be2eec2bc883b034e1dfa0f4c1d901fa07fc03e8495085e07b40f4896a83b303f40ff81d9085e10941ab8b0283b303f40ff801708ae114c58188e903b1088607e801708ae114c21481d98a12348a0d3c2b5024903f60ec80fd034e10bc11040fd8452076407e8221884a0d5c69540fd802e1fc403e849508ae114c40184a1094e1ffc3df81e703560a8c14b80fd084208820f2d0a71a69076603e8495002e076411487f103ca0d8c3df89af094e07b44014229802e115c229842f0852088669685090fe634d41e08afc83cb12540d6801708ae114c3f881ed06be200c25087ff03ce06ac151829701fa108428487f3162636841e08d9881fb1fb43bb880308ae002c3fd81170ae603f42aa8c3083b301f40ec81e5135e07a624a81a106c6440a0f2c1d900fa125422b800703da07a41dc8421085a019c03181e503560a5c2b98d390e2e34b20f6c0070866019c03182a523e107a60ec845300fa005c22b8afd0a12082c6d0835f105e0efc6e241d9802e115c229842f08522bf428489cc834f2bf4105801708ae114c69a8c5f1a5504e620b835681f747c4031407d83b21084216842b085223a41dc81290032005c22b800b08a604e425884b703ce03ec0ff82011a462c0c2818aff160a069c0d4804303d2102c2048abb1622045c13a825d0a8601f40bc8b0683d31e24332886a834f002c14b81a71e5e045c4b58b1115760d84248823c81f7114c0ec842b085204a409c84b7084223a41dc845715fa34ac69687171a7215cc14b81d90842115c21588e91a5604a41058d351a5a0ee400b87171a7215cc2b782c108a6140c21484b70962079c216801905c6097412f854301f634bc0bc876e83b304a409c81991a4647120ccc01708ae114c51c41399dd234c2094c01702721fcc22b8453033204a42848589161235b41df8d4283a7349c6a5826d1821066600b81390fe6063e4ba8d3f02ab0f0457f4139802e001c2298429085610b421087f10eee027402787bf096e019c252409d8ff6)) (q (ReplayFast.packedGroup 6 0xf3e5c680a318090c2e61d80a3179909be7228d44813f1cb4367873105d6048404f826f191a1c9c1858743168e12f401d874a84df0c2c3a1873105d602ec090826f192e1c9c5a384bd179e00ec338426f8e623914137872706161d0c17581210d6a00f425e8c9b065e276c6e9426f9c8a0c2c3a1873105d6048413787270d6a00f425e83cf01e619745f8848b1ba6080c4b043cf86161d0c01e872702420f3c18683790c920f842458dd3193a3d2c10190f50c9d1ad618587430176048435a8179168e3f645e38627014614fc01d8c3484df391405d81210e4e1b5c35a8179168e3f945e3821701460f9475a826e8daf1c9c18587430e620bac090803d08161b5c5f884bd82f212f236bc72702422d1c6334671814630f2333c0bb0242027c5e28bcf1c8a2f1a326c48b16c1155620d8898817702ec39844bd8e823f6205dc72d0e4e0c2c3a181210aaa193466884870df20bac1858743024206e4756861d0b8e27c456086670e9a2dd405d8cc50d1e12f41bc8a9920de378a333c12102f22fbc347464d9bd6374c82981b902f22b0c80b455586161d0c09085551ea2193471f8e8519a11556090844f0aaa085c1e082030242113c33386b70e0a0ecc27983cb0a6614442968d488ccf123c37c84b90242171c6338cd11bd2116c3384555842e0f0410182eb0cce18742ff8a830802195437083cb03e613d427982630aee155429985110dad10f63a28d4486171b3c39886f9144a1d2421e848b061605e43a482e90e4e1cb438ec9451fb10c2e21e8a250e921a3c38e873d0e4e054e174848b0c3a18a409083c1202a2a0c0bb83cb02a60c2a39ec68f08ba048461f80a30e522f4238ec7490e7a10f6512874902421d5c3ac81790ec6117c3ad871d014645ec24d87270e2e10f480a875317aa2f4c31484010e1622645e7471d82422ab43ac81790e9240dc5b7871d0e4e089480a8c410c5227b43858c3c8ec71d6423181211876118405184eb22f61d6e3938b470e591d66090868f08b630ec051872917991d5e090875719921a3a3abca2502f21d2420581210e4e413c3a9d23917651d360908bf08e97048404f8bc5014630ca25ac48b06c612d23a4c6f90956048469e474585d6123c05d4743824228fa3a0d11b0c4d1cfe01f80168e7b122c360473985d214fc36447338242351235cc12117e21ae463d4731824234fa396c1211a4d1ca609086b91a4d193e227864e8e4f048457f471da28a3d8238cc2251f511c4e174848b0c391be6090809f1a75172611185c88dab068435346b98d72088c367c12119a11ae60908d3f0d721a3c090809f08ba1b3c6a38f610ca617cc57f82010782392449246cf88ba348c69d811d105a475a365c2bf01051b063378bfa8d731a3c22e812119221ae44868c9915aa07a410183228d73048422e8c99013e32348eb83cb1e6e2b5235acc971c8a323a349c62b0be23922347c1211a811a2601e853e8b0310242c040f981f228fa27dc35f0e560bdc1dc830f09f51a1e1dc825902390d4600382ed06a119de3ed8b048ce3350469e817909563ff451f42b783b6077c8f54159856e0562110c3ef04411966173882886ef0ddc12c423f847e19620bdc2e902f5115e27584568cd3122c81e432f87820cba0d4c4910351199605189de8cbf0ba45a841a78526069a083c03f020d18fe17389628c730bbc77b461b89ca329230cc45d13f107b616281ec8c2f028c53e4615801a29ea309c45d213118461c983088c1f139c5fe460585d2197a300c2e70e8117b629e84e508ba140415090988b9b0f5c334435985d60d622e4c2271a0516a61f485308b2b030469e458b83423dca2c4c20f0a0d160645583b68afb06845244447862e0c5404a4127824e111a1d6c20b075915ee0d08d8089ab1be426a445788ae0f041e28d988af30efc3cc45738402211a2b8c223044a21fa29dc53b1b5a2c5463e4563a22a140a125cf1702c5065612581948ab736bc1eb8dc680fb01f42ad8d0f07ae347a2adc3d907ba341a05ec225045602f22a7cbe7044a2ee22a6c17f18dd150e36a866a8a7714ec0ff8201166914ee4fa8ad68a7300f4695453785d60eac7f7452383fe2c12251c2cb057a15c220cc4a3146509f615f8111029909662c1845f09ce140420c8259222a09f2208c2ed07d109f613e842308be160c273850108221062251ca13145a280c03c8a2e88d311a42518ad08a43117c287c4e708b1104612c8411221a0b0414a915105c51166003845889fb11c449f8179123906560ca83ff0c0a039a27dc5251cd644d227bc2e5105113b6205865689c3004476444d78d023a3c2df44c185ca0c543618639089912d601f89e68303025c0c044a783ce44ca252c5831de9128e0bb818515e1126655284991565126e24d8ab117a20efc5f2449b89362aa41e28bc889370f04919449987aa2aa224bc2ed05de01fc1cb44818ffa207c0f7881088ff07fc1058bbe83d707ac0c84471921a324c0bf8c5688d323d447688ea8893097c2a3436d87ea1124351836c88cb05dc0bc892c88af2c6458f83bd16250abe56d8b4d04022c620bec5a9055e411c0be4443807218fa21ec20b1eb205e49188704887700e400b4439862a424a21ac315123d1066273845f15c9105e17585fc8823139c27b440585d626721fdc2e708990fe634586c887ef278449843f3816a) (ReplayFast.packedGroup 6 0x122c49c446b86ee160c22f82770bb60a5425982e70a06134433d853308d5212e29f8652908b08043534557862a3cac32c83350aad20f601e865c907700f4795483986f20c3c37748379da617da41ac1710f1d20be247873a905b14fc313482ba3ce1132414ce3f1c8e166c0b6816b042e06c475a8e33099d2096314861c9047391c2fb48218a7e331a40ec1ff0ed9206610083bd1fd1205e0bb8208867300f419c48159d1618aa409ce5b0bf9203e29f86308e4f1f34341467183421a9a229c3bf15750c6e1f291490e4e420c117845285cb0b9418d44ef85ca13ba02ac2e500a900961728670800f001c01243cf85ca0f3a25ec2e50979201e172923a8e3b0b9438e40bb85ca02ea349c2e50d250486172812089c3001c2704805800e4042401c007209508a6172822882530b940944639800e18e2400c2e510f11456172851483af0b940eb47ab85ca1eaa2d3c2e50b4d12a617284a8867f0b9419f47ff85ca25823fdc0071101030e17280c28d37001c34d47f785ca23da3f9c2e516f11b9e17286e68c5b0b9431642f585ca0bd2353c2e50d4d1fc617291428acb001c2b247ef85ca45b23f6c0071dc51f760038f148faf001c75d47d585ca45aa320c2e50c811f4e172911a8f9f001c77045b585ca16d22d8c2e50b6116e617285b88c570b94315461d85ca18722ffc2e50bfd17f617285fc889b0b9422645f785ca17da3e6c2e51b551f261728ed48f8f001c77f400f800e003a3e2c2e51ccd1f0e1728e808f830ee41de8259183d1efe18a8f911fb619ec1bc86d11f5a43ba3dec15b1d4d11d61f2914908ea420a3dcc1f701911d9610b87648ae30ffc2b847b582e228223d9c3d511191ebe172885c81df02bc7c480ee8ec31c1c3b047a7a3ae0f2c16a8fec8b030b9424885808f470efc1a2479fa3ae1e6e1e58fec8b030f542c04793832e1e3e05788af04f5163e18b817a8a7f0b9429f45179c7a05b40d88171227a0e342c785330a2d1e361de83448ec33f343b243458ec2181428c8345211d1e2e8d18c188f1309641bb83b904c629da3c3c30f046d1e0e0bc87768f03001c1768efc8d9b05dc3bb411f800e047a24ec2e50c3a17f439986290d9a0ee424e81648eff0b9430e87330c520ee40b281f70c2508261de820123ce0822288c3c1041640540a98f6f0c4a1444865477d87b208ac4bc8ea91f851dee17289450b151de629987648eef0b94786459d800e16723b9c2e513f648d23b7c2e502ee1c723b6c2e520551da62f6820f0c251d967238e3f0606439c0b6426b85ca09aa2cec45d2095137600382ef1dfd0a2e22d84e90b0614f489a83770192121426e828b052a0954295859d05c51bbe07781990a661bba185c2e506151bf61df86fc8d1f001c3474763800e444a3adc42f06ad1d661128a4e8eaf08941118be28887124420484428e9b080457e474ba12e1d260a785288e8738a46ad4299853204623a0c29504f11cf61728eac8b4b0b3485c83910b491cce172900e8017002c06c40018182000402e8dc08cbb0b9432e4731857a071a397c2e5077a09aa175c3e501b90b9617582e51a7d1cb62bb84b08e5309b40f946a3948606e466a46899a5229b4609466d800e3bf20efc179047900967708e59010a077c01240178916005a31dc63f070e402227ec14f0b5113d68f98ae688e313f423884f5030a33ea2f1c1a1136d161e6b684891ae905fe8208f2d02fd16161df85188aff08ac7e18faf0a3515f617289fb05ed154e69f8d6d18da305c2f18b0489df34b42778a448a3f2eb469a800319bd13d60bb847082ff05fc23744f392b615f450d44efa2da305a0ecc09703b111861ea860688a711d42a4443f88a61144227851e8873161c2c28460873f032c041436b8416417c849431b89221872015c02b135d0ba601f84911e5500ae01589b085530ba434442878d061a3418a830106063e4487d82f9087e0e7c1b583ef233d00ae01592071375060e01e83810cb100ae4dd845b137226541438179040200ac6e5896880571ab40c189bb08b626e44ca828702f226a44d6802b0b7d0a1e21c89bb08b626e44ca82a9063608040b286251cca39bc37086270d020b9417d84f309ea0a1c27785530afe1cbc351836b067a14fa21cc3c5077a25ca154c20102ca189c340902d212625ca0c1c9bb08b626e418a802b087240b44b9402b932a08044dd845b13721a0c314865502ca059c0158e6f1ec205e40c182830552068c31d88a3114219b2393c09f0cc6458c48b42b582b60ad237cc49113691b5e1e58f108dab0f041ac41cb8702072a367c3d5155516ae0038ebe89e316ac2d684f08d730ebc1a446b593963f62347c011110119c63fb8f7282970efc71c40cd819a052a11cc2bd047117e612b80f085cf117c28484b70772423213dc45b04f501d61b990be80e70b9c0398a79018a42142fc80750c5501ce17386710d1a0c1403b8073115119c62e3907700e238f2333c113084e0462324c36f06ad17ae0608c6c879f00ec88d41d5808a07542f5430b892219720a9d0151e763de2090ca270e1502ee01b86d4813f048469f809f02a61a3c22e80bb02421be43998e451a7a047419941538e4e048404f8729079e1a3c22d830b0e961ae422e864901462f440a986668c93027c35c81210e520f3c347845b06161d2c22e80bb187a30fc72281531869))) (q (q (ReplayFast.packedGroup 6 0xc4c02980370c5617c483b86830b62075c1df82f91cfa0c540ff8d2e83af2c1c0bc91f91c7202ee3438b0880a7118c01b862b0be202ec1df86e31cfa38ac0ff85ab1a6d00962da85d302ee0c5c01280530b25040601b862b0be216e42ef8b0503ae35b434381010fe235c20ebc03706d2178c728410182021a1c6d8419d8fae0bbc2d590770c022aac6f483cb072211ca05dcb0f0f8e2c3200cc0bb003213c451e8a47097a27a200cc0bb0032040c278854b0662054469389b11192350429f887302f2189c0eb81631196197487982b1043207340ce84930bb11b6e4148d488cf305e487945f38b56352205dc019147e006405d457b926a41e449940bb9a4e26c43d58653017613a42738d4920f2351a05dc2ef0cda1f5c6a380bb1a85119649289b102ee1f4c3eb862721e6350a037c177244e0c5c037401988ca0064081857b136e34b46b98a451ad608940bc81d68af729146b5817909e216d443988291add119600c846505de16ac3e384631a5a35c48a7923f238d119600c810309e20bbc33c86530cda0b9e6968d7320f235c20c7cd2d1ae62b046b740198206063c00c82e709d213c41d58627148e05e436d8dfc85cf13c483b868d149e0f4c52340198032063c08184f10b6a11942bd82e7105115ee1d5857b1af218fc6bb4465803213a40c7810309e241dc34186b707561c0c32985b505de14842328951159234ba232cd7b08ca15960bc882888cb35ec4398d888033063c08184f120ee16c42da86830d6e040c00c83b9077a0efc23282590aca35f46c2817923f1159634683d3160d11966bd8d3506ba363a00cce9300320be20c7c10309e241dc35b83ab0e06194c177818f0cda11942748517947a2544526446589e219b41e7c3ab0ca6293c51e907914990bfe1128516831f118c08184f120ee1adc1d587030ca60bbc33682ff079e13a42d5818f077a254422bc9af0db234c21e7d0770d6e0f3c1de8e930be636141b489c0879f16e42ef83ab0ca6360c6c789bf1a6a06841b487b3044a3f1c0fa42ff85de19b43eb84e902060bbc17f856506b61a1c28c42ff8b6a179483b86830d6e0eac3298631079e0ef4748902d1d260ed417f8d371b1639bc0dc8f8c879f36246c78ac11a690b9e0bc8457160d063e71589bf23321b62081cff7020612ac2788e45031e0b9c4928d45101e28fa173c3cf020612ac278818f0c563a2c3e68e4505de15ac43e84e70a4219b442284650af60b9a43ec933149a203c6c4456b8d0616fa0c7c3cf0206063c2558e4505de13c41d58631202e05e43e686830c563a2c403856b01f213a42df86db0af621cc2908d888db70b9c52e418f895613c4177818f137235043e686830c563a2c2df8d7b0a4235dc36d86e2831f475c177866d095613c43158e8b079621f46a3818f076521f61e5919907651d6612c89ba8ad70eac318816d0ad61d6451e4845925a291c4078d788af705e443983ab137a15ec80142e789e20eac3e688070c4e1a0c0fb8163032e13cc2c182e68ad705e443983ab1b1634cc3188fc489e300dc01d895a88af0efc4dc86e31aed112e1df89531c710c96243861c835b08043d74103835a0f3c081832508960bbc440889b1a75112e19283cf1366354c69d88cd16010c960d683cf05de148419288991a510c961e7887f1a75040e0d681031a52354425e8b00835b06b4177866d079e0c9434d809f0fda355c49381771a5234ec100906b06250c960d682ef0cda0f3c1928d571a52354c48a8d3a86cf1f34189432585de19b43eb913706e6116c2b584b7032e355c69482011e4e059c1128629062637720d6c2ef0cda118c1e7836709d21f5c22b81ad004a355c1928d3a86cf21f422581ad08ae0bbc3368d57108a34a2192c9b3077a1d7c35b86830e0a3a441da82fb205a13c4203836706d20fc446c832488970bbc3eb88a31aaa13641c8844a91470bbc33683cf1aaa15941ad8d3b1a52355c1de88a322e5159626c845b048a1592451c6550fde41e453848a1834208043e4487d88ae0f3c43e8d3a902b20541da487f88ae1f3443f487d8f9a21f443fc3131c720ee443f489f890e119a412c82502c5226e6aa839123e62c0244ccd3b01821fb46a889271aae08041de91dc910334ec06087ed124e05dc6a98d510c830c84320487f84b2355a43ec6e71aa521e6009800e90e700ec3fb45f38076146222bc03713650f3e4388873079e353c25582ef0d3619b47fb845710f22a14543895f040208947b086530be6298c4f991d91cf921e601d853f0c622b044f18e371bda2d3c2a9c3c50fe10f3e43888731a9e12ac2a98867148a24ac1e7817718c5154e177866d01e6154a05dc2010175115e4e38dc508ae1fc458c455388b635c44db818f0aa521ce4388d4f095621cc34d887914fe2a1c52c8179047a27ca43cc69b05de116427381b910f2405c318803b0a7d21e67178dbf1c5a08945608e7b1ec121ce2558a45007606e4439886710f2405c3e9863090f300ec4a3880f82ee203c7fe4873837235ac80b86310f5626da236c46d05d521c67dd8d4e8a870a0c2a1486da03a0962435c2630f85008618b922700421a12411c823244d219e04f86a090bf3f2c1fd485d8402201a42cc7cd0d1a16c472d831521f61972281c50318211e6e1f0844d06f23a3c3cd830c90a70d8431b4503982e30543d18aba8967) (ReplayFast.packedGroup 6 0x1ebc49244f1807618ac7458d43120e19b46c144b5803200ec23fc62b1d1616c472d8d3d0f0216fc6b244739a9a00ec3e6869f1aa60bcc69d40af803202bc239847f094b1a1c199447f80760eac3138d5f1a5637f410083511ac911ce6a6803b0c563a2c19983b904b2355c4838d3a815f02bc22d82ed0b5619b401d862b1d160eac329863108e61bac1e591d708fe15ec0bb8fc51a92241c6c7447f9a6a241c693447380760eac32984579a56359c83c8d64815f00ec3e6869f0c563a2c2d88e5b0756189c6a688f31a763554057890709b205c46ab8163032e1292057cd3b1aaa241c0578d57061e21b2229c4b50f9a1a7c47983ab0c4e374471d81791fb22d72202c1791abd0b9e29f865305cd0ff60bc8fc487371fdc6af436982f2217209cc22515823f1473c8fb50a3605cc0be40a18d0e35b203fc48f1e55011651d83b4803300640508c6c80333fdc0508d3f003204e47f0838f083a32e40508d4f06b60de41b482ef1fb635ac0a58d710402011404f80a30b562e94109811d079208d4111888e808b35c410089b706b60ae45828213023a0f2403f87db0c6a011443a4369814234b200cc0a100320da460b837119710da60508d3f01420da409c8fe119720de41ad8fdb06b629144db8d6b006a052c33b8d7086d3028409c8d2d05de29146a789b71c8a35bc1b48d6b0cda16cc6b88d6d243222821b4c0350fed04e60508019182d04061eb822300e502867fb80a081ff304c7228c1c8143028407f836918ca32e420e8c670182000c1cd8b7081ff03fc05083691fc20de417e8a1b132a00d42e081010b9d03fe050813906d203fc7f0436986d202845f641398142286c4ca8c67115e00d445440bf890e1012050c0bf014204e47f08379083a32e41fe8aff1a4e07fc09982b901462e7c11183d7115a07c2099c133027e2e7c11183d721090ff609c80a119720d6c7f08379083a02fc0608fdb057204fc1ad84530296047428f82fb12021a0c54f847f0c52059c1fe897e88a734bc0018ba687fb047428f85190626240402485f5153e11fc05a4139817e02847f0838f027234ea1cdc13f057104e60508cb9017e3f841c7841d01820ae409f813882970bbc33641399742000c69440a186d2261409c83690142304455d83bf181e07fc3c540a186d204e4608836905de0e6c2d587c708b62aec0a5862907fa07fc050816687fb30b48488c2a87372aec0298c20827302fc1b48c13071e30448f98aba82033f8420e875b0ace0e6a061d0bd0d0902fe05f80c3135e04044d840bf827232e41ad8fe106f2107405f80c305fa0ff401a8a3f1fb6291c4f483bf12aa07fc773839b061e224c0b880af09e50ff61bc853f0c4e0d6c229845707fa13c408144578dca0c5423943fd8f9a1a0c1fe8d4088a70de42e083d506b60bf417784530eb60e6c33685671b1e352448a8d8488a71f3434182ef08b616ac6a483fd8d0e0bea09cc0c306d2304450a80350f9a1a0c35b82ef02721b6460d83bd207e114c60f40bf87fa030c05f8fe106f21f342e083d505de349c69b88e3062638942d543fd86d2303a09cc2ef092a1f0474982f918420c5469285aa81870ff422b81391a7639145cf8d45147e26c411180c288af115c69389af147a32e41ad884488af0da46088369182626141b48e45142a00d43e686b70ad60bbc60e8c1f0fee114e3368c1887fb0da422b813907fa3f8465c841d06f2028c51f89b11a7600d472285b901f2179c03d813305710ff650b8c33130e00d4722853f187a18c440787f71582241461c80ab188104e622b813919720d6c06082ef10f2114c1fe884512d63ca477383cb02f2475c4dc43fd93d23ca477383cb02f20ff2422c2ef006a1eac28c8627077e0474343866d0205114e52089b3160200d42c2413986d204e41ad8a15130a00d4229851888af349c4228afd147a0efc22b46d99836285436c8984908b0da44228cb906b61a1c51e89af05f600d439348458d0e28544c28e390d5700d43e643698d5600641b48c6715a203041df887d062e42d23f8ce9d21f11aae1b480190d551f4e8c186e3862e47f2355cc6710fe2262236cc8d00f22dda1b4c7f108da0da400c8a1b003200ec3718c668cb341a432c436988da006445590770d6e0bbc63383691436211433684e903d23a4c63b446d9fee1f4c35580790182006445780f308d922be6348e4518e522ae01b803b12ad22a63e68e39077e1b9c451c87315bd11b650d8c69132a2dc40618217044a31dc274846c8d57006463243fb87f63a3c34583d50d55226e18b82729133265401b836891030efc568487f88c60bbc4ca875f0d9e31dc2d58313156d1fc625587f08dc70304371887d8d1e242a1b4c99518de1d7c4cd83150d060da417c8c7110e70ee412c81e8908b265433687d703d21b6463847f1803231a23e9cc6700333fdc00c47599fb22c12371c3170b2641a43724679960a12f46b5467183fe2d4a330c0c10ff5178e0ff85df844a2002278cd2f1aee07fc3384493872242c2081cb070cf22c2200cc019136e00644d88103135e0406080896a833b1d644df410185de0efc0ff8053234627044dc83bf0f8e16ac4df90590055014e1df8660803300640808d3e80330064081803700a60674239cd411a4e075e25e8afe833b00dc83b86cf05de3524274819c80a700dc83b86cf05de)) (q (ReplayFast.packedGroup 6 0x484c031842d1099062e0c584a686232bfc5d98d46802f005c1df80ba85cf07dc4a042d5877a0cca138c3b91f4a12c2122c0190a062bf41cd8d27081600fc16a90f8804b091400c807b0a060094051827114b227cc5398a0f03fe2df43ff4271804a030451f824584e200641228d5d007a19e469642839abe2c0c5a38ba284e30064012824504e200f46ae4271813e00341734245803200940608245007a34f2122c01900f6140c01281d70182028c57f818f173d075e0608d2683472f2c0c78b24827b0f5411285f70ef220da012c13d004a28fc52287a313d104f6122802580320ff409e8d3d007a00940eb8d40804b00641fe8025027a34f457f82a90ca600f40ff85df1a921f340f887ff042e2e7c0d18d3b06c6196a0d1c4e909c2200c3319071122d04f600c807b004a0ff409e803d0086152c15487cd0ca6068c0ff87130909068e3e686a7100e20040f9871302e6087414181a30c7a09c209ec3110a96233c4688d5d020707fc1df813d0c4e194c7ec816702ea05cc081431180322c0a09ec6811d1e0bec17c83b306220ed2081c1f103e608742a1402587fa009409e803d097a0aa431381ff003201ec1a48d410142040a1a4c3fd003201ec081802507fa07fc09e803d0552189c05087cd0d1a194c2ef81f1042e0d2469d860706c71c4c1e58d491a8613a449d8eb50fae14f40e480f904261f621a4c1ff0ffe177c1768d49173e13a48a4832708c902861b081670a3206841df80a0827b0ff4012801900f607fc08187ab027a189c6fe8d5e862310dc1f883a7082904f669e80350f9a1a0c3d5862708c607fc0b38165032e06840b88d61188a1e3c09e8d63039213a42d581b9100635341ce83870fbd0bc627487d6820f0e0401e83450f9a060c32d869f05e21ae2081c9b1136a040c4dc810713660bb40bc803d100e1974100848b137e00ac2874103936e00f445288a70a960d244d9865b0306005c1a283d106220db408143498f9a1a0c35b87810b7e26fa0dacd5704b2354a0d3c5b10bba1f34378848b06c6068425686a700ae08040d3410382a20fd43e6869f0702196c1888349086e0ebc20988d50d7500964b58019020600d43e687ab0b621a0c31385d10b162c0c57f8025036a2c1c2038b008207006458188ef08a61eac3138103092a1212229c0350f9a1a7c2298b0107021bfc242caff16122c14230c6870689114e3e686830d3e06bc1bc86ff080f0bb457f8b0906c2047c08e82fa880b1e8c58343fd9a5a0f3e1cd8d2707431e8c57e439b803234aa1b4c2170b3646a2183c5af0cd50bfe5708fc284970dfc47342458032290a0c7c1ff0ffd04f658185e31acd04e6581887b1369041e0bc8381062a056c125880a815f0c9c79f407b820e291409c80af0032041c6ae894b027a16d4286854b1a5a35ac2b2807a827b35744a5865b079618ac732850d0a9634b403d859b1d6a186c10b8f611ae101ee0c1865b07e216d42f290770dee0e0433e8d6f0d6606e403d4139815e00640838d5d129616d471f81391ad634b41fe8d728273252c09c407b80f612fc1d386a482730e0429f81391a5a35cc69f82ff0c5e35b209cc5b51c7e063a085c1710f25041e05780190272290c01f85b5048a041c0858601091e122c54885651511042e01f90770d6e16d419986010772123c12c810b105205e42578a6482172a2c52d8369152d041e01f862b0c16041c1d586310c4e41dc35b840b0f662a3c45a81791d06405c403816314be086410e81cd03f607bc29a86eb0cd6042c1e8813c848b290c01f90770d6e09141838359091e122c3758a910796299c2cd89070c362a4a1acc03f0c010c1e274803f0756194c83b87050d6e0ccc1dc82590a2e28fa122ca43007e102c3d98a4e837f0f543d985c1104e0d64373840707420fd473f4139815e00ec34a86910c5616d431386530d1a1a7c30581bf0272196c1c084610306102c4798107079e0f2c1e8864d069218141dc82f11a920914183882902f237c2183c3a70076114c46d836c848b0964122830710523ad40bc82171ec237d2183cdf3239e3802122cd9f0aca366a09cc019027200ec2da839b1ac6101441441398a9605446b381391a5506fe00c80af007618ac30586910d3e1a34183865b070211840c1840b11e6041c1e783d10c9a0d2430282f1074e0d6c6a488c91a8a350c1b684d908b6010c12281be87bf420c29583cb0ec90bfe386863105fd0c1e28f803b0b6a1a542a581511a56358431f8d630272359c4148171060e359448a8d3c860f166c273845d0a7a420c29583df060e121209cc6950e1a194c318803b07aa1ecc20381388a3f1a4435b86950e0613c632984579a5612d46b2845709d2254469e44b58f120ddc2c18d6704c63d3406443cf88161b12057c019015e252c1e780191aba11ce00b8d6c879f0064057894b079e353c6968d6b02f2201c10083511ae10f3e4a5845b1a9e0bb4173c66d0b560b9a057c019015e0f3c521801923961cfa1e7c019015e0f3c2398a41147e291c51e8351149a241c1de82011f5512be4838a8c88e700640578a42879f290c52082ed0cda116c2d580f3095e0f3a057c0af08e6006425a803b002e00ec6bb8d310cba12f475c44b5807635846af8d2b0cba12f487b4473803211cc25a803b0f9a1a7c17684f105e619343c08d2706f2351c0d784f38402) (q (ReplayFast.packedGroup 6 0x146a08139800a1012050c3cf000a00640508103816e0a0a050c139014205e41e780190a9634f418a82d31ace0a2c01b81028517197446585b50dca20a425d8d62827302840bc83cf004a006409c824b974635344f68d67048b08f45814139814205e402183cf0032152c69e8d63113e35840818b030d0e3f648218138837f00fc28141b5953a18aa0b9c011012e486a099d0810b69047e1ea885e820b04fc04b8f2101060de40d887bc8143001400c8d5e80ff122c2334045848a23ba002c019004a01140da833d020a04cc03f85030142028c04f8005160a34fc5d289b703fe047c11180971ede092c0b8828b143e486c316916104ae183c6b8407f80fe34fa0a9c647037904ce082833d036a011404f800d0032030409985030146054c5cf4133807e102c3d985f2820b011419e8311008a0064082850301460cf40da809f001a009406081330b562e7c57f81bf02e63522099c0c10a9602c46a288c902662bfa082c019004a01140da833d020a0c466a7805d1a7d06fe69d8bf71249041601f87cd0d6e041407981be820b102c060810506210cf619e8d2c868300fc900433d83ae01120dac1b506790cfe691876c867b00646ae41b580321654022417382ee1df20a9c33f076104ee01c897e8267123c0b940f186860cf485b4007827e001a022c133008a03c469f811f8032047c4958d5d160a07fc010813b066e1eba08fc019125605dc6ae8b0503fe3f6438c86270c461a043698d4f1ae60bb427487d71ada122c39584fb023903c6696804582660114012811f036a24940bb8aff1fca085c1118225173e352409f8f1101ae0f2c078815304ae18646a3427183fe05dc11e88611faa352410b8b9f027e0baa0dac11f1a4d05561f28f10823f04cc022811f06d21e8c242858f11dd047e1b68133023e05543d188ef02ee08243c08b0c82ab1e8c580411f86da04cc69482ed12462bf40bb811f144234c208fc45b023e16ac69a85111a6d04f61dc83bd036904ce1b68025008a0554050813d01e6152c0a88aff1a7e26c469388c904e205cc1a1813307bd09c669f90770c561adc38985f104e104f6022836d02aa028401280f30a96054409e89b7160a235469681ff04960a2c0b9c1ff0bfa17fc3b68e731cca087410c8fd902ce07cc0b9854285172c1424583431ada1a1c1a0830f07b5092e6968b0503fe0a2c3438472827b05541b6824b0f460d142429199091611742fe813d1cb61bb427d8b0e84970e841b640a1849634b469f8039160a07fc41680a0849700e4012824b20ee18ac35b87130be2005c138cd43090a1a1c0ff83b3217602cc1e58b9f01be185a125c0171a4d05561b6802504960554138424b86da0094022839b049502ae4e889810156275a125c2450f46092a1efc41b1ef50f4669484e1135d0e6e01c839b1a4e34ec57f81ff17ee06bc19391d70ffe35141bc83cb173e123c7e9813f2292100408c886b1a910e6e01c83610b0a2c045fb81af16160de436e436d808a0da607980190a96040a1a0c6c7046e037c0b8888a85171a9c48885188207054469e8d2b1aba23440818b02802f00e41b080170a3109c64db84e11a9d092e4d884e11a75091658084e112d5055669f803906c2353c5fb867d0c6d01160228d3f0032140c0228d5d00ff00fc239803f08b634b40aa810b09b2080403f8d7082ab19f4795410b8f9a1a0c353810b100d01fe12c8583077225ec2584045848a00642818045007e102c03f90770666197c3d987130796092c13883b9051605546a3428b84b218246ff4271807e41dc341869f0d1a102c3008e4b21f5092e01f90770d3e092c19983b904e209646a2803f20ee1a7c12583330f462a9a138c03f20ee1a7c12587131bf61e8c5ae407f808a091400c8503004a01fc0dfc03f037e09c469d8d4717ee13ca138c40b04e23c7c1e5865e84e3355c1a08201077a42cc22d84d920ba0d6c39641bf8816139c22e859d1a7606fc26c82590b0609c20dfcd3b081600fc3ce8d5280ff041403f843d1a7501fe01f81bf00fe24c40d68d88837f102c0df848f0dea02bc6ab41bf9aaa362427090b306c226f2082c4e709d6167469d840b1aaa123c3888651077206d2022c0191a7a0e6c1b68245003201141fa84e7125205dc18b82d31ace166c29e861b0a560f2c10b8632808b0e6c12280190a060db401280451aca0d2448a90770756358435b870509e10116034828b1ac206fc01b89b520ce0f4408283690ca63a3c022436989ce3ed40f883691acd0f460f98f070ca6192c73286811ce617fc0b2849f02e21e1c17b41bf91a202c422e84e70b6a06fc6b3859b0a7a0f7a1cdc36d048a00641cd8d3d07a20fd66b28929040205dc42343d188ba0a2c494899f02ee0c5c09e877f1acd0e6e00c8d3d048a0064281836d004a0e6c1e88349806e26d46b28011012e0ef41fa8105069242ca1fac2011cde3c1c32981970d02423403243d18032140c122836d07360f44131810506ee267c51d865087a311746b1828b1ac2267c3ea813d1cca359c0f9853d03ee183a145c78904b212d46b383b90ca640bc145439ba0ee0eac79586b70e0a194c22b899e86db091400c836d1a7a35343c08d65102e24a21b6c0190a060e6c4da803700320db21d7c7cd1c990e6e2708d4c86db11fc6a6434986b60d221b1c3bf0ca10d2600880970fda) (ReplayFast.packedGroup 6 0x1c54247827118e6001466e40ef887a039639f80af839e244a03dc07b015e34b40bf86c0815f02bc03d80ef01ca05ee3d18b1081df00fc079817b048e31745118cc3129a03bc5bd833d024e33020dfce190a9e2e4a0bdc2e91ae9049e1a7906e81df00fc1118286815f01ec05782830d81039624886c0815f06fc6f7407b81de13a4176807b01ca05ec16a85ab0c9e049c23180af0fae11d424588b100f23212093c26305da16ac2cd840b007e10e42b3827d03ea1e746428909024d07d6060807916e20f941758127042e07d432986550d3a43741798ade85ab05ec072807b01de0cbc20583db00f22e042768a0082f7319c072c07b01de13a4176800501ca02bc3eb81398916336a072c139000a01ec20580ef05da05ec51680e50b56166c32782630b4e2e2c1f28991024e33ba0bdc13900f60304002840b01de0bb403c817b0b56193c21c82630ace206413e82d507ca0bac4c8821713ee2bca16ac2ed0b562e643b1920d05aa2e520bdc079000a05ec197c39920dd05ee3a28b968273001403d80ef09d20bb46728139015e1f5c2458cfc82730014517840b05da13b467f85ab013e193c21c82630ace09f42d38b8d20de04e4175837902f6085c37d864c85ab0de4245899107963cf203dc0ef09d200fc17682d523ae06bc3eb83cb07ca0de41c9807b1902288c65d8b7b18ba122c1af813504461a5c1a5407b872603cc03d8d1b08320bd438f42d598da03bc176800505aa16ac2cd864f04c610e42b38401072628cc2d38b9307ca26440938d1a85ab03cc277870b1add03be16a91d7064e06bc1e58379065e48743c0839b01de336c03d8c7087370e640d7432f85aa06bc1bc8327007e0bb41978c91073219b40778a30865f01ec66b42d5839e0e6c1e782ed0e2231c4290832f05aa3222197cc7718aa31d4637832f15a10e6e0e78005079e102c38883df199e338466c839b19bd0f7e00282ed09ce201466d43db990e195c50e43cf9a4e319c205800519f6340c360848b02f63404100815d20b5073e0e783a1802e31720e7c00519ad05f60e7817c87370ef4100905a872733e40028c9086f72cac7018df903be32721bbc48f19b90db60128cd086d300e44d2435d807226c2097c12f022d0d2637c89c284df09bc69e42ad8072214a147c61d0b8e08ac7e187b5106d0a364cc8039191d0a2e14581ff0519061e0c38d5e83f307e46354153851e3592062c2230f8620dc3bb844d0eda17dc2d685fb1c7e031471e82ad039e054a1a1c3611df606221a0c03513490cf6136884b1cf10cce0dc848d0e790c6e2468a50862307fc39443079cca17fa17fc1ff15d90b9601d8a42851b080c630428b959e080457b4287826a09b4207860c8503204c17c4243839e0aac0a9c2810486054a141c4911a9509c624784911b1909062488d92845318743149156840f2b3422641f9892231e20dfc66f05c906f601c803d12b5069e01e8a3e830f12446bf417f892234e20bdc35119f904f62488ce2827311d418d412788b610fa084c03f139104161b08228820709042b840e58cae33c205dc1ff01c900a617687cf07ca452430b80290cc9011600c8c6a804b0014633401798da001600280bb0032005c6ae8019004a005c02281030212041428181df02f23f645d2813f0c4238fc7238fe5202e085c0d88d7305d60f346a74109802e2c1400b80191aba040c00b801902122dfc2814109808a041601f84bc820701145a380bb802e2c12056c9b10fda2492002c017000a35aa022cd2d002f01140568017000a030405d8b4715fd02c61ec857f024e0bfa056c1d7002d01fe31886e902fd011603f8017004a01a4056810302f2041401f80b10089041604f800d228208f42d58b628207005c00280bb81823502056c025000a005c03f80bb00d2152c57e8179068214fc31588070c4e18c4364860b040e058c80b816d24020734158840b066606f40568645030e042205dc0c11b3502860ff882080ff00642ca8016808b05e4403853f03f207ec31386310dd21b240b1901702da073410e81bd0c860c1a00bc045014205e403f8017079e26c405d8d3b15fe1c7411e8fd9091e352431088291a8902ee012801909c2249457f8271037e12f2022c0a100fe011414687a309090116050807f002e1e8c022832102f61212050c0051a8204e403fc3cf000a00640818017079e001400c8ba31a7a357c4da817900fe02846a683150176064c494832d0f62003c5819081131902ee00c80051abe05e41e780250142353418a82d31ace13a404b81050d42140c1a4849d017635844cf88290f7e188445940bb88d60ddc15e86ca81431384581892903fe0efc8ee407f82f226d446880b100fe353483b85370b6247e4143407f89c22c0c3908928802f0f3c00280a1002e00e41bd8e3f15961ffc10081ff0a9635046bd836100f240d40d3828a802f028401c83cf00fe41dc2da801702f2155c385835d0db6351200bc0a1000a005c6a0407f879e02841418179004a01fc5cf8d3b017635144f68d49047a2bfa05dc0a100721ce203fc02501420a0c0bc8039008600641b080bb00fe04f417686111e3e0e4c18783cb05ee19ec33f86d11d1611bc37584d10a0643bc003c00707d504f609e903481770f3c050828302f20d847738b0b02f20f3c1b08ee7091e227c05d86f285170ee412c8d768507))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6358c6518ce005456883bf0266315400c818f18d6319c56883bf02f631bc26e8c750c5a080c189872f0bea040c924413385fa31dc1ea83b30d5e391c38381a7143604fc04c8059042e06a463c409987ce037202cccb9083a0ae2009cc7318da004c5b88c67121622048e9401398ce242c009837f07f2489a009cc67121631b463582ef00262fb4007809900b2265204ccc6b05de242c18b80370ebe209c34183d518aa40b463b813318ea1f1c2a6405998ce0c5c56883bf00b244dc7ef840106f206b202ccc6718e2121c140401398d6242c6338c550032063c41182ef06f20e1c50d87cf00b2004a044cfe119720de41ad90b680b30bbc3e7813f01123c8402c80990e62044a0d6c7f1244d06a61ea8590834f0e1c7e441a3862a0efc7ab419d891231c20c7cc79091a31ca0bdcc6715a20c54093c3bf050103be7e78f2081cf09cc22640b1807225aa014c127000a01ec17e817b016200a43d18b6b068a0eec3d181770922102420b86cd089a17fc39e85d11ce6087411182191d1e1c8c48c8f731fda07ec0f781cd0252157c22083e30d7e3b6c79180e702ae006a014c33100521e8c47e40b1800a01ec1988029044a27dc0c781770d9a3f14248848f0c623a3c154853f007e140c05880ee831f089403d89f7066200a44774189892224da0bdc127000a05ec7018491066200a44a181770e3a2ca20bdc127066200a4112800505061b3449241559e3e18441df9124824f01ec66887a315cd03be58889e9153e3fb41e586648177109c089407b98da01ec05d8cd6818b00e479540bb866200a4495817701762df458281ff047a21847ea8d73042e05545d240bb8a461eba03dcc6d0662140c014803f0662335c49581ad000a05dc6b8841f1aea085448987cd0c56103c13687251cca15844438e790e5215dc0c987b91ae5015e02b807b1a5502ae69380c11a5901ee02b80ab03ae01ea055c0570156031401c80bb01de0d840d483610072049c002858515a5049e1b080390b0a2c82077c0c5007231ec002830b1b45031605d82ed0fda27144cb8005139e1244204836312d902ee6cc82ed0fda32040028dc909220ab44e340ab80ae333a03dcd2d00af00a4635802900ae357403d82870156359c6af827d23ae088c1f28ba2815705e435a8b0280f700a469e405799aa00a603d802900ae02ac248817a81570bb402e87ed089a1a743d18b1112d610240c4407b80520bb402e87ed136e02bc21d405780ae00a4002805d05da005c3f6807b00720d141df896680f7005c002865d09160d141df88a2805303bc03d80570052031405d8283033a143417e828d024e00e44ea89d912de02ac8eb840903fe088c1e58f33076d049e09391d7035e0f2c1f2837912922cac0c78bd4824f37e40d18409024d02ee0ce82ed0fba1fb405d8ad519262dd48eb822307963cdc71a8c9881770bb43f687dd033a02ec6a0832722b6069a05dc2ed0fda1f740d191d7035e0f2c1bc89491c6a2f5405d87fe833b0bb46488de71646475c19381ff07ca2f243ff803d0072298c16a89d2818b03bc14180c503390a3664e828d0f4e324a062c07b005203bc02b82ed0fba219c0628c91164606fc40e40c58bfe39940628c931bee2c94147c1ff1f6903162ff8e8b23ae0c9c3cf83cb1c060a3c5ea402981de01ec02b80c50506113417482f305d60aa4837802906f229a44ae803907c10bce17687dd05d717dc71f82eb18cd031602b807b01de0ba423182ed05e617dc2268e3f018a1974146803902f21c744b740c588c61f741758b7506f6230464d89ab07b20aa406242f389220dea175c17915961c7455142e9992237bc0bc84910c3a41b459140ef804a015a03dc07b1821015e668805d00ae0bb417487ed19ae0da44d282ed0b5604f40778ce285d3334402e82ed0fda0ba466b89a515ce33641b083bf23ae0f2c38442e985da01743f68cd705d20da44d28ce306c206a2174ccd705da01743f68ce1134a2b9c1b083bf14420bec66d867f0dc20d442e18cde85ab456c3f641f5877e1c5a077c40906c20d0c7cd8a1880af01ec04f8cd701de13840fa8fb100ae122c04f84e106d21bf457340579f62122c04f8c05134e315c01c81a115d607fc0b386270c4a178434e8e6500ae0d34123c1f30236100443741f58a0633440fa848f19ba04f42aa8cda83eb027c17687ed03e903be66b80ef013e13846688369096607d6156802a833b0d7432e40ef99a23154227848b05da04f46708cdb0fae0d4466c8cdf09ae080438190fc80f701ec69581f501de01ec123819d1a7a200c0028d6904da103440c8d6509ca359c143c22504fb27dc5814247848e067403d80ef1a7a31ac002889708b6117c6b283bd041208040bc918d1c41091e12381f484970ef41d7424780f603bc0ce8d3d000a09f40ce807b01de34f4123807905fa359422e8d5f02f21fcc1258a42848f01ec077800501e60854123827d877a08048c68d68848f0014079841f1ac635946b4845d08be09b42068d5f1ac2137c269889c83eb01ec635419d80f63352077cd5d00f701ec0778d27007e0bf40608c65199e0f440028361035234e2077c07b1a5903962118427209901ee072840b00f603bc3088f1f061e0f2c37586b10d5a1a6472d81f500ba0bcc27086c11fe60bdc17c8361077206741a441f58d820db414140ef81de) (ReplayFast.packedGroup 6 0x3ad42958b7107960c1437583b706f2140c20084cf01f629d42b381c104be08e2069c5f71c7e1f14069876c820f17fc73285f71c7e089408f83d50f863f147da8e3d080605f419e40d3848638f2068c005008a152c04f80d1024231cc78f83cb18e20cc41858c6706be3ca456840d1800a0cc4185835102f50096012801701a10096069802501a1034e06880d3000a21cc1a240d3800a0f82068c28309222c443d18d74817f099c0fd81f2813f31a40028d5a80bb0f548f283d2803b33946758ae919ea068c6764001803a000448d8cd719b63374668805d013e061466c80bf22922b9c86e830f04c607fc2fa86552202091c05a40bf803a000448d8b8919ba336c66b8cd1030a336446288c315ce098c0ff83231c92086c10f85f10bde189433f86ad02ce48bc1da83b30336067c18e831f086e19d204fccd119ae300c06383e5132233542ae8a2b050e2b9a000c4e10002334200ec09f003a334c05b850d19ba230c48d88c519b63344243863f062e208c345873306060df41c283ef044244bc8808ae6803b027c6698cdd12362e244628cdb19a22b9c0708317090e18fc19281ff1046197431d87330baa18a40b3837d070a0f0c083801c813f027c05f8a2b19a6072400880d10fba10744cf839d19ba0e1c3ef844d05521a8a05fc09f017e28aa068ccdd19b618fc34a8c02817f335c6698cdd070e2e2405f8cda818f300c5c4807919a1027e04f80c7012e00441d440c7872a398a052c3950109027e04b801105de1fec04f80a50fba0ea40418e6301a6031c06882ad0d8e0dc4086847d0d361694297437183c647aa086c19105ba487a052c0110ff6025c0528467010604341b8904c88cf11740e382d703560dc478e417383c605ca22ec2e103ba05ca1d4c2b7038e0b5c90f4337877a110a131c3b902ba184c3b4853d08ba095417083a880f701ec688415f80aa0cdc361411b8236098c0af40e3877a038a232c177062e420222bc193065a1ec2229c3d51d263d5c80686af061e0de438386ee846f17dc3bb8e471c7e05c471e823703620c3c44a443f881210fa1cdc7c70cda0e6a1f9ca5914aa15e452942818f320efc6cb426b840603041e282fb21661a0c20085f50caa0fca081c203078a17f4316826b05021dcc2f78315020602ca227c7ab13d1110e328917d13fd10fe2068c14887b34fc2528c1088731014060894e83d307a45cf44279a822c1c3d18d6a82d31edc40481690fc1103e4e1803514a10d1e1a389be86bb270c01b8c2281df0e44077413b82762e8a124c35d1a79066617787d7072239840cc81b104921474207441d81461fea20cc4dd1ae1105e7b38b00882b2c140018a9e88272c442488b0287eb24cc49a84dd12590ebe1418d3c87430e041c18dda86db35dc2448d7e83ab075469443679b2212246c1436386c2110a172ca0500762db216ac9b1006a28fa0f4c0c1174906e64de81b912b507566958e451a6504be16e812e82bf028c1b140e5802203920abc03f05c9041e0ab81d4808b286c6368c55008a31a416a8e45020e07a41a883eb02bd07a67228c6b1c8a07e4209879b18f1041e083801918d605ee63381e90689041e08381f902bf104c32e410786da01166368c55020e01140bd8c6b06ce0e841fa801302be1f341d78c7687430d9c1d083f5a26e3f7c20083791d4231da1d0c15f18ee1f3434683f486cf06741fd8c7682f705ec632836709d618e4146819d18ce130455b417b82f60e8462a8415020f041c6334415808a05ee6368c5518ca05ec1b3c41303f214da0bdcc6506ce0bbc080817b18ce07a45b887dd23061b8c485436782be319c1b38c74882700f4635440f9f660e32203c4d908b60dbc47d8648880b35142468d4a83af075c60e43af8d1a1c3c1d741fd83fa2e8a120c2411acd0fe65848489162106260c4892882f731e45f681e902f50fd66338c6d07a631ba1f5c3e118d506760ce8c7887c3122c63843df9a8612246a543db937612244e1431b8636292a1bdcd6506f6359a1e8c03b182d0f3e6b387631ac90eee69c84891a610ebe1ea8fc910723e9a1cdcd93091236121ccc9c3091200aa1c9c9c3091a26f21bfc72720590dee3098d5e866b283403c8a6086430cd427b404786421754340801f008e42b2125c03504950db609088ae86d300d44db4363827e044a1a7cc4d17550d3617a8d328693364c2468d8a84fb36442468d8884eb3a7c13e412f883609d40974343824232c219ec51b0e0e17da058c0b116050cbe01c89ae80b304fc02c4327862e19642c940a183a600fc0508afe861734b403d8d5c85f3004c650417f82fe34aa17ac48d1a7109c613888f085e7108c03142eb9a5a01ec7cf42e980522bf20c2c1850c810b560908c7285732c040fa8d3a855b025c008802c851b0bbc3b1427d9eca36020ebc48d1845048625c812082f70bd48c0412184fa05ec0908a1a82f705ec0eb42878fde43720bdc17b18d509f663281ad095609f45688c6b18ce0efc8f386c884fb01ec65541d78026063c6348ad118da485c63341ad802631a2077c0ef1cb106a63e686ce834f00dc3e64013802604ce2f58c6681cf0c5c073401398e631b40098c6718ca2dc41eb81a718d6000c62a401398da04cc00941a78ada319a099cc670f462b42009c01318d63194347899502662fb401b8537031e05ee00c8c548267)) (q (ReplayFast.packedGroup 6 0x117c25b8197146e014c7b9818e80eb006c03a407f80a6300c668818719a501d600c801f19ae333c6018cd1020e38e404491830fde334c1c78a2a8037027400d406b803203ac043401b8036030c071401b82fa00140bf817d00a605dc03a81971ee6188471f816b0362174c7238fe7042e189c002827101460894120853f003646dc1e689ed1a39006e029817702d60014035801b01be198c68e806f075d01d60298075013a007c06180ef00fe0ebc01281771226054c68e82ed041209141e7415380a605dc01283af04e2007c00a82fd062e0b4c120857302a60f3c22b84d9065644d2077c07501a602746688cd519ae034c0bd801e818707e40698c54813b16cc00f407581c607c403a834c811b007c0c28d4a80eb038c03a8045199e027419884b903aa014c0bb801f147a34dc04689af1fbe0dcc1bc827b1a4e0ad4697408d866212e40ea8053011a349c18b8d2d01863e9a04ec331097207546678053008a05dc00f828d013a26bc51e808d1a4e079418b90a90409027600f828d199e014c0bb8e45002a0dcc13d8193065a027457e83c90426220c1d6888880eb007c029801500ea03ba0cec37719a904e68578cd481c705fc045cc65000a333a044c7d300a5021e0298cd10112334a03fc13d19a9017612681b6803f04e403f8e45003e06a4669401f803e0f7c00f81390032334200fc05300ba01fc09c82ef062e06ec85f835b11360bdc318867b0ba6007c00c866d19be038c66b401f80fe04e41c8805303be06740bb816b003e06c40458086837706ec09c83bb03e3006466741bb80a60c5c02e813905de06ec2c381df033a05dc169839b0ae60d9a0ddc053062e0bbc00c866d0112337c6018cd703760dfa03fc139040209d202ec1f10272017403f8201803224f20f8c13900ba01fc00c8e4519a501fe09c82751c8a1d0a02ec05d06da0f7c0ef819d00a60ad41bc831904ea04e444d807e83bf338c2448cda80bb04e400c8cd90272006466881390032336c2438cdd19ae014c0448c0303be44ec249840100ba33820efc053030f06ec1934139830e04e40c38cd4833f0c5c1908592830f225c00283ea803b14ec145801c82db0f240adc3ed02ba01f442440a784260044156802d008a016c002815d0fea1d9c3c2828b014e2ba202cc84f012a1d3a029c05900a60ff402c805301a7001400c80d318d5042e18a817911c609cc31485c70dd237f40b1901702da16bc237823b02b60a240e682b107461352029c19f00b2014c4958913129e31b42c3810b03be0a346b88d2d03e2061c8f78d6a83e334b46368d71040235d45d28b0501460f141e48213182e0854136889083bf244c6ba848d129e161c6b981df160a31b469681ff047a089479c81f102e2065c32986810f1d077e4388c6d1ad605e4471862903132c147ec8d2c8217253c4898c6d1aea161c582810b1ae606246b581df1a5906264898587080e253a085cb05091a21c4636828d1ae2047410591a31ad634b408585150d1e0bec1b4835b217e29120c3c28d1ae231b4696903b0446080479386531ede065c340883480a7067c0c38053031e23e40224053830e0bbc0cf80590312014c1fb89371266248c7228489124e24bc3b18935044a0f54743821a80a7014c13a80c107f21a3c1df8e6907b638e43559186835338a404f405385de03040d483bf1c72195410f8e451cd2014c6ab868f068e41da029c4b9077e38e432a862906620bbc3b182211a6e014c0ea422183fe37f47da84071af9087e13e876306920a3c1a641a9961a07ec17787631c8a03043478b0115fa25ac58786cf044a06a42e38e83160e00d40cc89e88313061c0cf80590312087c1008922843f24dc244892f07ee39144938059033e0ef48d1821b880e24b20c4c18904360304071868f043e103c110820b0e9908861898629077a059c0cb8221211e41741ad804d0aee0f6c1cc84b684430ef4200855106ae3edc1ad9060843f41dc189421b8436075c1de80c10d1e0e4c01b8553102a1034588421b81820c4c8ba865520ee0f2c1eb834f0d1e0d341c98f61006a085c788831a831303040c48ccb0d1e12ac1c9824b063507ee585848d1621062672280c101c6290418987cd006a1a3c4d94187833e01640c4818700ae34720c3c1f9034635a40fd824116060efc10d8187234607fc0bf421b877e09c444b84d9043605c40cd81530c320b9c89a421b84e2225c26c845b071a120c8998533061e0dac0a941fb88260f5444b8271077e10d4229818683471e8c209419f875e01641ef8d4b080a061669f8c6715fe06146a3811d033605e42038d408337082c3a990150aa247020c2ce451a76319c17787631a9219c4693405980b2246c668817d030a030466b418599ae06145158cd10d1e0d042258ae6830b33441c884f519ad05f666a8cd7027a122c66d8cd102f7041c1a2411f827e04360728f7a80b3246c668805919ad041e1dc83bd04b2337a02cccdd00b2123c3308cd480b328dc66e848719b61a1c2478cd5002238e44d280590d5628aa02cccdd091e335457391f306f200444d28a37090e336c3438e3901822d2c66985b70ebe2e2402c8c0281f7034c0128c7918da10242ff8e8b18ce43e456840d3804a03440028c6d002622fc0a884b9008a01a42a583310bee17fc7238e8b020e31dc274859b1052185406982170446) (ReplayFast.packedGroup 6 0x104430c853b01731fe43cb80b90eb905f60be818785da097412f8541052105f622a82ed0e3503f622a82ed017a04f438d40bd84ba097c156405385da0fb411a8053030e014c11a8ba500360bb41f680bd176a2ddc112880d0eda07fc24c40bd87aa0674406800501f9014e0298b85000a06a2029c23505da0fb401d8053035a36bc6538223000a20340be810b06ca1faa029c01b05da0bbc7078e1d1b8e37b466082231e5608dc01e8a868077006c176803b07da08d402980bd033206a40da8e0f1b8e088c11b41b585da35640d6c3d7101a088c69b41a985de2fac5e98be717c607d455941998076014c11a82ed07da0bbc0c38199033a2ed45ef8bc517ae08940fa84991019067617783d5101a08945db85811785066600d80bd00760bb45ec854f046d061e176822b101a0f741ec8d4e817b00ec029823505da0fb402280bd101a006c17682ef02fa061c5d283d50cba2f5c01e8a0a830f006c17682ef07ba0f64702883d14d505f600d82ef02fa061c5438e1d107637b20c3c01b05da0bbc1eb8ddd14e220ec704417d85da0bbc5ee8a1117d62f9c19c8be2817b0bb417780bd02fa08943ab8223037e2f745088a2917d505f617682ef02fa08ac503854f176e2ed40e58bc282fb0bb41778dc71b5e376452f83391b7502f617682ef017a05f43ab8223037e2f74508833917d505f6176855b178105ce0cc817c80a700940b98187030206c4029418785de05cc2818005004a0bb40be8187002611b417c4187812e11540e1859f010616ec072857482e7009404b800505da05cc0a18083038606b20b9c173001a0b7c0974173804a061c0b982e2830f004478e84310dbd00ee22a82ed05de061c01d819d008a025c7318083028608c42d480510b360e52028c097001a0044028419d8076061c0068011000a067404b8083028601460d480510022025c0d4800d04f2068e0968116833b00ec006819d046204b415d419d800a00ec006845505da004427e819d03460b8c04d8299035304b417941a3801a04ac0898115052e067e2118066833b115417684fd0076003433382c10b5103d608e87f51062215442784a101e900ee0c3818f008a009401d418f88aa0bb404b81810106040413485a88077063c177841f0a0600ec10a81998336066440f419b803609b429b8d74831f0bbc0be8502814b0bb4177818f012e029201dc2ef007600fc4a5833514ad066600d82ef1e560b3a0c3c187031f0724008818f038a026c0ee921a831f115417682c30b4216a20c3c1b105da0bbc04b8053014b061c0c781430149063e22e81c6830f003400881c10386039417180518256014436f418585de140c20f8215103e16f4167405385de140c0be80d300a600fc0bf84a9174905fe10a82ef083e102c40f810703a505f617682ef1c82014c6968b9d036a34a20bdc7fd0f7605843e8416f803605ba0b5c01b1e55055600d835882a7025c1cf8180827b094412782ac8217095c12a82ac820f006c38a410185860b1404140f187aa1d82077c01b1055038e00d873a81c3006c2be40c7803617da061c01b0f3102be739809f803617f204ec01b0899022600d84c080ff006c3e4407980360f14025403780361cfa012c0050089007e32e801b806e006c012801f027a334c1a88cd719be33443c6801a806f006c03f803680eb10fc6b4406b84da35a2029cba31a5634f403c8d5c8037006c03a8025003e014c7228cd7146e33443e681071c71014e0128cd300a600941938cd0806f0094668401b804a3354012801b003e01ac66780371c22031c66b403780d6009401b406b804a28dc722801b1712334c0448341145644ec2008cd100d6335a044c025003e3f7c89b83790802422466b406b804a006c0298b890f2a334a01bc341134a28ac01b806b180501d666a8025804a01d40028413013a022403a8005004a27a458081fb15fe014c03a889b0c6205440028025003e125425c819902162c1a04ec02500362a7c012808916022c140808afc811301d400280251c8a07ea03acad1004b009403a808903f202360698c648113048402988af18ce48ac636407580362dc2012c01b01120014012805302ee007c5d28bb100ea2eb422f8639175e08f45ce40898112014c0128331000a0bd40ea8d2d2456349a044cfd700a501d61e0819a804b00144898025075e1e8c6b44025800a009468e82ed1226014c0bb801b003e12440fe877d01c248dc1e74025800a244c029801b03fa48ac1d74021877209640ae401b804201d466a801b004201d460a8b031a7a014c0128c6b000a35a40448ccd1aba10fc1df815502ae2052044cc6b000a35a4027864b062234aa03fc07f01e2014a043c09f19a501fe0cf805280eb008400d801f00ea008403f81a300fe118400f407f804202ba03ac43d075d009601280210339009601280210686001413840218042334403a8087011a0086043808906ae006c200835506f242fc72284b900a60114010809d00760f4407f807f157502760298a45148227a403fc3172201008603f809d00a6112c0108d4e813b014c193841681130dbc00f4087803e0dbc03a894f0036075c202843900a6021c18d803b0f9a0c4c13e801506ae10044748425111a0f2c00585f920e21412043c01f06de01d44a78405003e014c1aa835721820de466584251136485431383bd04fa))) (q (q (ReplayFast.packedGroup 6 0x3c40348097011d03c6176807d07da2e24515813502921e8202fc05100ca0b6402f8181219d017e16c805105ba09dc032803b00160bbc0088015016e03b4031850d045e061c02f841f045a21a43f2881f10221dac1ff82ab047d018e01e90ce80a30bb417780f900c6019401d84b9001611541768043002a433c03480830a16050c0788231011e16a42cd8050811f0bb41f6807d0ea220340e8808f05622d242f440f188aa114408580bd01fa03c45ff8100810300c412d802e80c700340318081034503c608580bd01fa03c2040c0e5219d018e17682ef01f20194008803b00c604b400680810229018e07982ed05de010c24b82bf0222043c3a3806100c61dd414b8279072e01a408684cb0fce15a42e582930fd1043622a90d7085e15ba040c2ed00c6020c765406580ca0bb41778081072d019617682ef00ca03e604b839680cb0bb4177839700ca003408640658076131426382ed08a20bbc00882b7072e03e40318065233a10cc25881aa81f30394005845508a20bbc008843106ea10a421786df23be14242b780f7845a034a01dc2ed05de0e5400582ed05de00ec51581c901ee04e407c87df023a20bc66e403b8022025c7318085059200ea08ec6a31a2903e607c8d050706342a07cc3870702345207bc1c905da0bbc1ce8a2b19ee03e41d087de814f0bbc20f822d02f501e611680a680a70bfc674403780a60bb40ae821307921fd401b828b01ee14ec6728cf300f22ba2080c2ed02d903c622a82ed08a2141c0ad40d382ba0f2442640a794562e240a3870080eb114403a860f079101d6005845508a2141c0ae80a70fea1edc0b087ca80d70f9c06d405f88aa08bc0c38a6e8017002c1778d2b1a4e34b463280051a7207d457e403b856e071a005c0d3001600ec00682ef01ca047c281821500be05fc0358075103d017e01d800b001a047c177850300be05546ae405f85da353a02ec00d05da026201ec097001a0ab486880db00e20404119400b8016017402f801b007a11341548a5f00360bb41f989ea807b006c02280f1044a19743b6803d0e6d03c600d844d0552293a02fc01b05de17dc02f8d6705da114417782251a9a03c46ae405f80360bb41778dbb162e36941408db280bb002c01d801100be02e4076805c8227115422880cf0b1102e6176829080bb112402e807388aa11441e4842d085210ac2b1806680bb017410780cf0425017622a845100b9017e01d800b001a1154228801100be01c40c882db05be026c0f18233041e018406d8449085a0172038c00d01da093c06d405f8016434202ec50700bd002e00582d705b2083c00582d905b601cc0c8803b00360a9c02280b705de05442fb861d1c7e1b4431487cd02ae02e428181790f06405c2d781410f5a058c3c8823b039a0a240388f6d026d002e005805d00e7186402fc01b008a0bb417783c9023a1fd429d8d2314ba14e4300405d8016017c008805d05c60a7414f8067042610a42f6405d804a00ec006801100ba0534096807300ce1d04211811680e7065c0fb807f008900de11780ed030e0982005c05f00760044021800b006e03cc03980ed05c6064413f812b00ce0d6c00d80450bee18742fe8e3f0da218a472d80b902f21e0c80b85af0f521dc415881cd02ca08ec0918fd92256349a05cc2ef084e357a039c01b0076017c05b82ed0022005405c829102e206440c3825500a60f24039811302d2047439e87f510a21d9c15881b3051223fa0b4c01b04520112089c3c9023a202205cc03b00be0bb4008822f03220a42025c01b067d00de01d804b0172085c177850302ae009401b819b030a400201bc2ef006e34aa067c45508a2141c1508500817300340a680dc8097006c177850302ae009417683cb0bee1134723818503a6066c3448f5d1a5d002e02f81250076004402581130016053405c80ed019e06441e4811d02d102e600682ed0522035c117819080170034005801b05de009420f8503008a1154076916305c63af429682a3052e07b410b80b910ed044e025819700be00ec006845505da004403982e303220a8c14b81130a920a440658f090a5901ce01d82ed002203b4148817100362094022404b80be00ec176801100960b8c076818700a60a42025c03b00be01cc02d800d08aa114414e82a5052e14241dc8421022e006c177850302ae009402282ed089a06140e9819b0d12012c697407385da00440b9819100e505ce00880ed030e014c016405f8022026c02f81730316078c869803082e7026c00891ea81eb004404d82ed06520dc4018405f80360b7c0128011013647ac13c82e1034a079c108800d05da0bbc02f80630846045c281814d02ae21dc300853a80bf00942c683c9008a017c07a41258022071404d81db23d501ce194803080a70b8422a845104aa2ffc86a403b802200ec16c82dd00a603f4012818700e605f41268251049e0674019841102e6434c177841f084203cc096861909361e143fa8849024a1d9a0b9c025008a0034177829904f2140c172817280e7004401d8053030e115417680730e3502e63c180f680e70bb41f4803b04a20044127803305da0ca402980fd030e0674187824d042e066405c804505de186452e807307ae0abc0c181ff1b65067622a874a8333004401d8053030e03f422a84110e9200440be8251049e00cc12682ed0652) (ReplayFast.packedGroup 6 0xa42d98cd319aa0084048800706f201ec01c836105f63974017407b80f626b2003c2ed0612001c186409199aa2564071407b813a007c01c9179134d00a66698e1119aa0244014802100f603bc62b409199a6384402b8cd500420bb4178876300f6064c10983c9051622142348471003e45e462a8cd922fe246a047c3d7006502161978d2a81072afc057826502cd020666b8cdf00a70ef4029407d877e02d200dc01b087501e600d857880ef006c19b40758036057a039c01b018901c600d810280db006c221406b8036485a033c01b07f5019600d80e680c7006c103406180361dba02fc01b0d99017600d877a80ab006c02a405b80361c7202cc01b0251014e00d89fe80a3006c1d8403d80361bca01dc01b0ed900de00d86508067006c5414031803617fa017c01b069500b600d8126803b006c183401180361872007c62b0be2200483f80b2801b0044007800b88aa002c01d8051003a00b4034802f099e132416881e1038a454c16c82c9057a083c0068575084a128a006c00d05de00c405d841e80630bbc0348139001a0bb408c822d103e034c24081d30d121864674885919d900be00e803b0b4200c404d8011006600dc171802f0b3600b40348051001600341778131007a014c08b90b9045a210c3f280770f49014e0988069008a1154176845105de0a5c14a829b00ba019a01ec069008a1154176845105de108c2108425007a016a01bc45505da03b40c382510e3500ce01d801d0b36168401680690016003401982dd04f200dc117814f0cce0bbc281841f00f100de00e803b0b36168401982dd04f200440c380370062026c028802f099a00b4034800d08aa0bb429683e90172035c26c90b9035604b40cf81168067007401d85a10062026c1718011006e00cc1768053042600f421485ed0651014e00e803b0b4200c404d82e3002200dc0198051005e13342cd802d00d2011400582ed05de016402f8067034a0a942718477019201cc029405f80d2011422a82ed08a20bbc217805d8852016e284805382ba1fd441f853b0702014a02cc12b00b6029a01ed115214500de00e803b0b4200c404d8037031a0b8c028802f099a11e4231850d001600440988059007a08c202cc01d00761684018809b006e0634171813100a200bc266847908c614340058455002214b4208803d816e01cc089815d04261e1442887670152065201bc03b00a200bc266801d0b4200b403480450016115400881eb049e09742968037082100c602c803b00a200bc266801d0b361684005800d05de0044612808100620b8c0c8919d085e04c4214842300c2149484a803c80b300ec028802f099a00742cd800b05da00441948eef09b2136c7c7800d08aa1144177842f084610a4218850100c206ac14b803d822e03da017c03b003a16840168069024900b600e80510076002c17780431456025c7318085005e3c84016859b007a0f1c1168754805b00bc01d80511cc6070404b80850022132402c813d01960ab4016819080b300ec02884c9012e00bc7908e630386021400e8455002214c429580cd017a3bbc0f582ac807b0bbc28184b905da166c2618215078e08b4049881e805f00ec0288e630386025c042801d08aa0bb407e82310b520294134401d80a200ec25c800b05da010c00a802f00d2025c731801d17120fb411a807d108220343a883a5012217a439a86a9007a218c261885b012a016467382271a1d016600d8ccf1c3217342e4403d888a0acc2cc859707120e2c113858119d5007601d8051005e398c0e181c1012e002c22a82ef00223c8401e80ed05c6076400e84c901e210bc03980cf02ba0394426856f04590076017803b00a2398c0e181c1007a03b417181d9012e021479080690972002c00880150986459400e8545026244a42ed86de805f0034176805900ba00bc16682c7013100be02c805d005e03d400882ed07ce017c194807101da00ca017c0510076004401784db056e1332017c05d00b20034176802f01da0f9c02f82cd058e037202fc2ed07ce003411982e301ba42e40979164805f017400682ed00be01ac02c9165001a017401780450466094c126909700e201d202fc00d00b20174017804501ae03641198253049a149c0c68074805f0b3416380d6805b00bc23d802c80bb01640058a2b00a20bb41f6807d029e21043d0807700da1f8c3a882cb0136071202cc00b00a200ec26784c905a207848a981c5057a0b64515804505da0bbc107805907da01f4420880d10361fe40f780530702339a02cc2c900b90146867808f00a2035402f8065007612e40058011002a01a404b8083028a039403190d70b4600742a28f2f0bb6427c13b401d85da01cc089815d04261fd402c84630039018e047805101aa018c01d80e505da0f9c0328097010605140a9806900be12e40058011099603c4039811302ba034c3f088490e9e215c404843703a2144c0ac40f19dde151a06ac08f00a2019401d800b08aa010c8678069012e020c0a280f3099603c406680d5055a1b1c295847921a503ce177850309720bb486b859b083e0854116881f0eaa024e43281d3041a1a24049844719d2390433440f1812e020c22a82ed0022132c298852901963bbc19486c6811f0144032808f031e433a047c2ef00a2140c032803b0972002c1768043002a0fb411a807d0fc6)) (q (ReplayFast.packedGroup 6 0x4ea007c001000e05dc006800302d6004404f809d004a18a42e38e5b008e07dc7b9804d05f6006c00b805307723f141bd4007801a000c007800b0002001446f892906c624da001c007000601ec007800d0032022403b806707e90066001806500f5000e0008e450662003c005800300d200640b58011006a171c46f81b910650066034800f00160004492826f05aa203a001c00700020034007800b003223944ad805d000616cc524401980623a2c1c78559061e03841ad83530ab9003e00f800f002e001c0078017001a01b457e401780160212007c00d0016007c0078249002217d405887a303fe26d403f804900f9003e0068001001e01ec00b802b003a2bfc20a80030032031c1bc8e4700aa0c141808b0707960f541878f110c2e2c3c10b802721be012a00ec1ff001a00040088007003a17d432a8003007601f408d81f2802f007c006800b002d003e00f800d0016003c00bc2d5013a01b4020400f801a00041c781af0022001c2e3800300d6105472c91a7160d00366968001002218a40068d6b02f21d62006c00d148a003c175807a801f34b40008d3f001e2c1402b8071083235ca007cd3f001601ca006c00b06d2007a005c00d0046000400780110bea027c006803900160efc0168033061e0f2c01d914900f60d14027802f002e07fc10b80b301be00a2017cd2b005e248a01dc00100623a2c87c83bf007a00b41d38033086e0fc400885f502a222ec5ce867300b607fc301806102ea03a4059400d95fe00e40078043000200140a88011018e175c31485c70caa391c58888b9153e2bf405f800d066200bc0b5805911de05dc02f8f731066086410e81cd0bb217140378333082d00360008005162200c4745809d16060aa47f689e90796003447780e300be00fc10b8f110a0500e6031803b0072000405b8b03082a2bf201cc03b001e0004028807b007223bc57e822300bd018e57f803b8076008e0008075004500ee00783bf011e0056077807a801f003c00a401d803a0002007c0110c5200040bb81888017002c6b9800f002b0034495400f800200442e381771f8a34b2005c001000a002c6a58d930002027400280631621002e005800f002a2c3c0078001005e24d4035803b00f5005600a8afd013a018e1df807923ce01ea00ac00100ae089402f8062801f00040078d671a56015c581400f801e07d4587400f8b0207d4174807a8017010c04080150016003a040c08100010106227896a8007000c0368aba8007001404e8003008200c474580110ebe103487c896a80830d741d54003800a010404180871762000c69c4087800a003449b80c700562c44232806b00f5010602180c71c8e00442e386290bae054419888bd005e240c7b9805f106624640e68289056208ec3358087008205aa043c17700de3ff407f4083805e01660188e8b219243641f7840d21f200442e38629018e054445c88ef02ee3dcc02f883312322bf40e68289056208ec0018fc503de1054763805900561af4220846507c5001e0088001000e30440d389b1005e0206492807515fd001e0008aff000e01d4017892480eb0184693400795fe004431489b10b66350c0d0816703fe349a000c08119aa000403a85028003020466a8cd70002336c668800701062b9a040ccd701022b9a041c3bf0e2e338a040c06d19a10006668800119aa335c5108ae68003335c0008ce1010201ec03c8ae68103335c0358ae6800302044d28495010601ec7228001199d020e04089a5005e246c66b8317005a2b9a040c043092a020c667407b80f6353c15c808680f7353469d8b011a9e01b61df806c80eb041c6684073936e01cc6ae4023801a249200cc13f1cb23c840d8802302de085c00c4063805e23ba009c01318d50116124801e8027011489d801280af089400b403b809e027a007c00f015900e600784e0805f003c347402b801e1fea006c00f001900a600780da8033035c007c01909fe003c27c8018801f02ac0078223002e04ca00ccd2d160a003c00c8223002e31b200ccc5d00322bba012c61f013d0066696801919ad00761118016803307fc00782230075003e00781e90146305c0078b05001e34b40078c6d003200c4732800f000a0c446ba401999ae003e27f80c11a4e00640108005003a0094581800f1ad100960f480190042001400e80c101460282010cc6b01f6319200cc0c118ce006400e80c115fe349c0078d4a803b0304875401783fe00ea007c01d0621001e014808b001e073c003801708b60bbc2d5802519be00ac68183d5004200ca015ccb906b60ef413580c315f1009600b80290116052c00740078052001a00bc02b004a03ac0178005002e32b417e80d0802f00ac017802501d6001402b82fd002e03444874017804a00ac075802f000a0bf400b80d1191d005e0178017000a018c1dc83bd04b231d2012c025005f00ac17e8007800e333a015c02b19a6006400280d1193d00ae0148cd10052333c007828519b100a6002808c801f3354668800f04b20ee41a28cd6801f106c0038cd719be0ef406180e300ea33640408ce10676034c17840078052125466982ed000e13a422c802b0ec60bc401083c904260a2c2d98cd500ae064c08284711109001e0148cd305da148466f80210b66335402b8007134e33e4575891d0072080c3498b8d01461b541e5800e800f) (q (ReplayFast.packedGroup 2 0xc1df8c5508a631dc3e38c6500e231d2005c001000a2b4400183bf18e200dc0778a210802004c03d4007800a000c0008c6f15a20efc01680ef062a01ea002c00118d9000e63380018002002c00180448003000c006800b00020014003800f135e270c4da816b037a0424018805f1d16085c1118fed0dae) (ReplayFast.packedGroup 1 0x462a800300560082001c0050006000456883bf002a00040908c730016001c004800515a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32394 : (runProg 6 (evenMask 217) (s32394,get4 s32394 0) p32394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h83 h85 h89 h98 h105 h110 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32394 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4458,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1316,(R Z7054 u82 82),Z1316,Z1316⟩,⟨Z2295,(R Z7410 u82 82),Z2295,Z2295⟩,⟨Z3433,(R Z7763 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z346,Z5242,Z346,Z346⟩,⟨(R u32 Z1520 32),(R Z7153 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2676 u115 115),(R (R (R Z7515 u82 82) u89 89) u105 105),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3639⟩,⟨⟨Z633,Z6773,Z633,Z633⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2993,(R (R Z7594 u83 83) u98 98),Z2993,Z2993⟩,Z3847⟩,⟨⟨Z1002,(R Z6922 u98 98),Z1002,Z1002⟩,⟨Z1990,(R Z7316 u82 82),Z1990,Z1990⟩,⟨(R Z3184 u46 46),(R (R Z7678 u21 21) u85 85),(R Z3184 u46 46),(R Z3184 u46 46)⟩,Z4158⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4538,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1373,(R Z7087 u82 82),Z1373,Z1373⟩,⟨(R u112 (R u110 Z2375 110) 112),(R (R Z7432 u21 21) u85 85),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3489,Z7807,Z3489,Z3489⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z6049 u83 83),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1558 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2748,(R (R Z7532 u82 82) u105 105),Z2748,Z2748⟩,Z3672⟩,⟨⟨Z688,(R (R Z6811 u83 83) u105 105),Z688,Z688⟩,⟨Z1834,(R (R Z7247 u74 74) u89 89),Z1834,Z1834⟩,⟨Z3031,(R (R Z7617 u83 83) u105 105),Z3031,Z3031⟩,Z3869⟩,⟨⟨Z1114,(R Z6954 u82 82),Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3255,(R (R Z7694 u89 89) u98 98),Z3255,Z3255⟩,Z4232⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4628,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u32 Z1420 32),(R (R Z7109 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2407 48),(R Z7451 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3534⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6361 u82 82) u98 98),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R Z7194 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2821,(R (R Z7550 u82 82) u105 105),Z2821,Z2821⟩,Z3733⟩,⟨⟨Z762,(R Z6843 u98 98),Z762,Z762⟩,⟨Z1886,(R Z7269 u74 74),Z1886,Z1886⟩,⟨Z3087,(R (R (R Z7646 u21 21) u85 85) u98 98),Z3087,Z3087⟩,Z3978⟩,⟨⟨Z1184,(R (R Z6980 u21 21) u85 85),Z1184,Z1184⟩,⟨Z2146,(R Z7351 u89 89),Z2146,Z2146⟩,⟨Z3325,(R (R Z7713 u89 89) u105 105),Z3325,Z3325⟩,Z4326⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4690,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1463,(R Z7129 u98 98),Z1463,Z1463⟩,⟨(R (R Z2574 u82 82) u98 98),(R (R Z7498 u82 82) u83 83),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,Z3593⟩,⟨⟨Z567,(R Z6724 u105 105),Z567,Z567⟩,⟨(R u96 Z1652 96),(R (R Z7211 u74 74) u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R (R Z7576 u21 21) u83 83) u85 85),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z3773⟩,⟨⟨Z894,Z6898,Z894,Z894⟩,⟨Z1931,(R Z7286 u74 74),Z1931,Z1931⟩,⟨(R Z3130 u57 57),(R (R Z7662 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4080⟩,⟨⟨(R u96 Z1236 96),(R Z7019 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2212,Z7373,Z2212,Z2212⟩,⟨Z3378,(R Z7743 u98 98),Z3378,Z3378⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1325,(R Z7058 u98 98),Z1325,Z1325⟩,⟨Z2312,(R (R Z7416 u83 83) u105 105),Z2312,Z2312⟩,⟨Z3445,Z7774,Z3445,Z3445⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5375,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),Z7158,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2686 49),(R (R Z7519 u82 82) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3647⟩,⟨⟨(R Z643 u9 9),Z6792,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z7233 u21 21) u74 74) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2997,(R Z7600 u83 83),Z2997,Z2997⟩,Z3854⟩,⟨⟨Z1015,Z6938,Z1015,Z1015⟩,⟨Z2001,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2001,Z2001⟩,⟨(R u110 Z3201 110),(R (R Z7682 u21 21) u85 85),(R u110 Z3201 110),(R u110 Z3201 110)⟩,Z4170⟩⟩,⟨⟨⟨Z182,Z4562,Z182,Z182⟩,⟨Z1378,(R Z7092 u82 82),Z1378,Z1378⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z7438 u89 89),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3496,(R Z7818 u105 105),Z3496,Z3496⟩⟩,⟨⟨Z472,(R (R Z6121 u21 21) u85 85),Z472,Z472⟩,⟨(R u32 Z1573 32),(R (R Z7181 u74 74) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2755 u50 50),(R Z7538 u82 82),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3680⟩,⟨⟨(R Z697 u46 46),(R (R Z6821 u21 21) u85 85),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7255 u74 74) u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z3046 u115 115),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3874⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6962 u83 83),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z7338 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7699 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4256⟩⟩,⟨⟨⟨Z255,Z4652,Z255,Z255⟩,⟨(R u32 Z1430 32),(R (R Z7113 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 (R Z2471 u46 46) 48),Z7465,(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3543⟩,⟨⟨Z542,(R (R (R Z6455 u21 21) u85 85) u98 98),Z542,Z542⟩,⟨(R u96 Z1606 96),(R Z7199 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7554 u82 82),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3741⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6864 u105 105),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1893,(R (R Z7273 u74 74) u105 105),Z1893,Z1893⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R (R Z7650 u21 21) u85 85) u98 98),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4006⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6986 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R (R (R Z2186 u74 74) u98 98) u105 105) u108 108),(R (R Z7355 u98 98) u105 105),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u108 108),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u108 108)⟩,⟨Z3333,(R (R Z7717 u89 89) u105 105),Z3333,Z3333⟩,Z4342⟩⟩,⟨⟨⟨Z300,Z4700,Z300,Z300⟩,⟨Z1478,(R Z7136 u98 98),Z1478,Z1478⟩,⟨Z2648,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2648,Z2648⟩,Z3613⟩,⟨⟨Z590,Z6743,Z590,Z590⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2930 113),(R (R Z7580 u83 83) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3799⟩,⟨⟨Z941,(R (R Z6904 u74 74) u83 83),Z941,Z941⟩,⟨Z1943,(R Z7291 u74 74),Z1943,Z1943⟩,⟨Z3135,(R (R Z7666 u21 21) u85 85),Z3135,Z3135⟩,Z4102⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2237 u105 105) u108 108) u111 111),Z7394,(R (R (R Z2237 u105 105) u108 108) u111 111),(R (R (R Z2237 u105 105) u108 108) u111 111)⟩,⟨Z3392,(R (R Z7749 u98 98) u105 105),Z3392,Z3392⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z7066,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2316 u46 46),(R (R (R Z7424 u21 21) u85 85) u98 98),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3452,Z7784,Z3452,Z3452⟩⟩,⟨⟨Z375,Z5601,Z375,Z375⟩,⟨(R u32 Z1534 32),Z7163,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2698 49),(R (R (R Z7524 u82 82) u98 98) u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3656⟩,⟨⟨Z660,(R (R Z6799 u82 82) u105 105),Z660,Z660⟩,⟨Z1819,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1819,Z1819⟩,⟨Z3009,(R (R Z7605 u83 83) u105 105),Z3009,Z3009⟩,Z3858⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z6943,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2019,(R Z7324 u83 83),Z2019,Z2019⟩,⟨Z3222,(R (R Z7686 u21 21) u85 85),Z3222,Z3222⟩,Z4192⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4596,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7099 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7443 u89 89),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨Z3505,(R Z7822 u105 105),Z3505,Z3505⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6149,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),(R Z7185 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2781 u117 117),(R Z7542 u82 82),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3701⟩,⟨⟨(R u110 Z717 110),(R (R Z6825 u21 21) u85 85),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1871,(R Z7259 u74 74),Z1871,Z1871⟩,⟨(R Z3051 u115 115),(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3878⟩,⟨⟨Z1148,(R (R (R Z6972 u21 21) u85 85) u98 98),Z1148,Z1148⟩,⟨(R Z2105 u9 9),(R (R Z7342 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3317,(R Z7704 u89 89),Z3317,Z3317⟩,Z4276⟩⟩,⟨⟨⟨Z262,Z4664,Z262,Z262⟩,⟨(R u96 Z1445 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2509 113),Z7478,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3559⟩,⟨⟨Z550,(R (R Z6463 u21 21) u85 85),Z550,Z550⟩,⟨(R u32 Z1631 32),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2840,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z2840,Z2840⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6869,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,(R (R Z7277 u74 74) u105 105),Z1899,Z1899⟩,⟨Z3113,(R (R Z7654 u21 21) u85 85),Z3113,Z3113⟩,Z4028⟩,⟨⟨(R u32 Z1209 32),(R Z6992 u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2200,(R Z7359 u98 98),Z2200,Z2200⟩,⟨Z3351,(R Z7723 u89 89),Z3351,Z3351⟩,Z4352⟩⟩,⟨⟨⟨Z314,Z4722,Z314,Z314⟩,⟨(R Z1490 u21 21),Z7143,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3617⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6756 u74 74),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1723,(R (R Z7221 u74 74) u83 83),Z1723,Z1723⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7584 u83 83) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3817⟩,⟨⟨Z989,(R Z6909 u74 74),Z989,Z989⟩,⟨(R u110 Z1959 110),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z3153 u117 117),(R (R (R Z7670 u21 21) u85 85) u105 105),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4128⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z7045 u74 74),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2247 48),(R (R Z7401 u82 82) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3417,(R Z7754 u98 98),Z3417,Z3417⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨Z160,Z4530,Z160,Z160⟩,⟨Z1362,(R (R Z7082 u82 82) u83 83),Z1362,Z1362⟩,⟨(R u110 Z2330 110),(R (R Z7428 u21 21) u85 85),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3460,(R Z7799 u105 105),Z3460,Z3460⟩⟩,⟨⟨Z382,Z5634,Z382,Z382⟩,⟨(R u96 Z1548 96),Z7170,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2738,(R (R Z7528 u82 82) u98 98),Z2738,Z2738⟩,Z3665⟩,⟨⟨(R Z670 u69 69),(R Z6803 u82 82),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1828,(R (R (R Z7241 u74 74) u89 89) u105 105),Z1828,Z1828⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7611 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3863⟩,⟨⟨Z1107,(R (R Z6949 u82 82) u98 98),Z1107,Z1107⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7329 u83 83),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3236,(R (R (R Z7690 u89 89) u98 98) u105 105),Z3236,Z3236⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4610,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1413,(R Z7104 u83 83),Z1413,Z1413⟩,⟨(R u48 Z2403 48),(R Z7447 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3527,(R Z7831 u105 105),Z3527,Z3527⟩⟩,⟨⟨Z519,(R (R (R Z6187 u21 21) u74 74) u85 85),Z519,Z519⟩,⟨(R u32 Z1582 32),(R (R Z7189 u74 74) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2787,(R (R Z7546 u82 82) u105 105),Z2787,Z2787⟩,Z3710⟩,⟨⟨Z747,(R (R Z6832 u89 89) u105 105),Z747,Z747⟩,⟨Z1879,(R (R Z7265 u74 74) u105 105),Z1879,Z1879⟩,⟨Z3077,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3077,Z3077⟩,Z3885⟩,⟨⟨Z1167,(R (R Z6976 u21 21) u85 85),Z1167,Z1167⟩,⟨Z2136,(R (R Z7346 u89 89) u105 105),Z2136,Z2136⟩,⟨Z3321,(R Z7709 u89 89),Z3321,Z3321⟩,Z4294⟩⟩,⟨⟨⟨Z284,Z4674,Z284,Z284⟩,⟨(R u96 Z1452 96),(R (R Z7121 u89 89) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R Z7492 u82 82) u83 83),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,Z3572⟩,⟨⟨(R Z560 u67 67),Z6581,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1644 96),(R (R Z7207 u74 74) u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2867,(R (R (R Z7572 u21 21) u83 83) u85 85),Z2867,Z2867⟩,Z3765⟩,⟨⟨Z830,(R Z6888 u83 83),Z830,Z830⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7281 u74 74),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3120,(R (R Z7658 u21 21) u85 85),Z3120,Z3120⟩,Z4058⟩,⟨⟨(R u32 Z1221 32),(R Z7000 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,(R Z7363 u105 105),Z2205,Z2205⟩,⟨Z3361,(R Z7732 u89 89),Z3361,Z3361⟩,Z4372⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5116,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7148,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2672,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2672,Z2672⟩,Z3632⟩,⟨⟨Z626,(R Z6760 u74 74),Z626,Z626⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7225 u74 74) u83 83),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2984,(R (R (R Z7590 u83 83) u98 98) u105 105),Z2984,Z2984⟩,Z3829⟩,⟨⟨Z993,(R Z6913 u74 74),Z993,Z993⟩,⟨Z1977,(R Z7312 u82 82),Z1977,Z1977⟩,⟨Z3163,(R (R Z7674 u21 21) u85 85),Z3163,Z3163⟩,Z4142⟩,⟨⟨Z1309,(R Z7049 u74 74),Z1309,Z1309⟩,⟨(R u48 Z2255 48),(R Z7406 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3427,(R Z7758 u98 98),Z3427,Z3427⟩,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4462,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1317,(R Z7055 u83 83),Z1317,Z1317⟩,⟨Z2306,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2306,Z2306⟩,⟨Z3434,(R Z7768 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5342,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),(R Z7154 u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2677 u115 115),(R (R Z7516 u82 82) u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3641⟩,⟨⟨Z634,(R (R Z6781 u21 21) u85 85),Z634,Z634⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2994,(R (R Z7595 u83 83) u98 98),Z2994,Z2994⟩,Z3848⟩,⟨⟨Z1004,(R Z6932 u82 82),Z1004,Z1004⟩,⟨Z1993,(R Z7317 u82 82),Z1993,Z1993⟩,⟨Z3189,(R (R Z7679 u21 21) u85 85),Z3189,Z3189⟩,Z4162⟩⟩,⟨⟨⟨Z178,Z4546,Z178,Z178⟩,⟨Z1374,(R (R Z7088 u82 82) u105 105),Z1374,Z1374⟩,⟨(R u112 (R u110 Z2376 110) 112),(R (R Z7433 u21 21) u85 85),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3491,Z7811,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z443 65),(R Z6051 u83 83),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1559 96),(R (R Z7178 u74 74) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2749,(R Z7534 u82 82),Z2749,Z2749⟩,Z3675⟩,⟨⟨Z692,(R (R (R Z6818 u21 21) u85 85) u89 89),Z692,Z692⟩,⟨Z1840,(R (R (R Z7250 u74 74) u98 98) u105 105),Z1840,Z1840⟩,⟨Z3032,(R Z7620 u83 83),Z3032,Z3032⟩,Z3870⟩,⟨⟨(R Z1119 u21 21),(R Z6956 u82 82),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2038 48),(R (R Z7335 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7696 u89 89) u98 98),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4234⟩⟩,⟨⟨⟨Z247,Z4632,Z247,Z247⟩,⟨(R u32 Z1424 32),(R (R Z7110 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2408 48),(R Z7452 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3536⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z6401 u21 21) u83 83) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R Z7196 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2822,(R (R Z7551 u82 82) u105 105),Z2822,Z2822⟩,Z3735⟩,⟨⟨Z764,(R Z6846 u98 98),Z764,Z764⟩,⟨Z1887,(R Z7270 u74 74),Z1887,Z1887⟩,⟨Z3093,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3093,Z3093⟩,Z3986⟩,⟨⟨Z1194,(R (R Z6981 u21 21) u85 85),Z1194,Z1194⟩,⟨Z2151,(R Z7352 u89 89),Z2151,Z2151⟩,⟨Z3326,(R (R Z7714 u89 89) u105 105),Z3326,Z3326⟩,Z4330⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4692,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1466,(R (R Z7130 u98 98) u105 105),Z1466,Z1466⟩,⟨Z2628,(R (R Z7500 u82 82) u83 83),Z2628,Z2628⟩,Z3594⟩,⟨⟨Z568,(R Z6731 u74 74),Z568,Z568⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7212 u74 74) u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z7577 u21 21) u83 83) u85 85),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z3774⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z6901 u74 74),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1934,(R Z7287 u74 74),Z1934,Z1934⟩,⟨(R Z3131 u57 57),(R (R Z7663 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4086⟩,⟨⟨(R u96 Z1238 96),(R Z7020 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2214,Z7375,Z2214,Z2214⟩,⟨Z3380,(R Z7746 u98 98),Z3380,Z3380⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4490,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,Z7059,Z1327,Z1327⟩,⟨Z2313,(R Z7420 u83 83),Z2313,Z2313⟩,⟨Z3446,(R Z7776 u105 105),Z3446,Z3446⟩⟩,⟨⟨Z353,Z5436,Z353,Z353⟩,⟨(R u32 Z1531 32),Z7159,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2687 49),(R (R Z7521 u82 82) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3649⟩,⟨⟨(R Z644 u9 9),(R (R (R Z6794 u21 21) u82 82) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7234 u21 21) u74 74) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2998,(R Z7601 u83 83),Z2998,Z2998⟩,Z3855⟩,⟨⟨Z1034,(R Z6939 u105 105),Z1034,Z1034⟩,⟨Z2002,(R (R Z7321 u83 83) u89 89),Z2002,Z2002⟩,⟨(R u110 Z3203 110),(R (R Z7683 u21 21) u85 85),(R u110 Z3203 110),(R u110 Z3203 110)⟩,Z4178⟩⟩,⟨⟨⟨Z185,Z4566,Z185,Z185⟩,⟨Z1380,(R (R (R Z7095 u21 21) u83 83) u85 85),Z1380,Z1380⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z7439 u89 89),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3498,(R Z7819 u105 105),Z3498,Z3498⟩⟩,⟨⟨Z475,(R (R Z6123 u21 21) u85 85),Z475,Z475⟩,⟨(R u32 Z1574 32),(R Z7182 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2757 u50 50),(R (R Z7539 u82 82) u105 105),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3684⟩,⟨⟨Z705,(R (R (R Z6822 u21 21) u85 85) u105 105),Z705,Z705⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7256 u74 74) u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z3047 u115 115),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3875⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6963 u83 83),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z7339 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7700 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4258⟩⟩,⟨⟨⟨Z256,Z4654,Z256,Z256⟩,⟨(R u32 Z1432 32),(R (R Z7114 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u49 Z2501 49),Z7466,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3553⟩,⟨⟨Z544,(R (R Z6457 u21 21) u85 85),Z544,Z544⟩,⟨(R u96 Z1607 96),(R Z7200 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7561 u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3756⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6865 u105 105),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1894,(R (R Z7274 u74 74) u105 105),Z1894,Z1894⟩,⟨Z3105,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3105,Z3105⟩,Z4014⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6987 u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2189,(R Z7356 u98 98),Z2189,Z2189⟩,⟨Z3335,(R Z7718 u89 89),Z3335,Z3335⟩,Z4344⟩⟩,⟨⟨⟨Z303,Z4702,Z303,Z303⟩,⟨Z1479,(R Z7138 u105 105),Z1479,Z1479⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7504 u21 21) u82 82) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3614⟩,⟨⟨Z591,(R (R Z6750 u74 74) u82 82),Z591,Z591⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7217 u74 74) u83 83) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2946,(R (R (R Z7581 u83 83) u89 89) u105 105),Z2946,Z2946⟩,Z3806⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1948 u46 46),(R Z7292 u74 74),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3137,(R (R (R Z7667 u21 21) u85 85) u105 105),Z3137,Z3137⟩,Z4104⟩,⟨⟨(R u96 Z1245 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2238 u105 105) u108 108) u111 111),Z7397,(R (R (R Z2238 u105 105) u108 108) u111 111),(R (R (R Z2238 u105 105) u108 108) u111 111)⟩,⟨Z3395,(R (R Z7750 u98 98) u105 105),Z3395,Z3395⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4506,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7069 u83 83),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2318 u46 46),(R (R Z7425 u21 21) u85 85),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3454,Z7790,Z3454,Z3454⟩⟩,⟨⟨Z377,Z5603,Z377,Z377⟩,⟨(R u32 Z1535 32),Z7164,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2705 u21 21),(R (R Z7525 u82 82) u98 98),(R Z2705 u21 21),(R Z2705 u21 21)⟩,Z3660⟩,⟨⟨(R Z665 u69 69),(R Z6800 u82 82),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1820,(R (R (R Z7238 u74 74) u89 89) u98 98),Z1820,Z1820⟩,⟨Z3018,(R Z7607 u83 83),Z3018,Z3018⟩,Z3859⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z6945,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2022,(R (R Z7325 u83 83) u105 105),Z2022,Z2022⟩,⟨Z3229,(R (R Z7687 u21 21) u85 85),Z3229,Z3229⟩,Z4194⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4598,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7100 u83 83) u105 105),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7444 u98 98),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3506,(R Z7824 u105 105),Z3506,Z3506⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6151,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1579 32),(R Z7186 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2782 u117 117),(R Z7543 u82 82),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3703⟩,⟨⟨Z724,(R (R Z6826 u21 21) u85 85),Z724,Z724⟩,⟨Z1873,(R Z7260 u74 74),Z1873,Z1873⟩,⟨Z3052,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3052,Z3052⟩,Z3879⟩,⟨⟨Z1154,(R (R Z6973 u21 21) u85 85),Z1154,Z1154⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7343 u89 89) u98 98),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3318,(R (R Z7705 u89 89) u105 105),Z3318,Z3318⟩,Z4278⟩⟩,⟨⟨⟨Z263,Z4666,Z263,Z263⟩,⟨(R u96 Z1446 96),(R (R Z7118 u89 89) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2510 113),Z7487,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3560⟩,⟨⟨Z551,(R (R (R Z6465 u21 21) u85 85) u105 105),Z551,Z551⟩,⟨(R u32 Z1632 32),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2841,(R (R (R Z7569 u21 21) u83 83) u85 85),Z2841,Z2841⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6870,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1919 u69 69),(R Z7278 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3114,(R (R Z7655 u21 21) u85 85),Z3114,Z3114⟩,Z4030⟩,⟨⟨(R u32 Z1212 32),(R (R Z6994 u98 98) u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2202,(R Z7360 u98 98),Z2202,Z2202⟩,⟨Z3352,(R Z7724 u89 89),Z3352,Z3352⟩,Z4354⟩⟩,⟨⟨⟨Z315,Z4730,Z315,Z315⟩,⟨Z1502,(R Z7145 u105 105),Z1502,Z1502⟩,⟨Z2665,(R (R (R Z7508 u21 21) u82 82) u85 85),Z2665,Z2665⟩,Z3618⟩,⟨⟨Z618,(R (R Z6757 u74 74) u105 105),Z618,Z618⟩,⟨(R Z1733 u50 50),(R (R Z7222 u74 74) u83 83),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7585 u83 83) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3821⟩,⟨⟨Z990,(R (R Z6910 u74 74) u105 105),Z990,Z990⟩,⟨Z1960,(R (R Z7309 u82 82) u89 89),Z1960,Z1960⟩,⟨(R Z3156 u117 117),(R (R (R Z7671 u21 21) u85 85) u105 105),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4130⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R Z7046 u74 74) u105 105),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7403 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3418,(R Z7755 u98 98),Z3418,Z3418⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4532,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1363,(R (R (R Z7083 u21 21) u82 82) u85 85),Z1363,Z1363⟩,⟨(R u110 Z2331 110),(R (R Z7429 u21 21) u85 85),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3465,(R Z7800 u105 105),Z3465,Z3465⟩⟩,⟨⟨Z391,Z5733,Z391,Z391⟩,⟨(R u96 Z1549 96),(R Z7173 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2742,(R (R Z7529 u82 82) u98 98),Z2742,Z2742⟩,Z3666⟩,⟨⟨Z671,(R (R (R Z6806 u21 21) u83 83) u85 85),Z671,Z671⟩,⟨Z1830,(R (R Z7242 u74 74) u89 89),Z1830,Z1830⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7613 u83 83) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3864⟩,⟨⟨Z1108,(R Z6951 u82 82),Z1108,Z1108⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7330 u83 83),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3248,(R (R Z7691 u89 89) u98 98),Z3248,Z3248⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4614,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1414 32),(R Z7105 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2404 48),(R Z7448 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3528,Z7833,Z3528,Z3528⟩⟩,⟨⟨Z522,(R (R Z6247 u21 21) u85 85),Z522,Z522⟩,⟨(R u96 Z1599 96),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2803,(R (R Z7547 u82 82) u105 105),Z2803,Z2803⟩,Z3716⟩,⟨⟨Z748,(R Z6835 u89 89),Z748,Z748⟩,⟨Z1880,(R Z7266 u74 74),Z1880,Z1880⟩,⟨Z3078,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3078,Z3078⟩,Z3886⟩,⟨⟨Z1168,(R (R Z6977 u21 21) u85 85),Z1168,Z1168⟩,⟨Z2138,(R Z7347 u89 89),Z2138,Z2138⟩,⟨Z3322,(R Z7710 u89 89),Z3322,Z3322⟩,Z4296⟩⟩,⟨⟨⟨Z287,Z4680,Z287,Z287⟩,⟨(R u96 Z1456 96),(R Z7124 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2549 113),(R (R Z7493 u82 82) u83 83),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩,⟨⟨(R Z562 u67 67),Z6675,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1645 96),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2873,(R (R (R Z7573 u21 21) u83 83) u85 85),Z2873,Z2873⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6889 u21 21) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,(R Z7282 u74 74),Z1924,Z1924⟩,⟨Z3121,(R (R Z7659 u21 21) u85 85),Z3121,Z3121⟩,Z4062⟩,⟨⟨(R u96 Z1229 96),Z7001,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2206,Z7365,Z2206,Z2206⟩,⟨Z3366,(R Z7737 u98 98),Z3366,Z3366⟩,Z4374⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5122,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7149,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2673,(R (R (R Z7512 u82 82) u89 89) u98 98),Z2673,Z2673⟩,Z3633⟩,⟨⟨Z627,(R Z6761 u74 74),Z627,Z627⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7226 u74 74) u83 83),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2985,(R (R Z7591 u83 83) u98 98),Z2985,Z2985⟩,Z3830⟩,⟨⟨Z996,(R Z6914 u74 74),Z996,Z996⟩,⟨Z1978,(R (R Z7313 u82 82) u105 105),Z1978,Z1978⟩,⟨(R Z3179 u46 46),(R (R Z7675 u21 21) u85 85),(R Z3179 u46 46),(R Z3179 u46 46)⟩,Z4146⟩,⟨⟨Z1312,(R Z7050 u74 74),Z1312,Z1312⟩,⟨(R u48 Z2259 48),(R Z7407 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3428,(R Z7759 u98 98),Z3428,Z3428⟩,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R (R Z7056 u21 21) u85 85),Z1322,Z1322⟩,⟨Z2307,(R (R Z7413 u83 83) u98 98),Z2307,Z2307⟩,⟨Z3437,(R Z7769 u105 105),Z3437,Z3437⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5345,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),(R Z7155 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2678 u115 115),(R (R Z7517 u82 82) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3642⟩,⟨⟨Z638,(R Z6783 u98 98),Z638,Z638⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2995,(R Z7597 u83 83),Z2995,Z2995⟩,Z3849⟩,⟨⟨Z1005,(R (R Z6934 u21 21) u85 85),Z1005,Z1005⟩,⟨Z1994,(R Z7318 u82 82),Z1994,Z1994⟩,⟨(R u110 Z3190 110),(R (R Z7680 u21 21) u85 85),(R u110 Z3190 110),(R u110 Z3190 110)⟩,Z4164⟩⟩,⟨⟨⟨Z180,Z4550,Z180,Z180⟩,⟨Z1375,(R Z7089 u82 82),Z1375,Z1375⟩,⟨(R u112 (R u110 Z2377 110) 112),(R (R Z7434 u89 89) u98 98),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3493,Z7812,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R (R Z6053 u21 21) u85 85),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u96 Z1560 96),(R Z7179 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2750,(R Z7536 u82 82),Z2750,Z2750⟩,Z3677⟩,⟨⟨(R Z694 u46 46),(R (R (R Z6819 u21 21) u85 85) u98 98),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1843,(R (R Z7251 u74 74) u98 98),Z1843,Z1843⟩,⟨Z3041,(R Z7627 u83 83),Z3041,Z3041⟩,Z3872⟩,⟨⟨Z1137,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1137,Z1137⟩,⟨(R u48 Z2039 48),(R (R (R Z7336 u21 21) u85 85) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7697 u89 89),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4236⟩⟩,⟨⟨⟨Z250,Z4642,Z250,Z250⟩,⟨(R u32 Z1425 32),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2409 48),Z7462,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3538⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R Z7197 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2823,(R Z7552 u82 82),Z2823,Z2823⟩,Z3737⟩,⟨⟨Z767,Z6860,Z767,Z767⟩,⟨Z1891,(R Z7271 u74 74),Z1891,Z1891⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7648 u21 21) u85 85) u98 98),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z3990⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6982 u89 89) u98 98),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2156,(R Z7353 u98 98),Z2156,Z2156⟩,⟨Z3327,(R (R Z7715 u89 89) u105 105),Z3327,Z3327⟩,Z4334⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4696,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1472,(R Z7131 u98 98),Z1472,Z1472⟩,⟨Z2646,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z2646,Z2646⟩,Z3595⟩,⟨⟨Z587,(R (R Z6736 u21 21) u85 85),Z587,Z587⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7214 u74 74) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2921 113),(R (R (R Z7578 u83 83) u89 89) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3793⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z6902 u74 74),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1936,(R Z7289 u74 74),Z1936,Z1936⟩,⟨Z3132,(R (R Z7664 u21 21) u85 85),Z3132,Z3132⟩,Z4094⟩,⟨⟨(R u96 Z1241 96),(R (R Z7039 u74 74) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2235,(R Z7380 u105 105),Z2235,Z2235⟩,⟨Z3384,(R Z7747 u98 98),Z3384,Z3384⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4492,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1333,Z7060,Z1333,Z1333⟩,⟨Z2314,(R Z7422 u83 83),Z2314,Z2314⟩,⟨Z3447,(R Z7779 u105 105),Z3447,Z3447⟩⟩,⟨⟨Z354,Z5455,Z354,Z354⟩,⟨(R u32 Z1532 32),Z7160,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 Z2692 49),(R (R Z7522 u82 82) u98 98),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3651⟩,⟨⟨Z645,(R (R Z6796 u82 82) u98 98),Z645,Z645⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2999,(R Z7602 u83 83),Z2999,Z2999⟩,Z3856⟩,⟨⟨Z1035,Z6940,Z1035,Z1035⟩,⟨Z2015,(R (R Z7322 u83 83) u98 98),Z2015,Z2015⟩,⟨(R Z3206 u128 128),(R (R Z7684 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4182⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4570,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1385,(R (R Z7096 u83 83) u89 89),Z1385,Z1385⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7441 u89 89),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨Z3500,(R Z7820 u105 105),Z3500,Z3500⟩⟩,⟨⟨Z478,Z6137,Z478,Z478⟩,⟨(R u32 Z1575 32),(R Z7183 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2759 u50 50),(R Z7540 u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3697⟩,⟨⟨(R u110 Z706 110),(R (R Z6823 u21 21) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z7257 u74 74),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z3049 u115 115),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3876⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z6964 u83 83) u105 105),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z7340 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7702 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4264⟩⟩,⟨⟨⟨Z257,Z4656,Z257,Z257⟩,⟨(R u96 Z1440 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7471 u105 105),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3555⟩,⟨⟨Z545,(R (R Z6459 u21 21) u85 85),Z545,Z545⟩,⟨(R u96 Z1608 96),(R Z7201 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7565 u82 82),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3758⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6866 u105 105),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1896,(R (R Z7275 u74 74) u105 105),Z1896,Z1896⟩,⟨Z3108,(R (R Z7652 u21 21) u85 85),Z3108,Z3108⟩,Z4022⟩,⟨⟨(R u32 Z1203 32),(R Z6989 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2191,(R Z7357 u98 98),Z2191,Z2191⟩,⟨Z3337,(R Z7719 u89 89),Z3337,Z3337⟩,Z4346⟩⟩,⟨⟨⟨Z309,Z4706,Z309,Z309⟩,⟨Z1485,Z7141,Z1485,Z1485⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3615⟩,⟨⟨Z599,(R (R Z6751 u74 74) u83 83),Z599,Z599⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7219 u74 74) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2958,(R (R Z7582 u83 83) u89 89),Z2958,Z2958⟩,Z3810⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6906 u74 74) u89 89),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1950 u46 46),(R (R Z7295 u21 21) u85 85),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3143,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3143,Z3143⟩,Z4114⟩,⟨⟨(R u96 Z1247 96),(R (R Z7043 u74 74) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2241 u105 105) u111 111),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3397,(R (R Z7752 u98 98) u105 105),Z3397,Z3397⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨Z141,Z4518,Z141,Z141⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z7070 u21 21) u85 85),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R Z2319 u46 46),(R (R Z7426 u21 21) u85 85),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3455,Z7795,Z3455,Z3455⟩⟩,⟨⟨Z378,Z5618,Z378,Z378⟩,⟨(R u96 Z1546 96),Z7165,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2734,(R (R Z7526 u82 82) u98 98),Z2734,Z2734⟩,Z3661⟩,⟨⟨(R Z666 u69 69),(R Z6801 u82 82),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1821,(R (R Z7239 u74 74) u89 89),Z1821,Z1821⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7608 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3860⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7327 u83 83),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3234,(R (R Z7688 u89 89) u98 98),Z3234,Z3234⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4602,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7101 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u110 Z2399 110),(R Z7445 u98 98),(R u110 Z2399 110),(R u110 Z2399 110)⟩,⟨Z3510,(R Z7827 u105 105),Z3510,Z3510⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6163,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1580 32),(R Z7187 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2783 u117 117),(R Z7544 u82 82),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3704⟩,⟨⟨Z735,(R (R Z6827 u21 21) u85 85),Z735,Z735⟩,⟨Z1874,(R Z7262 u74 74),Z1874,Z1874⟩,⟨Z3054,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3054,Z3054⟩,Z3880⟩,⟨⟨Z1155,(R (R Z6974 u21 21) u85 85),Z1155,Z1155⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7344 u89 89),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3319,(R Z7706 u89 89),Z3319,Z3319⟩,Z4286⟩⟩,⟨⟨⟨Z267,Z4668,Z267,Z267⟩,⟨(R u96 Z1450 96),(R Z7119 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3561⟩,⟨⟨Z557,(R (R (R Z6467 u21 21) u85 85) u105 105),Z557,Z557⟩,⟨(R u32 Z1642 32),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2864,(R (R (R Z7570 u21 21) u83 83) u85 85),Z2864,Z2864⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6878,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7279 u74 74),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z3115,(R (R Z7656 u21 21) u85 85),Z3115,Z3115⟩,Z4032⟩,⟨⟨(R u32 Z1215 32),(R Z6995 u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2203,(R Z7361 u98 98),Z2203,Z2203⟩,⟨Z3357,(R Z7727 u89 89),Z3357,Z3357⟩,Z4358⟩⟩,⟨⟨⟨Z316,Z4831,Z316,Z316⟩,⟨Z1508,Z7146,Z1508,Z1508⟩,⟨Z2668,(R (R (R Z7509 u21 21) u82 82) u85 85),Z2668,Z2668⟩,Z3619⟩,⟨⟨Z621,(R Z6758 u74 74),Z621,Z621⟩,⟨(R Z1734 u2 2),(R (R Z7223 u74 74) u83 83),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7586 u83 83) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3823⟩,⟨⟨Z991,(R Z6911 u74 74),Z991,Z991⟩,⟨(R u110 Z1970 110),(R (R Z7310 u82 82) u98 98),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z3157 u117 117),(R (R (R Z7672 u21 21) u85 85) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4136⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z7047 u74 74),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2253 48),(R (R Z7404 u82 82) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3420,(R Z7756 u98 98),Z3420,Z3420⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4534,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1371,(R (R Z7084 u82 82) u89 89),Z1371,Z1371⟩,⟨Z2341,(R (R Z7430 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3467,(R Z7801 u105 105),Z3467,Z3467⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5743,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1556 96),(R (R Z7174 u74 74) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2743,(R (R Z7530 u82 82) u98 98),Z2743,Z2743⟩,Z3668⟩,⟨⟨Z676,(R (R Z6808 u83 83) u98 98),Z676,Z676⟩,⟨Z1831,(R (R Z7243 u74 74) u89 89),Z1831,Z1831⟩,⟨Z3026,(R (R Z7615 u83 83) u105 105),Z3026,Z3026⟩,Z3866⟩,⟨⟨Z1112,(R (R Z6952 u82 82) u105 105),Z1112,Z1112⟩,⟨(R Z2029 u111 111),(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3250,(R (R Z7692 u89 89) u98 98),Z3250,Z3250⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4618,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1418 32),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2405 48),(R Z7449 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3531⟩,⟨⟨Z531,(R (R Z6303 u21 21) u85 85),Z531,Z531⟩,⟨(R u96 Z1600 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2810 u51 51),(R (R Z7548 u82 82) u105 105),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3719⟩,⟨⟨Z749,(R (R Z6841 u98 98) u105 105),Z749,Z749⟩,⟨Z1881,(R Z7267 u74 74),Z1881,Z1881⟩,⟨Z3080,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3080,Z3080⟩,Z3931⟩,⟨⟨(R Z1172 u21 21),(R (R Z6978 u21 21) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2144,(R Z7348 u89 89),Z2144,Z2144⟩,⟨Z3323,(R Z7711 u89 89),Z3323,Z3323⟩,Z4306⟩⟩,⟨⟨⟨Z288,Z4682,Z288,Z288⟩,⟨(R u96 Z1457 96),(R Z7125 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2550 113),(R (R (R Z7494 u82 82) u83 83) u105 105),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨(R Z564 u67 67),Z6716,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1648 96),(R (R Z7209 u74 74) u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2879,(R (R (R Z7574 u21 21) u83 83) u85 85),Z2879,Z2879⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6891 u98 98),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1925,(R Z7283 u74 74),Z1925,Z1925⟩,⟨Z3125,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3125,Z3125⟩,Z4072⟩,⟨⟨(R u96 Z1232 96),(R Z7009 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,Z7368,Z2209,Z2209⟩,⟨Z3372,(R Z7739 u98 98),Z3372,Z3372⟩,Z4386⟩⟩,⟨⟨⟨Z334,Z5150,Z334,Z334⟩,⟨(R (R Z1518 u85 85) u89 89),Z7150,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2674,(R (R Z7513 u82 82) u89 89),Z2674,Z2674⟩,Z3635⟩,⟨⟨Z628,(R Z6762 u74 74),Z628,Z628⟩,⟨Z1765,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z1765,Z1765⟩,⟨Z2988,(R (R Z7592 u83 83) u98 98),Z2988,Z2988⟩,Z3831⟩,⟨⟨Z998,(R Z6916 u74 74),Z998,Z998⟩,⟨Z1983,(R Z7314 u82 82),Z1983,Z1983⟩,⟨(R Z3181 u46 46),(R (R Z7676 u21 21) u85 85),(R Z3181 u46 46),(R Z3181 u46 46)⟩,Z4150⟩,⟨⟨Z1313,(R Z7051 u74 74),Z1313,Z1313⟩,⟨(R u48 Z2260 48),(R Z7408 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3430,(R Z7760 u98 98),Z3430,Z3430⟩,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4478,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1324,(R Z7057 u89 89),Z1324,Z1324⟩,⟨Z2308,(R Z7415 u83 83),Z2308,Z2308⟩,⟨Z3439,Z7773,Z3439,Z3439⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5368,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R Z7156 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2682 49),(R (R Z7518 u82 82) u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3644⟩,⟨⟨(R Z640 u9 9),Z6787,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1796,(R (R (R Z7232 u21 21) u74 74) u85 85),Z1796,Z1796⟩,⟨Z2996,(R (R Z7598 u83 83) u105 105),Z2996,Z2996⟩,Z3852⟩,⟨⟨Z1014,(R Z6936 u98 98),Z1014,Z1014⟩,⟨Z1996,(R Z7319 u82 82),Z1996,Z1996⟩,⟨(R u110 Z3192 110),(R (R Z7681 u21 21) u85 85),(R u110 Z3192 110),(R u110 Z3192 110)⟩,Z4166⟩⟩,⟨⟨⟨Z181,Z4554,Z181,Z181⟩,⟨Z1376,(R Z7091 u82 82),Z1376,Z1376⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z7435 u89 89),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3495,Z7816,Z3495,Z3495⟩⟩,⟨⟨Z471,(R (R Z6055 u21 21) u85 85),Z471,Z471⟩,⟨Z1572,(R Z7180 u74 74),Z1572,Z1572⟩,⟨Z2754,(R Z7537 u82 82),Z2754,Z2754⟩,Z3679⟩,⟨⟨(R Z695 u46 46),(R (R Z6820 u21 21) u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1854,(R (R Z7252 u74 74) u98 98),Z1854,Z1854⟩,⟨Z3044,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3044,Z3044⟩,Z3873⟩,⟨⟨Z1141,(R (R Z6961 u83 83) u98 98),Z1141,Z1141⟩,⟨(R u48 Z2041 48),(R (R Z7337 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7698 u89 89) u105 105),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4246⟩⟩,⟨⟨⟨Z251,Z4650,Z251,Z251⟩,⟨(R u32 Z1426 32),(R (R Z7112 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2411 48),Z7463,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3540⟩,⟨⟨Z539,(R (R (R Z6453 u21 21) u85 85) u98 98),Z539,Z539⟩,⟨(R u96 Z1605 96),(R Z7198 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2833,(R Z7553 u82 82),Z2833,Z2833⟩,Z3739⟩,⟨⟨(R Z771 u80 80),(R Z6863 u105 105),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1892,(R (R Z7272 u74 74) u105 105),Z1892,Z1892⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R (R Z7649 u21 21) u85 85) u98 98),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z3996⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6985 u89 89) u105 105),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2157 u46 46),(R Z7354 u98 98),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3328,(R (R Z7716 u89 89) u105 105),Z3328,Z3328⟩,Z4338⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4698,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1473,(R Z7132 u98 98),Z1473,Z1473⟩,⟨Z2647,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z2647,Z2647⟩,Z3596⟩,⟨⟨Z588,Z6740,Z588,Z588⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2924 113),(R (R Z7579 u83 83) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3794⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z6903 u74 74) u82 82),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1937,(R Z7290 u74 74),Z1937,Z1937⟩,⟨Z3134,(R (R Z7665 u21 21) u85 85),Z3134,Z3134⟩,Z4096⟩,⟨⟨(R u96 Z1242 96),(R (R Z7040 u74 74) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2236 u105 105) u108 108) u111 111),(R Z7381 u105 105),(R (R (R Z2236 u105 105) u108 108) u111 111),(R (R (R Z2236 u105 105) u108 108) u111 111)⟩,⟨Z3385,(R (R Z7748 u98 98) u105 105),Z3385,Z3385⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4494,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7061 u105 105),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2315,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2315,Z2315⟩,⟨Z3451,(R Z7780 u105 105),Z3451,Z3451⟩⟩,⟨⟨Z374,Z5591,Z374,Z374⟩,⟨(R u32 Z1533 32),Z7161,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 Z2693 49),(R (R Z7523 u82 82) u98 98),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3654⟩,⟨⟨Z647,(R Z6798 u82 82),Z647,Z647⟩,⟨Z1818,(R (R (R Z7236 u21 21) u74 74) u85 85),Z1818,Z1818⟩,⟨Z3006,(R Z7603 u83 83),Z3006,Z3006⟩,Z3857⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z6941,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2016,(R Z7323 u83 83),Z2016,Z2016⟩,⟨Z3211,(R (R Z7685 u21 21) u85 85),Z3211,Z3211⟩,Z4186⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4594,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1396,(R (R Z7097 u83 83) u98 98),Z1396,Z1396⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z7442 u89 89),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3503,(R Z7821 u105 105),Z3503,Z3503⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6139,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),(R Z7184 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2772,(R Z7541 u82 82),Z2772,Z2772⟩,Z3699⟩,⟨⟨(R u110 Z707 110),(R (R Z6824 u21 21) u85 85),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z7258 u74 74) u105 105),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z3050 u115 115),(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3877⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2084,(R (R Z7341 u21 21) u85 85),Z2084,Z2084⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7703 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4270⟩⟩,⟨⟨⟨Z261,Z4660,Z261,Z261⟩,⟨(R u96 Z1444 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2508 113),Z7474,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3557⟩,⟨⟨Z548,(R (R Z6461 u21 21) u85 85),Z548,Z548⟩,⟨(R u32 Z1628 32),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3759⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6868 u105 105),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1897,(R (R Z7276 u74 74) u105 105),Z1897,Z1897⟩,⟨Z3109,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3109,Z3109⟩,Z4024⟩,⟨⟨(R u32 Z1206 32),(R Z6991 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2197,(R Z7358 u98 98),Z2197,Z2197⟩,⟨Z3339,(R Z7720 u89 89),Z3339,Z3339⟩,Z4350⟩⟩,⟨⟨⟨Z310,Z4714,Z310,Z310⟩,⟨(R Z1488 u21 21),Z7142,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7506 u21 21) u82 82) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3616⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7220 u74 74) u83 83) u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2959,(R (R Z7583 u83 83) u89 89),Z2959,Z2959⟩,Z3813⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6907 u74 74) u98 98),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u110 Z1958 110),(R Z7297 u98 98),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z3152 u117 117),(R (R (R Z7669 u21 21) u85 85) u105 105),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4126⟩,⟨⟨Z1255,(R Z7044 u74 74),Z1255,Z1255⟩,⟨(R u48 Z2243 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3412,(R (R Z7753 u98 98) u105 105),Z3412,Z3412⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨Z158,Z4526,Z158,Z158⟩,⟨Z1360,(R Z7072 u98 98),Z1360,Z1360⟩,⟨(R u110 Z2329 110),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3456,(R Z7797 u105 105),Z3456,Z3456⟩⟩,⟨⟨Z380,Z5633,Z380,Z380⟩,⟨(R u96 Z1547 96),Z7167,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2737,(R (R Z7527 u82 82) u98 98),Z2737,Z2737⟩,Z3663⟩,⟨⟨(R Z669 u69 69),(R Z6802 u82 82),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1822,(R (R Z7240 u74 74) u89 89),Z1822,Z1822⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7609 u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3861⟩,⟨⟨Z1095,(R (R Z6948 u82 82) u89 89),Z1095,Z1095⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7328 u83 83),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3235,(R (R Z7689 u89 89) u98 98),Z3235,Z3235⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4606,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7102 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7446 u98 98) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,(R Z7830 u105 105),Z3512,Z3512⟩⟩,⟨⟨Z512,(R (R (R Z6185 u21 21) u74 74) u85 85),Z512,Z512⟩,⟨(R u32 Z1581 32),(R (R Z7188 u74 74) u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2785 u117 117),(R Z7545 u82 82),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3706⟩,⟨⟨Z745,(R (R Z6828 u21 21) u85 85),Z745,Z745⟩,⟨Z1875,(R Z7263 u74 74),Z1875,Z1875⟩,⟨Z3075,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3075,Z3075⟩,Z3881⟩,⟨⟨Z1166,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1166,Z1166⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7345 u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3320,(R Z7707 u89 89),Z3320,Z3320⟩,Z4288⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4672,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1451 96),(R Z7120 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2519 113),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3564⟩,⟨⟨(R Z559 u67 67),(R (R Z6489 u21 21) u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1643 96),(R (R Z7206 u74 74) u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2865,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),Z2865,Z2865⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6887 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7280 u74 74),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3119,(R (R Z7657 u21 21) u85 85),Z3119,Z3119⟩,Z4050⟩,⟨⟨(R u32 Z1216 32),(R Z6999 u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2204,Z7362,Z2204,Z2204⟩,⟨Z3359,(R Z7729 u89 89),Z3359,Z3359⟩,Z4362⟩⟩,⟨⟨⟨Z320,Z5060,Z320,Z320⟩,⟨(R (R Z1513 u85 85) u89 89),Z7147,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2671,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2671,Z2671⟩,Z3620⟩,⟨⟨Z622,(R Z6759 u74 74),Z622,Z622⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z7224 u74 74) u83 83),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2983,(R (R Z7589 u83 83) u98 98),Z2983,Z2983⟩,Z3825⟩,⟨⟨Z992,(R Z6912 u74 74),Z992,Z992⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z7311 u82 82),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z3158,(R (R Z7673 u21 21) u85 85),Z3158,Z3158⟩,Z4138⟩,⟨⟨Z1307,(R Z7048 u74 74),Z1307,Z1307⟩,⟨(R u48 Z2254 48),(R Z7405 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3424,(R Z7757 u98 98),Z3424,Z3424⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4536,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1372,(R (R Z7085 u82 82) u98 98),Z1372,Z1372⟩,⟨(R (R Z2347 u105 105) u111 111),(R (R Z7431 u21 21) u85 85),(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3488,Z7804,Z3488,Z3488⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5772,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1557 96),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2744,(R Z7531 u82 82),Z2744,Z2744⟩,Z3670⟩,⟨⟨Z677,(R Z6810 u83 83),Z677,Z677⟩,⟨Z1833,(R (R Z7245 u74 74) u89 89),Z1833,Z1833⟩,⟨Z3029,(R (R Z7616 u83 83) u105 105),Z3029,Z3029⟩,Z3868⟩,⟨⟨Z1113,(R Z6953 u82 82),Z1113,Z1113⟩,⟨(R u48 Z2032 48),(R (R (R Z7333 u21 21) u85 85) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3252,(R (R Z7693 u89 89) u98 98),Z3252,Z3252⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4624,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1419 32),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2406 48),(R Z7450 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3533⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R (R Z6355 u21 21) u82 82) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z7192 u74 74) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2813 u51 51),(R (R Z7549 u82 82) u105 105),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3724⟩,⟨⟨Z761,(R Z6842 u98 98),Z761,Z761⟩,⟨Z1885,(R Z7268 u74 74),Z1885,Z1885⟩,⟨Z3082,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z3082,Z3082⟩,Z3974⟩,⟨⟨Z1173,(R (R Z6979 u21 21) u85 85),Z1173,Z1173⟩,⟨Z2145,(R Z7350 u89 89),Z2145,Z2145⟩,⟨Z3324,(R (R Z7712 u89 89) u105 105),Z3324,Z3324⟩,Z4318⟩⟩,⟨⟨⟨Z293,Z4686,Z293,Z293⟩,⟨(R u96 Z1458 96),(R Z7126 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2553 113),(R (R Z7497 u82 82) u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩,⟨⟨Z565,(R (R Z6719 u21 21) u85 85),Z565,Z565⟩,⟨(R u96 Z1649 96),(R (R Z7210 u74 74) u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R (R Z7575 u21 21) u83 83) u85 85),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6894 u105 105),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1930,(R Z7284 u74 74),Z1930,Z1930⟩,⟨(R Z3127 u57 57),(R (R Z7661 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4078⟩,⟨⟨(R u96 Z1235 96),(R Z7016 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2211,Z7369,Z2211,Z2211⟩,⟨Z3375,(R (R Z7741 u98 98) u105 105),Z3375,Z3375⟩,Z4392⟩⟩,⟨⟨⟨Z335,Z5236,Z335,Z335⟩,⟨Z1519,(R Z7152 u105 105),Z1519,Z1519⟩,⟨(R Z2675 u115 115),(R (R Z7514 u82 82) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3637⟩,⟨⟨Z632,(R (R Z6767 u21 21) u85 85),Z632,Z632⟩,⟨Z1770,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z1770,Z1770⟩,⟨Z2991,(R (R Z7593 u83 83) u98 98),Z2991,Z2991⟩,Z3842⟩,⟨⟨Z999,(R (R Z6920 u21 21) u85 85),Z999,Z999⟩,⟨Z1989,(R Z7315 u82 82),Z1989,Z1989⟩,⟨(R Z3182 u46 46),(R (R Z7677 u21 21) u85 85),(R Z3182 u46 46),(R Z3182 u46 46)⟩,Z4154⟩,⟨⟨Z1315,(R Z7052 u74 74),Z1315,Z1315⟩,⟨(R u48 Z2261 48),(R Z7409 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3432,(R Z7761 u98 98),Z3432,Z3432⟩,Z4454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32394 ok32394)
