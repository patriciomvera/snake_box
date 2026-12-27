import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28243 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 900812289283219496) (lf 548875) (lf 548875)) (node (lf 11879686313) (lf 7748515294555805351950) (lf 11879686313) (lf 11879686313)) (lf 1728595) (lf 66528440393817)) (node (node (lf 918820095555379332) (lf 7379481339386699038744) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16845889723) (lf 135253084520516) (lf 16845889723) (lf 16845889723)) (lf 14564384969) (lf 3178761)) (node (node (lf 120409073885339) (lf 91268592222216) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172896167502018) (lf 9076545771971115532324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523603999) (lf 3342661)) (node (node (lf 1035923583082487942) (lf 9224110704167666089996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99740291179273090748661770) (lf 137452107808836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8255266891) (lf 3506553))) (node (node (node (lf 9597689991) (lf 918829986596020270) (lf 9597689991) (lf 9597689991)) (node (lf 958517) (lf 9002920913168100835342) (lf 958517) (lf 958517)) (lf 5973385299) (lf 69827377979483)) (node (node (lf 113810124955783) (lf 9150485879449511854132) (lf 113810124955783) (lf 113810124955783)) (node (lf 12684992669) (lf 1720402) (lf 12684992669) (lf 12684992669)) (lf 50033349713947) (lf 3408153)) (node (node (lf 121506572230797) (lf 9002920909869565952008) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393151111) (lf 8560235096289913225252) (lf 118211393151111) (lf 118211393151111)) (lf 1810641) (lf 3227987)) (node (node (lf 97318121824393) (lf 8560181039900245147660) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 9076897071433748742214) (lf 112713566560397) (lf 112713566560397)) (lf 132506722107568) (lf 3506559))) (node (node (node (lf 6198790635083801870468) (lf 1144013269854871604) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 135802102669479) (lf 90170288537626) (lf 135802102669479) (lf 135802102669479)) (lf 1098997070630109380) (lf 14020088513050675216444)) (node (node (lf 114908697043081) (lf 8559919828922833928200) (lf 114908697043081) (lf 114908697043081)) (node (lf 499761) (lf 7305658335394219212826) (lf 499761) (lf 499761)) (lf 120410684874907) (lf 3162407)) (node (node (lf 122058542669978) (lf 6124958620587021942796) (lf 122058542669978) (lf 122058542669978)) (node (lf 99135754527527676485877768) (lf 111061815083046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15369543845) (lf 3514795)) (node (node (lf 12550791341) (lf 127552744914956) (lf 12550791341) (lf 12550791341)) (node (lf 52232104501263) (lf 9076843034835289964626) (lf 52232104501263) (lf 52232104501263)) (lf 139104933028021) (lf 810731500307120152))) (node (node (node (lf 42333143965709) (lf 1080981565829988419) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 137449960325156) (lf 12416639129) (lf 12416639129)) (lf 135804116164807) (lf 140204511576254)) (node (node (lf 1261056277933662216) (lf 135249057988616) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 1663171) (lf 8560235090792355086362) (lf 1663171) (lf 1663171)) (lf 8389369933) (lf 3473719)) (node (node (lf 1026919682362613892) (lf 127552744914956) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8560262142083443769540) (lf 9002902928456405270596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1621357445551554600) (lf 3309935)) (node (node (lf 3288719399) (lf 137448483930126) (lf 3288719399) (lf 3288719399)) (lf 5436465225) (lf 1684415537855774774) (lf 981870486714081308)))) (node (node (node (node (lf 1597573) (lf 963862685005930536) (lf 1597573) (lf 1597573)) (node (lf 16174686377) (lf 9076680867865308987406) (lf 16174686377) (lf 16174686377)) (lf 120410953392339) (lf 13872496542763149099064)) (node (node (lf 1171471) (lf 7822176177757792567324) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 127556637229126) (lf 4094124077) (lf 4094124077)) (lf 16711885013) (lf 3178765)) (node (node (lf 120409073868947) (lf 107761266884616) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670172895966150788) (lf 8560172045895129923620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 14967070879) (lf 3260743)) (node (node (lf 26940786663461) (lf 8560036924712169029644) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300482) (lf 9002920943954426413126) (lf 981897982156300482) (lf 981897982156300482)) (lf 8523751471) (lf 3244411))) (node (node (node (lf 13355835527) (lf 1116988373153112110) (lf 13355835527) (lf 13355835527)) (node (lf 103366442524836) (lf 115458251046926) (lf 103366442524836) (lf 103366442524836)) (lf 7852433491) (lf 68727731871803)) (node (node (lf 927837190414786694) (lf 8855392017465150701620) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8523341883) (lf 1900648) (lf 8523341883) (lf 8523341883)) (lf 104576584825608357357895706) (lf 3244315)) (node (node (lf 120958896808090) (lf 115457848393736) (lf 120958896808090) (lf 120958896808090)) (node (lf 8486430125394151096454) (lf 9224317882944665042980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 23757406274) (lf 3359063)) (node (node (lf 97318121808009) (lf 9224263826554996965388) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280989769924) (lf 9002956974950468698186) (lf 990906280989769924) (lf 990906280989769924)) (lf 16846348531) (lf 783705504496336912))) (node (node (node (lf 7379454317793767399558) (lf 954865381221621818) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 135252682408119) (lf 1261594) (lf 135252682408119) (lf 135252682408119)) (lf 48934106587207) (lf 139105067245757)) (node (node (lf 936845489248256140) (lf 7305550239107557474312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1564849) (lf 8560172040397571784730) (lf 1564849) (lf 1564849)) (lf 8191345281055680184474) (lf 3309863)) (node (node (lf 160531650773029) (lf 7748272099076415275020) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595147973) (lf 8560235097389424853030) (lf 128106595147973) (lf 128106595147973)) (lf 15638257831) (lf 3228003)) (node (node (lf 1523886) (lf 137448349712396) (lf 1523886) (lf 1523886)) (node (lf 114912858267791) (lf 137453047332946) (lf 114912858267791) (lf 114912858267791)) (lf 9298276040563618513076) (lf 1134990677303123992))) (node (node (node (lf 9887797112474236461066) (lf 1117024657037197379) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16711622837) (lf 115459861659686) (lf 16711622837) (lf 16711622837)) (lf 1108004270019068102) (lf 3195139)) (node (node (lf 14497022105) (lf 7305604282303086018568) (lf 14497022105) (lf 14497022105)) (node (lf 1459208065542299714) (lf 9224416956638909235226) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 16980353243) (lf 3506491)) (node (node (lf 1324087980348211239) (lf 6125012663782550487052) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8560262142083443769480) (lf 9002920942854914785348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136904835899561) (lf 3482023)) (node (node (lf 12819226791) (lf 7748326143371455447054) (lf 12819226791) (lf 12819226791)) (lf 5436416017) (lf 135805995245751) (lf 756691603313459230)))) (node (node (node (node (lf 106662426886276) (lf 1144006672785104936) (lf 106662426886276) (lf 106662426886276)) (node (lf 20535754804) (lf 8560181040999756775438) (lf 20535754804) (lf 20535754804)) (lf 133605361377491) (lf 136905775456473)) (node (node (lf 43433863553039) (lf 9297969746852769595420) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 137452242026566) (lf 8389107741) (lf 8389107741)) (lf 16711884953) (lf 3326221)) (node (node (lf 981886983818403986) (lf 7748524298456525225992) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1468220762355195970) (lf 108862657576996) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 17114587343) (lf 3457353)) (node (node (lf 57727112241161) (lf 7453367388276404027404) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9002956972751445442630) (lf 1679437) (lf 1679437)) (lf 1648386740366983214) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 927840484519862324) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 127552879132686) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 134704738771155) (lf 139105067032763)) (node (node (lf 9346855575561) (lf 9150539936938691559502) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325087) (lf 1998964) (lf 12819325087) (lf 12819325087)) (lf 138003542139083) (lf 3490077)) (node (node (lf 34636696870927) (lf 9003056017858387312648) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535120453701) (lf 7453367402570055188518) (lf 44535120453701) (lf 44535120453701)) (lf 1990887) (lf 3391835)) (node (node (lf 128104447385737) (lf 9002920912068589207564) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 9076843030437243453514) (lf 5436465227) (lf 5436465227)) (lf 68727597867093) (lf 954842291477438480))) (node (node (node (lf 5033271307) (lf 963883575726948419) (lf 5033271307) (lf 5033271307)) (node (lf 3825655849) (lf 91270471270436) (lf 3825655849) (lf 3825655849)) (lf 12618104422856315822162) (lf 139104597278908)) (node (node (lf 14094123155) (lf 78074452492296) (lf 14094123155) (lf 14094123155)) (node (lf 104466222612656) (lf 9224254827052323602458) (lf 104466222612656) (lf 104466222612656)) (lf 9224371956382669815962) (lf 3391789)) (node (node (lf 95119098552453) (lf 9076437672385918910476) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147913) (lf 127554489745446) (lf 128106595147913) (lf 128106595147913)) (lf 1108013067185733798) (lf 3178857)) (node (node (lf 11879686285) (lf 107761669537806) (lf 11879686285) (lf 11879686285)) (node (lf 122609439662223) (lf 135255500439656) (lf 122609439662223) (lf 122609439662223)) (lf 9298276040562678857908) (lf 774704902311346204))) (node (node (node (lf 112709673787525) (lf 1144050653250650179) (lf 112709673787525) (lf 112709673787525)) (node (lf 9150418326558640242840) (lf 135251071254566) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 5973401685) (lf 3260675)) (node (node (lf 50029725442059) (lf 9224065665972369047560) (lf 50029725442059) (lf 50029725442059)) (node (lf 125907840344261) (lf 9076897047244492931098) (lf 125907840344261) (lf 125907840344261)) (lf 14832803997) (lf 3408193)) (node (node (lf 100617059377319) (lf 84671790792716) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 115461874925636) (lf 58829979623499) (lf 58829979623499)) (lf 9150666052579048063176) (lf 3342709)) (node (node (lf 855780697969049742) (lf 7748371179367729233934) (lf 855780697969049742) (lf 855780697969049742)) (lf 16174948559) (lf 9372063017957968363734) (lf 954849988058832926)))) (node (node (node (node (lf 11074117765) (lf 918828887084392492) (lf 11074117765) (lf 11074117765)) (node (lf 3825639461) (lf 9224263827654508593166) (lf 3825639461) (lf 3825639461)) (lf 8929188018558074372242) (lf 1121531563521802424)) (node (node (lf 96216999387271) (lf 9150512888952648220702) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980091067) (lf 134153975529546) (lf 16980091067) (lf 16980091067)) (lf 52232909905995) (lf 3227925)) (node (node (lf 4093878285) (lf 9076689871766028861448) (lf 4093878285) (lf 4093878285)) (node (lf 113812943986823) (lf 111061680865316) (lf 113812943986823) (lf 113812943986823)) (lf 1827037) (lf 3293515)) (node (node (lf 97318121824421) (lf 9076680866765797359628) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 9003056051943247773766) (lf 44535388872717) (lf 44535388872717)) (lf 132506789224625) (lf 3359103))) (node (node (node (lf 1188989886728896521) (lf 963877534721294388) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228309031) (lf 135249460641806) (lf 4228309031) (lf 4228309031)) (lf 134704738771141) (lf 1144052860663316666)) (node (node (lf 26939175837705) (lf 6124949611188743929864) (lf 26939175837705) (lf 26939175837705)) (node (lf 17114325175) (lf 137455329034356) (lf 17114325175) (lf 17114325175)) (lf 122610245066907) (lf 3195173)) (node (node (lf 122606218076303) (lf 137448081276936) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259986953) (lf 7748524314949199642662) (lf 57729259986953) (lf 57729259986953)) (lf 15638241477) (lf 3375457)) (node (node (lf 8560081976655523119240) (lf 115458116829196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 43435743043599) (lf 9076897073632771997770) (lf 43435743043599) (lf 43435743043599)) (lf 1675405039931916340) (lf 1134986279256612880))) (node (node (node (lf 1155085) (lf 1144027563506122819) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 127554355527716) (lf 8120639529) (lf 8120639529)) (lf 135804250415315) (lf 140204578889919)) (node (node (lf 151736094523416) (lf 111059801817096) (lf 151736094523416) (lf 151736094523416)) (node (lf 614467) (lf 9002902905366661087258) (lf 614467) (lf 614467)) (lf 6241869853) (lf 3195187)) (node (node (lf 125905692565637) (lf 107761535320076) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502109321) (lf 137450094542886) (lf 119310502109321) (lf 119310502109321)) (lf 62129453998121) (lf 3211631)) (node (node (lf 97318390243469) (lf 127552879132686) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480378728590) (lf 135256305746036) (lf 999913480378728590) (lf 999913480378728590)) (lf 69826975031351) (lf 837755297094647836))) (node (node (node (lf 112710479093893) (lf 7379481334988652527632) (lf 112710479093893) (lf 112710479093893)) (node (lf 11585104751533025091610) (lf 115461874925636) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 5973385241) (lf 3350935)) (node (node (lf 10404224882845128286218) (lf 8560027915313891016712) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125908377247941) (lf 7748380198661611896868) (lf 125908377247941) (lf 125908377247941)) (lf 1826911) (lf 3178821)) (node (node (lf 127005875364007) (lf 7453223273088327909388) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174300683) (lf 9003056050843736145988) (lf 58829174300683) (lf 58829174300683)) (lf 9150666052579047833768) (lf 3309943)) (node (node (lf 11879702701) (lf 91268994875406) (lf 11879702701) (lf 11879702701)) (lf 14027432081) (lf 9372063017957162926262) (lf 1134993975838007326))))) (node (node (node (node (node (lf 17314627594) (lf 918826688061136936) (lf 17314627594) (lf 17314627594)) (node (lf 11879686289) (lf 8560172033800502018062) (lf 11879686289) (lf 11879686289)) (lf 1522263958689046594) (lf 66528306077753)) (node (node (lf 918828891648401540) (lf 7379508360984463310872) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16845856923) (lf 137452107808836) (lf 16845856923) (lf 16845856923)) (lf 16711885015) (lf 3211529)) (node (node (lf 102815008776339) (lf 7453367386077380771848) (lf 102815008776339) (lf 102815008776339)) (node (lf 7822338331541218279556) (lf 9224119724561060380708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 14967070935) (lf 3162439)) (node (node (lf 1035927981128999046) (lf 7231871351402665394188) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99740291233316286277107722) (lf 7748542346939895201862) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8523751531) (lf 3539321))) (node (node (node (lf 11208302727) (lf 927837185984978990) (lf 11208302727) (lf 11208302727)) (node (lf 7852171301) (lf 9076707889463073259534) (lf 7852171301) (lf 7852171301)) (lf 6241820755) (lf 69827377979451)) (node (node (lf 113811198828687) (lf 7822347327737772490804) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091053) (lf 134154512400466) (lf 16980091053) (lf 16980091053)) (lf 67626072694811) (lf 3424537)) (node (node (lf 121508719730843) (lf 9076707886164538376200) (lf 121508719730843) (lf 121508719730843)) (node (lf 127007486173319) (lf 115459727441956) (lf 127007486173319) (lf 127007486173319)) (lf 1777873) (lf 3277139)) (node (node (lf 101716168335497) (lf 108861046964236) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849485) (lf 9224480031222948347974) (lf 121509793849485) (lf 121509793849485)) (lf 16577896691) (lf 702640711203520528))) (node (node (node (lf 7379382255801213173892) (lf 927841584031490102) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 135802505322663) (lf 91269800181786) (lf 135802505322663) (lf 135802505322663)) (lf 1098999269653364932) (lf 1711436586065559612)) (node (node (lf 114910844559497) (lf 76974940848136) (lf 114910844559497) (lf 114910844559497)) (node (lf 1441185969646010416) (lf 91269800181786) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 138003407855771) (lf 3211559)) (node (node (lf 999903581552459918) (lf 7231763265011608305676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 99135754527527676485861384) (lf 9002920926362240368678) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1099005867796758692) (lf 3539297)) (node (node (lf 12483674284) (lf 9003056020057410568204) (lf 12483674284) (lf 12483674284)) (node (lf 5302181903) (lf 9224416987425234813010) (lf 5302181903) (lf 5302181903)) (lf 136905641074869) (lf 837753098071392280))) (node (node (node (lf 42334217707533) (lf 1117010363385823299) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 107763280150566) (lf 16711622839) (lf 16711622839)) (lf 135804653068487) (lf 140204243140798)) (node (node (lf 119309428007049) (lf 137448081276936) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 115459056353306) (lf 1728707) (lf 1728707)) (lf 8389369885) (lf 3359035)) (node (node (lf 1026919682631049348) (lf 1146892) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7969930299079227113608) (lf 7748542345840383574084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1621361843598065704) (lf 3342703)) (node (node (lf 3154436111) (lf 6125012664882062114830) (lf 3154436111) (lf 3154436111)) (lf 5436448841) (lf 136905775538391) (lf 1116978477548462108)))) (node (node (node (node (lf 1204359) (lf 1080956277062393896) (lf 1204359) (lf 1204359)) (node (lf 16174686353) (lf 9224254820455253835790) (lf 16174686353) (lf 16174686353)) (lf 118211795902611) (lf 136905775554793)) (node (node (lf 43431850270731) (lf 7379508363183486566428) (lf 43431850270731) (lf 43431850270731)) (node (lf 4094124061) (lf 1622086) (lf 4094124061) (lf 4094124061)) (lf 14564368537) (lf 3244301)) (node (node (lf 837756402579759250) (lf 9002893888271801679880) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1630279) (lf 107763145932836) (lf 1630279) (lf 1630279)) (lf 14967038159) (lf 3293511)) (node (node (lf 31338833174565) (lf 91268860657676) (lf 31338833174565) (lf 31338833174565)) (node (lf 113263389532354) (lf 9076707920249398837318) (lf 113263389532354) (lf 113263389532354)) (lf 7583948847) (lf 3277179))) (node (node (node (lf 13356032135) (lf 1144009971319988270) (lf 13356032135) (lf 13356032135)) (node (lf 134153036562613) (lf 9002956941965119864846) (lf 134153036562613) (lf 134153036562613)) (lf 5973385285) (lf 69827243499579)) (node (node (lf 927837191354318991) (lf 9298113875234985246772) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341855) (lf 134155988795496) (lf 8523341855) (lf 8523341855)) (lf 121510733439179) (lf 3277083)) (node (node (lf 990895282651873420) (lf 9002956938666584981512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 127554355527716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1892581) (lf 3408215)) (node (node (lf 128104984289445) (lf 7748542315054057996300) (lf 128104984289445) (lf 128104984289445)) (node (lf 990906280989769868) (lf 9076743951245441122378) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577880275) (lf 810727102260609040))) (node (node (node (lf 7379454317793767399556) (lf 1080973869248479299) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 135252279746726) (lf 134150754304026) (lf 135252279746726) (lf 135252279746726)) (lf 52232641470535) (lf 139105000128732)) (node (node (lf 936845489248256136) (lf 7453124191697502322696) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1548473) (lf 107762474844186) (lf 1548473) (lf 1548473)) (lf 9224371956933029675162) (lf 3326247)) (node (node (lf 160532187643941) (lf 8559928838321111941132) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514274869385) (lf 115459861659686) (lf 110514274869385) (lf 110514274869385)) (lf 16577781959) (lf 3260771)) (node (node (lf 1417261) (lf 84671925010446) (lf 1417261) (lf 1417261)) (node (lf 122609439695047) (lf 9076897078030818508882) (lf 122609439695047) (lf 122609439695047)) (lf 9298276040563618382004) (lf 1143997876692082712))) (node (node (node (lf 9887797121270329483274) (lf 1135039055815114819) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416524441) (lf 127554489745446) (lf 12416524441) (lf 12416524441)) (lf 1108007568621101254) (lf 3219847)) (node (node (lf 118759605084296) (lf 8559982879317617229832) (lf 118759605084296) (lf 118759605084296)) (node (lf 1459212463588810818) (lf 134150754304026) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 14832853149) (lf 3522875)) (node (node (lf 161631296618535) (lf 7231817308207136849932) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443753096) (lf 9076707919149887209540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108474212521) (lf 3178869)) (node (node (lf 11745419407) (lf 8559982882616152113166) (lf 11745419407) (lf 11745419407)) (lf 7583965201) (lf 140204310323415) (lf 783713201077731358)))) (node (node (node (node (lf 9463472261) (lf 783720897659125804) (lf 9463472261) (lf 9463472261)) (node (lf 20535787572) (lf 108861181181966) (lf 20535787572) (lf 20535787572)) (lf 120410953375891) (lf 136905641238745)) (node (node (lf 43433863667727) (lf 9371846795140289593372) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107381) (lf 115462277578826) (lf 12685107381) (lf 12685107381)) (lf 1794139) (lf 3211535)) (node (node (lf 981886983952621714) (lf 8560181037701221892104) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1468220762757849154) (lf 9002902910864219226148) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 14966972575) (lf 3162443)) (node (node (lf 57727112224777) (lf 8560172032700990390284) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 9076743949046417866822) (lf 44535388921925) (lf 44535388921925)) (lf 1648386739964330030) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 927848737702264884) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 9076842997451894620174) (lf 1499191) (lf 1499191)) (lf 121510330785989) (lf 140204578660539)) (node (node (lf 26939175854093) (lf 9298113889528636407886) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325179) (lf 2015350) (lf 17114325179) (lf 17114325179)) (lf 121510733373595) (lf 3359007)) (node (node (lf 1288081174635470874) (lf 9076842994153359736840) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 48933166964805) (lf 8560172046994641551398) (lf 48933166964805) (lf 48933166964805)) (lf 1892547) (lf 3490139)) (node (node (lf 128105521160329) (lf 9076707888363561631756) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465223) (lf 9224416983027188301898) (lf 5436465223) (lf 5436465223)) (lf 68727597867061) (lf 963849490866397200))) (node (node (node (lf 1812062219) (lf 1080977167783411779) (lf 1812062219) (lf 1812062219)) (node (lf 8120639543) (lf 107763145932836) (lf 8120639543) (lf 8120639543)) (lf 12618104422856315822150) (lf 2089087)) (node (node (lf 5704491033) (lf 9076437670186895654920) (lf 5704491033) (lf 5704491033)) (node (lf 1597507) (lf 7748524308352129875994) (lf 1597507) (lf 1597507)) (lf 6241869909) (lf 3440941)) (node (node (lf 125905692598437) (lf 9224011624975863758860) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035269) (lf 9224416963235979001894) (lf 128107132035269) (lf 128107132035269)) (lf 1908841) (lf 3211625)) (node (node (lf 12684992677) (lf 108861181181966) (lf 12684992677) (lf 12684992677)) (node (lf 999913480378728646) (lf 137454523727976) (lf 999913480378728646) (lf 999913480378728646)) (lf 2023543) (lf 783712101566103580))) (node (node (node (lf 112710479126669) (lf 1144052852273938499) (lf 112710479126669) (lf 112710479126669)) (node (lf 1531963) (lf 137450094542886) (lf 1531963) (lf 1531963)) (lf 5973401673) (lf 3293443)) (node (node (lf 50031738724379) (lf 7231862342004387381256) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342661) (lf 9224470999834437779482) (lf 112713432342661) (lf 112713432342661)) (lf 16980353229) (lf 3440961)) (node (node (lf 96218610196615) (lf 9076491715581447454732) (lf 96218610196615) (lf 96218610196615)) (node (lf 50032947060747) (lf 9002956971651933814852) (lf 50032947060747) (lf 50032947060747)) (lf 9150666052579048063144) (lf 3211639)) (node (node (lf 3288703017) (lf 8560027918612425900046) (lf 3288703017) (lf 3288703017)) (lf 14027448465) (lf 9372063017957968363702) (lf 963857187447791646)))) (node (node (node (node (lf 13221601413) (lf 954857684640227372) (lf 13221601413) (lf 13221601413)) (node (lf 4094074917) (lf 7748542316153569624078) (lf 4094074917) (lf 4094074917)) (lf 8929206032956583854226) (lf 1121531562716496056)) (node (node (lf 113809185431687) (lf 7379481348182792060968) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685058221) (lf 135253487173706) (lf 12685058221) (lf 12685058221)) (lf 52232909905947) (lf 3277077)) (node (node (lf 6241361933) (lf 7748542312855034740744) (lf 6241361933) (lf 6241361933)) (node (lf 127008023060679) (lf 9002920925262728740900) (lf 127008023060679) (lf 127008023060679)) (lf 1827033) (lf 3342667)) (node (node (lf 101716168335525) (lf 9224254819355742208012) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082885) (lf 134153707094086) (lf 114912724082885) (lf 114912724082885)) (lf 16175136976) (lf 3383707))) (node (node (node (lf 1188989886728962057) (lf 1080962874132160564) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7986470967) (lf 137448483930126) (lf 7986470967) (lf 7986470967)) (lf 134705007206597) (lf 1135045111048782010)) (node (node (lf 79724190736521) (lf 7305541231908302716936) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819226783) (lf 137455463252086) (lf 12819226783) (lf 12819226783)) (lf 138003676356811) (lf 3260709)) (node (node (lf 122608365592731) (lf 9076897037348888281096) (lf 122608365592731) (lf 122608365592731)) (node (lf 57730333745221) (lf 108862791794726) (lf 57730333745221) (lf 57730333745221)) (lf 15638241445) (lf 3408225)) (node (node (lf 8560118005452542083208) (lf 9002956940865608237068) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989323) (lf 9224480033421971603530) (lf 6375989323) (lf 6375989323)) (lf 1675407238955171892) (lf 1143993478645571600))) (node (node (node (lf 42332338626571) (lf 1117009263874179139) (lf 42332338626571) (lf 42332338626571)) (node (lf 8120639513) (lf 1343524) (lf 8120639513) (lf 8120639513)) (lf 135804250415303) (lf 140204511772894)) (node (node (lf 151738242203672) (lf 115457848393736) (lf 151738242203672) (lf 151738242203672)) (node (lf 680003) (lf 9076689881661633511450) (lf 680003) (lf 680003)) (lf 6241820749) (lf 3277107)) (node (node (lf 810742502202318980) (lf 108861046964236) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128106595131529) (lf 7453376426261984362564) (lf 128106595131529) (lf 128106595131529)) (lf 66527500509225) (lf 3244399)) (node (node (lf 103915460010125) (lf 1163278) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378695822) (lf 137455329034356) (lf 999913480378695822) (lf 999913480378695822)) (lf 1684415537923154006) (lf 918820090991370268))) (node (node (node (lf 112711552835717) (lf 7822230214356251344912) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685107355) (lf 127556503011396) (lf 12685107355) (lf 12685107355)) (lf 8120901705) (lf 3449251)) (node (node (lf 10404368998033204142090) (lf 90169080578056) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 117111747289221) (lf 8560036937906308562980) (lf 117111747289221) (lf 117111747289221)) (lf 6376087639) (lf 3195205)) (node (node (lf 127005338427527) (lf 7748371178268217606156) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829979607051) (lf 9224416979728653418564) (lf 58829979607051) (lf 58829979607051)) (lf 9150666052578913616040) (lf 3408249)) (node (node (lf 11879702697) (lf 9224119712466432475150) (lf 11879702697) (lf 11879702697)) (lf 16174948553) (lf 9372058511608756486326) (lf 1144001175226966046))))) (node (node (node (node (node (lf 1106053) (lf 927833887450095656) (lf 1106053) (lf 1106053)) (node (lf 16174686381) (lf 107761669537806) (lf 16174686381) (lf 16174686381)) (lf 1522266157712302146) (lf 13872496543863466033208)) (node (node (lf 918828892453732493) (lf 8855247886883911794712) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1126004373065261210) (lf 111063962566726) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14564384921) (lf 3293449)) (node (node (lf 120407194820755) (lf 7748515291257270468616) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412634141899923931268) (lf 7453367401470543560740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 14967070927) (lf 3211591)) (node (node (lf 1035927981531652230) (lf 7305658327697637818380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 8560199086184591867974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584178255) (lf 3187075))) (node (node (node (lf 13355786375) (lf 963865983540813870) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 9224281842053018107918) (lf 134702591025317) (lf 134702591025317)) (lf 64327135158341) (lf 68727732002907)) (node (node (lf 783713206245908614) (lf 9150512901047276126260) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564735) (lf 135254024044626) (lf 1564735) (lf 1564735)) (lf 67626072629275) (lf 3490073)) (node (node (lf 103364630364300) (lf 9224281838754483224584) (lf 103364630364300) (lf 103364630364300)) (node (lf 8486466157489772093634) (lf 9002956954059747770404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 122060556402896) (lf 3293523)) (node (node (lf 128105521160359) (lf 9002902897670079692812) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724033677) (lf 8560235117180634153034) (lf 114912724033677) (lf 114912724033677)) (lf 16846332147) (lf 711647910458277904))) (node (node (node (lf 7379454313395251101828) (lf 1116992771199623222) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 104465954168998) (lf 107762474844186) (lf 104465954168998) (lf 104465954168998)) (lf 1098999269854716100) (lf 1711436585662906428)) (node (node (lf 792713258540826760) (lf 78074452492296) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564861) (lf 9224119719063502241818) (lf 1564861) (lf 1564861)) (lf 138003407790235) (lf 3227943)) (node (node (lf 122058542669966) (lf 7305550241306580729868) (lf 122058542669966) (lf 122058542669966)) (node (lf 114912455614661) (lf 9076707902657212792870) (lf 114912455614661) (lf 114912455614661)) (lf 16577798375) (lf 3162467)) (node (node (lf 1425580) (lf 134149814779916) (lf 1425580) (lf 1425580)) (node (lf 114912858300615) (lf 134154512400466) (lf 114912858300615) (lf 114912858300615)) (lf 139104664461525) (lf 1080947480969371672))) (node (node (node (lf 42334217805837) (lf 1144031961552699459) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 108862791794726) (lf 12416622761) (lf 12416622761)) (lf 999917878962176198) (lf 3162371)) (node (node (lf 12349284488) (lf 6125012661583527231496) (lf 12349284488) (lf 12349284488)) (node (lf 1613893) (lf 9224317877447106904090) (lf 1613893) (lf 1613893)) (lf 14832853205) (lf 3440955)) (node (node (lf 1368103) (lf 134149814779916) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 8560199085085080240196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132506789404841) (lf 3441009)) (node (node (lf 11879702695) (lf 7231817309306648477710) (lf 11879702695) (lf 11879702695)) (lf 7583965261) (lf 136905775440087) (lf 1134992876326379548)))) (node (node (node (node (lf 1597575) (lf 1116985074618228776) (lf 1597575) (lf 1597575)) (node (lf 8855234388183685070992) (lf 7453376396575170412558) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410819158163) (lf 136905775554777)) (node (node (lf 25840603766799) (lf 7822230220953321111580) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107771) (lf 134153707094086) (lf 8389107771) (lf 8389107771)) (lf 16711885001) (lf 3260685)) (node (node (lf 981871590655615122) (lf 9224254817156718952456) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12027664488512367419458) (lf 9002893903664964468772) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 17114587351) (lf 3342663)) (node (node (lf 22542605918217) (lf 9224119711366920847372) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860459299010) (lf 8560235114981610897478) (lf 119860459299010) (lf 119860459299010)) (lf 8523472943) (lf 3375485))) (node (node (node (lf 891803995215036551) (lf 837768491234181172) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 134152768102564) (lf 9076743918260092289038) (lf 134152768102564) (lf 134152768102564)) (lf 7852433477) (lf 13946297033705294348346)) (node (node (lf 927837191354310790) (lf 9371900851529957670964) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819325111) (lf 135255500439656) (lf 12819325111) (lf 12819325111)) (lf 138003542139091) (lf 3375389)) (node (node (lf 120958896808076) (lf 9076743914961557405704) (lf 120958896808076) (lf 120958896808076)) (node (lf 8486466157489704943750) (lf 134151425392676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1990885) (lf 3424599)) (node (node (lf 101716168319113) (lf 8560199054298754662412) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280989720716) (lf 127556905664586) (lf 990906280989720716) (lf 990906280989720716)) (lf 16846315731) (lf 900799095143686160))) (node (node (node (lf 1006739467) (lf 1117002666804314179) (lf 1006739467) (lf 1006739467)) (node (lf 135252682399910) (lf 135250265948186) (lf 135252682399910) (lf 135252682399910)) (lf 65426781003847) (lf 139105000128700)) (node (node (lf 936845489248239752) (lf 7748272096877392019464) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1548465) (lf 9002893898167406329882) (lf 1548465) (lf 1548465)) (lf 9224371956933029609626) (lf 3424553)) (node (node (lf 160532187676709) (lf 78074720927756) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107668906183) (lf 9002956955159259398182) (lf 128107668906183) (lf 128107668906183)) (lf 16577781927) (lf 3309923)) (node (node (lf 1351112876781576204) (lf 90169483231246) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 113813078204559) (lf 9224471030620763357266) (lf 113813078204559) (lf 113813078204559)) (lf 9150688575524852891828) (lf 711654507528044572))) (node (node (node (lf 9887797121271134789642) (lf 1144046255204073539) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16711622825) (lf 1359910) (lf 16711622825) (lf 16711622825)) (lf 1108007568553951430) (lf 3227907)) (node (node (lf 1269787) (lf 84671522357256) (lf 1269787) (lf 1269787)) (node (lf 1459212463857246274) (lf 135250265948186) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 14832804045) (lf 3350935)) (node (node (lf 161631833489447) (lf 7748326142271943819276) (lf 161631833489447) (lf 161631833489447)) (node (lf 1663051) (lf 9224281871739832057924) (lf 1663051) (lf 1663051)) (lf 132506789159081) (lf 3277173)) (node (node (lf 12819226767) (lf 84671925010446) (lf 12819226767) (lf 12819226767)) (lf 14027448525) (lf 140204310323383) (lf 810734798842003486)))) (node (node (node (node (lf 11074084997) (lf 810742495423397932) (lf 11074084997) (lf 11074084997)) (node (lf 20535787574) (lf 9002902898769591320590) (lf 20535787574) (lf 20535787574)) (lf 8929206034056162730178) (lf 136904835801273)) (node (node (lf 9961593105863934074890) (lf 8855392004271011168284) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685107373) (lf 127556905664586) (lf 12685107373) (lf 12685107373)) (lf 51133398278171) (lf 3244303)) (node (node (lf 1286173) (lf 108860778528776) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 7748542328248197529636) (lf 118211393167559) (lf 118211393167559)) (lf 17114587295) (lf 3195211)) (node (node (lf 89464347826477860678582280) (lf 107761535320076) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132458688581) (lf 9224317901636362715206) (lf 51132458688581) (lf 51132458688581)) (lf 1974385) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 954862082686738484) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655847) (lf 9224416950041839468558) (lf 3825655847) (lf 3825655847)) (lf 134705007206611) (lf 1144052860663513306)) (node (node (lf 44531361898509) (lf 9298276019115222040654) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819292335) (lf 2048122) (lf 12819292335) (lf 12819292335)) (lf 122610245066955) (lf 3440927)) (node (node (lf 1288081174635470862) (lf 134149546344456) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729259987013) (lf 107763280150566) (lf 57729259987013) (lf 57729259987013)) (lf 133056343867586) (lf 3539291)) (node (node (lf 6789194545579406164104) (lf 9224281840953506480140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232104534087) (lf 134153975529546) (lf 52232104534087) (lf 52232104534087)) (lf 66528305913909) (lf 1080943082922860560))) (node (node (node (lf 5033287691) (lf 1117005965339246659) (lf 5033287691) (lf 5033287691)) (node (lf 8120639541) (lf 111061680865316) (lf 8120639541) (lf 8120639541)) (lf 12618104422856248672326) (lf 8523833463)) (node (node (lf 5704687641) (lf 107761266884616) (lf 5704687641) (lf 5704687641)) (node (lf 565315) (lf 8560181047596826542106) (lf 565315) (lf 565315)) (lf 6241869901) (lf 3457325)) (node (node (lf 125905424130181) (lf 84671790792716) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455598217) (lf 134151559610406) (lf 114912455598217) (lf 114912455598217)) (lf 66528037642313) (lf 3309929)) (node (node (lf 11611185293) (lf 111060204470286) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 9076897090125446414440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827109511255) (lf 810733699330375708))) (node (node (node (lf 112711552868493) (lf 6420151563962208682000) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254890043) (lf 108864805060676) (lf 8254890043) (lf 8254890043)) (lf 5973401625) (lf 3318163)) (node (node (lf 50031738740763) (lf 7453223270889304653832) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377215173) (lf 7231871364596804927524) (lf 125908377215173) (lf 125908377215173)) (lf 14832738461) (lf 3522881)) (node (node (lf 127005338443943) (lf 9224065668171392303116) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829040082955) (lf 9076743947946906239044) (lf 58829040082955) (lf 58829040082955)) (lf 8855486620552901755048) (lf 3252619)) (node (node (lf 3288670225) (lf 90169483231246) (lf 3288670225) (lf 3288670225)) (lf 14027432137) (lf 9372063017957968232630) (lf 1080950779504255006)))) (node (node (node (node (lf 13221798021) (lf 819750794189783086) (lf 13221798021) (lf 13221798021)) (node (lf 434213) (lf 8560199055398266290190) (lf 434213) (lf 434213)) (lf 8929206034056095482002) (lf 1121530463204868280)) (node (node (lf 113811198713999) (lf 7379508369780556333096) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058205) (lf 137452510462026) (lf 12685058205) (lf 12685058205)) (lf 52232909840411) (lf 3293461)) (node (node (lf 10478164998020038606860) (lf 8560199052099731406856) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 118210990497927) (lf 9076707901557701165092) (lf 118210990497927) (lf 118210990497927)) (lf 1827025) (lf 3162451)) (node (node (lf 92919941079177) (lf 7453376395475658784780) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 135253218738246) (lf 114912724082829) (lf 114912724082829)) (lf 16175136944) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 1116991671687995444) (lf 92918464454789) (lf 92918464454789)) (node (lf 7986405415) (lf 9224470993237368012814) (lf 7986405415) (lf 7986405415)) (lf 990910679573217476) (lf 1144052310303523002)) (node (node (lf 97316511015053) (lf 7453115184498247565320) (lf 97316511015053) (lf 97316511015053)) (node (lf 17114325167) (lf 90170288537626) (lf 17114325167) (lf 17114325167)) (lf 122610245001371) (lf 3309861)) (node (node (lf 122608365592719) (lf 78074720927756) (lf 122608365592719) (lf 122608365592719)) (node (lf 57729259970569) (lf 9224263840848648126502) (lf 57729259970569) (lf 57729259970569)) (lf 16443547845) (lf 3440993)) (node (node (lf 8560118009301034123400) (lf 9076743917160580661260) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302214671) (lf 127557442535506) (lf 5302214671) (lf 5302214671)) (lf 139104664576213) (lf 702645109250031640))) (node (node (node (lf 42333143932939) (lf 1135023662652096579) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416639157) (lf 134151425392676) (lf 12416639157) (lf 12416639157)) (lf 122609976631495) (lf 140204511772862)) (node (node (lf 151738242203676) (lf 1114120) (lf 151738242203676) (lf 151738242203676)) (node (lf 1614019) (lf 9224263834251578359834) (lf 1614019) (lf 1614019)) (lf 8389369941) (lf 3309875)) (node (node (lf 1026919682631073957) (lf 111060070252556) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035209) (lf 7748524331441874059332) (lf 128107132035209) (lf 128107132035209)) (lf 1621361844068098120) (lf 3260783)) (node (node (lf 846773498580074636) (lf 134149948997646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999912930287337614) (lf 137455463252086) (lf 999912930287337614) (lf 999912930287337614)) (lf 1684415537923153974) (lf 954848888547205148))) (node (node (node (lf 112711552966797) (lf 9150512881256066826256) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845873339) (lf 1605700) (lf 16845873339) (lf 16845873339)) (lf 8120901657) (lf 3482023)) (node (node (lf 10404369013426366930954) (lf 7231871349203642138632) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 125907840311429) (lf 91270471270436) (lf 125907840311429) (lf 125907840311429)) (lf 8523604059) (lf 3260741)) (node (node (lf 819750800968704134) (lf 90169349013516) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99740291233317385855918146) (lf 134153572876356) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 1007723) (lf 3424633)) (node (node (lf 11879702673) (lf 7305793436785970806798) (lf 11879702673) (lf 11879702673)) (lf 14027399313) (lf 2039929) (lf 783718698635870248))))) (node (node (node (node (node (lf 1204357) (lf 954855485616971816) (lf 1204357) (lf 1204357)) (node (lf 11879653521) (lf 9002893891570336563214) (lf 11879653521) (lf 11879653521)) (lf 1522266157846519874) (lf 13872496543862660726840)) (node (node (lf 918828892453707908) (lf 9297969744653746339864) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1548349) (lf 115462009143366) (lf 1548349) (lf 1548349)) (lf 14564368585) (lf 3326217)) (node (node (lf 120409073901723) (lf 8560172030501967134728) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412670170696942895236) (lf 7748515306650433257508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114587355) (lf 3227975)) (node (node (lf 1384489) (lf 7748380185467472363532) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 111063962566726) (lf 120410416455883) (lf 120410416455883)) (lf 8523751503) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1080959575597277230) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460773) (lf 8560235084195285319694) (lf 134702859460773) (lf 134702859460773)) (lf 5704933445) (lf 68727732002875)) (node (node (lf 927828394321764486) (lf 9298086853637220974644) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228341815) (lf 137453047332946) (lf 4228341815) (lf 4228341815)) (lf 104576584825608357357961290) (lf 3522841)) (node (node (lf 120956816408716) (lf 8560235080896750436360) (lf 120956816408716) (lf 120956816408716)) (node (lf 7896134315035445444742) (lf 9076743930354720194596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 876611) (lf 3342675)) (node (node (lf 128104447402121) (lf 9076689873965052117004) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 115462277578826) (lf 121509793800333) (lf 121509793800333)) (lf 16443662547) (lf 756683906732064784))) (node (node (node (lf 7379454317793297612932) (lf 1144014369366499382) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1107989974287311014) (lf 108861986488346) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1761367) (lf 139105067245789)) (node (node (lf 936828446616682632) (lf 7231763262812585050120) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564857) (lf 7305793443383040573466) (lf 1564857) (lf 1564857)) (lf 9224371956933029675210) (lf 3260711)) (node (node (lf 1351717) (lf 7453124193896525578252) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 9224281855247157641254) (lf 119310502125765) (lf 119310502125765)) (lf 15638257863) (lf 3195235)) (node (node (lf 1523884) (lf 135249326424076) (lf 1523884) (lf 1523884)) (node (lf 114912858300559) (lf 135254024044626) (lf 114912858300559) (lf 114912858300559)) (lf 9298276040563618513108) (lf 1116976278525206552))) (node (node (node (lf 9887652997286160605194) (lf 1117012562409111619) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12416622745) (lf 111061815083046) (lf 12416622745) (lf 12416622745)) (lf 1108007568621101266) (lf 3187075)) (node (node (lf 14496768136) (lf 7231817306008113594376) (lf 14496768136) (lf 14496768136)) (node (lf 11953868503918762827842) (lf 127553684439066) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 14832853197) (lf 3473723)) (node (node (lf 30239724216359) (lf 135249326424076) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 111063828348996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136904835899593) (lf 3457393)) (node (node (lf 11879702671) (lf 7305604285601620901902) (lf 11879702671) (lf 11879702671)) (lf 7583965257) (lf 136905775308983) (lf 1144000075715338268)))) (node (node (node (node (lf 1597587) (lf 1134999473396146216) (lf 1597587) (lf 1597587)) (node (lf 3959873589) (lf 7748524301755060109326) (lf 3959873589) (lf 3959873589)) (lf 133604958691475) (lf 136905775554745)) (node (node (lf 43432789811215) (lf 8855247889082935050268) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074909) (lf 135253218738246) (lf 4094074909) (lf 4094074909)) (lf 14564270233) (lf 3293453)) (node (node (lf 981886983952629915) (lf 7453376393276635529224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468216364308684866) (lf 7748524313849688014884) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 14967038111) (lf 3424585)) (node (node (lf 57727112241189) (lf 7305793435686459179020) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593516738) (lf 115462009143366) (lf 119860593516738) (lf 119860593516738)) (lf 1648379043382935598) (lf 3391869))) (node (node (node (lf 1122313) (lf 918833285130903604) (lf 1122313) (lf 1122313)) (node (lf 134153036538020) (lf 9224317870850037137422) (lf 134153036538020) (lf 134153036538020)) (lf 119311307530437) (lf 13946306040904549089338)) (node (node (lf 1187857) (lf 8855392028460266979400) (lf 1187857) (lf 1187857)) (node (lf 12819325103) (lf 137454523727976) (lf 12819325103) (lf 12819325103)) (lf 121510733439131) (lf 3391773)) (node (node (lf 1302559) (lf 127552476479496) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 137449960325156) (lf 1646665) (lf 1646665)) (lf 1876163) (lf 3359067)) (node (node (lf 128105521160357) (lf 111060070252556) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 9003056054142271029322) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 927820693310562320))) (node (node (node (lf 1812045835) (lf 954876376337989699) (lf 1812045835) (lf 1812045835)) (node (lf 1515577) (lf 137449289236506) (lf 1515577) (lf 1515577)) (lf 103367511432038939215151174) (lf 139104999932092)) (node (node (lf 14161240211) (lf 8559928836122088685576) (lf 14161240211) (lf 14161240211)) (node (lf 1515697) (lf 9076680874462378754074) (lf 1515697) (lf 1515697)) (lf 9224362949183415074970) (lf 3522857)) (node (node (lf 99517413531813) (lf 9002650696090946486284) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 9224317884044176670758) (lf 119310502125705) (lf 119310502125705)) (lf 15503777959) (lf 3342691)) (node (node (lf 11879686309) (lf 91268994875406) (lf 11879686309) (lf 11879686309)) (node (lf 122609439694991) (lf 134155988795496) (lf 122609439694991) (lf 122609439694991)) (lf 9298262528114529304756) (lf 756690503801831452))) (node (node (node (lf 95117487743109) (lf 1135043453861691459) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622809) (lf 134151559610406) (lf 16711622809) (lf 16711622809)) (lf 1777753) (lf 3252619)) (node (node (lf 32437539397643) (lf 9002704737087451774984) (lf 32437539397643) (lf 32437539397643)) (node (lf 117111747322053) (lf 137449289236506) (lf 117111747322053) (lf 117111747322053)) (lf 16980353237) (lf 3375425)) (node (node (lf 161631833538599) (lf 8559982881516640485388) (lf 161631833538599) (lf 161631833538599)) (node (lf 58829174317131) (lf 8560235113882099269700) (lf 58829174317131) (lf 58829174317131)) (lf 136904835670185) (lf 3309941)) (node (node (lf 105015105872015) (lf 7453223274187839537166) (lf 105015105872015) (lf 105015105872015)) (lf 14027448521) (lf 140204310192311) (lf 927828389891956766)))) (node (node (node (node (lf 13221568645) (lf 837764093187670060) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 9076689875064563744782) (lf 1482805) (lf 1482805)) (lf 8043744303020015894674) (lf 1121531563521933528)) (node (node (lf 9961593105864873598986) (lf 9150539909450900865052) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685107357) (lf 1654858) (lf 12685107357) (lf 12685107357)) (lf 51133398212635) (lf 3178773)) (node (node (lf 1946378253) (lf 9002902895471056437256) (lf 1946378253) (lf 1946378253)) (node (lf 127007486189767) (lf 8560199067492894195748) (lf 127007486189767) (lf 127007486189767)) (lf 1585318752055656528) (lf 3244363)) (node (node (lf 89464347826477860678565896) (lf 9002893890470824935436) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 127556637229126) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792259289136) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 954870335466537012) (lf 40134926082057) (lf 40134926082057)) (node (lf 7986421815) (lf 134149948997646) (lf 7986421815) (lf 7986421815)) (lf 134704470319301) (lf 1144052860663513274)) (node (node (lf 26939175854089) (lf 5239505895649074839560) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292319) (lf 135256305746036) (lf 12819292319) (lf 12819292319)) (lf 138003676356819) (lf 3178789)) (node (node (lf 105014032031887) (lf 135249057988616) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 7453376409769309945894) (lf 40136939708425) (lf 40136939708425)) (lf 16443580645) (lf 3318163)) (node (node (lf 8560118009301034123428) (lf 8560235083095773691916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302214727) (lf 135253487173706) (lf 5302214727) (lf 5302214727)) (lf 68727329169461) (lf 1116971880478695440))) (node (node (node (lf 5033385995) (lf 1135020364117164099) (lf 5033385995) (lf 5033385995)) (node (lf 3825541145) (lf 115459727441956) (lf 3825541145) (lf 3825541145)) (lf 119311441748167) (lf 14093884496544902398014)) (node (node (lf 5704687645) (lf 108860778528776) (lf 5704687645) (lf 5704687645)) (node (lf 581699) (lf 108861986488346) (lf 581699) (lf 581699)) (lf 8389369947) (lf 3162419)) (node (node (lf 125906229502117) (lf 91268860657676) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906181) (lf 135251071254566) (lf 128107668906181) (lf 128107668906181)) (lf 66528037642281) (lf 3342697)) (node (node (lf 12684992653) (lf 115458251046926) (lf 12684992653) (lf 12684992653)) (node (lf 936862535504150670) (lf 9224480049914646020200) (lf 936862535504150670) (lf 936862535504150670)) (lf 66528440148023) (lf 819740898585133084))) (node (node (node (lf 95118293049477) (lf 6420223621556246741008) (lf 95118293049477) (lf 95118293049477)) (node (lf 8254873627) (lf 111063828348996) (lf 8254873627) (lf 8254873627)) (lf 5973385289) (lf 3326211)) (node (node (lf 50031738707979) (lf 7748371176069194350600) (lf 50031738707979) (lf 50031738707979)) (node (lf 117111478853765) (lf 7453232293481722200100) (lf 117111478853765) (lf 117111478853765)) (lf 16980353181) (lf 3547567)) (node (node (lf 100617059360903) (lf 6125057699778824273932) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 127556503011396) (lf 58829979639883) (lf 58829979639883)) (lf 9150634525732254580904) (lf 3277175)) (node (node (lf 7583703081) (lf 7748380186566983991310) (lf 7583703081) (lf 7583703081)) (lf 16174948557) (lf 9150697582724241866934) (lf 1116979577060089886)))) (node (node (node (node (lf 882795696314450053) (lf 900815587818102830) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7852171301) (lf 111060204470286) (lf 7852171301) (lf 7852171301)) (lf 1744981) (lf 2056315)) (node (node (lf 96217938911367) (lf 7822320306140008218676) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091061) (lf 127557442535506) (lf 16980091061) (lf 16980091061)) (lf 67626072694859) (lf 3326229)) (node (node (lf 103914386186381) (lf 111059801817096) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023109831) (lf 9224281854147646013476) (lf 127008023109831) (lf 127008023109831)) (lf 1810649) (lf 3195219)) (node (node (lf 128104447402149) (lf 7748524300655548481548) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793849541) (lf 137452242026566) (lf 121509793849541) (lf 121509793849541)) (lf 16174940336) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 1135006070465912884) (lf 110512261177481) (lf 110512261177481)) (node (lf 11437512784544570728486) (lf 9224480000436622770190) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 1098999269854716114) (lf 2072701)) (node (node (lf 114908697059465) (lf 7748263089678137262088) (lf 114908697059465) (lf 114908697059465)) (node (lf 17114325151) (lf 7231871359099246788634) (lf 17114325151) (lf 17114325151)) (lf 138003407855819) (lf 3326245)) (node (node (lf 104464276209806) (lf 5682236762817187397644) (lf 104464276209806) (lf 104464276209806)) (node (lf 99135754527527676485877828) (lf 7748542329347709157414) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443547813) (lf 3473761)) (node (node (lf 8560118009301034107016) (lf 9224317869750525509644) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6375989319) (lf 9003056058540317540434) (lf 6375989319) (lf 6375989319)) (lf 139104933028053) (lf 783709902542848024))) (node (node (node (lf 24740957921293) (lf 1144030862041055299) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 135250937036836) (lf 12416639145) (lf 12416639145)) (lf 135804653068499) (lf 1148555360443547838)) (node (node (lf 1253401) (lf 134149546344456) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 111061009776666) (lf 1630403) (lf 1630403)) (lf 6241820701) (lf 3326259)) (node (node (lf 1026915284316102788) (lf 115458116829196) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906121) (lf 108864805060676) (lf 128107668906121) (lf 128107668906121)) (lf 1621361844068098088) (lf 3285391)) (node (node (lf 1433647) (lf 135249460641806) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 1684412239320891446) (lf 963856087936163868))) (node (node (node (lf 774704907479523460) (lf 6420223625954293252120) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819325083) (lf 134153572876356) (lf 12819325083) (lf 12819325083)) (lf 14564384981) (lf 3547567)) (node (node (lf 120407060603027) (lf 7748380183268449107976) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 9002758795676143108132) (lf 125908377182341) (lf 125908377182341)) (lf 6376054863) (lf 3293509)) (node (node (lf 1035927981531660455) (lf 9002749775282748817420) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99739700883462732043010058) (lf 135253084520516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 876619) (lf 3449251)) (node (node (lf 16174686383) (lf 7453367389375915655182) (lf 16174686383) (lf 16174686383)) (lf 16174948497) (lf 66528440393833) (lf 810740296400142376))))))
set_option maxRecDepth 524288 in
private def p28243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf428b47398e76145a33bc7390a2d000e33b8002894f13f431084d7094d100e16d8402880f0b6c2034ca385ba30aa189c2d7062532761f38cd8990701dc66d4c738a0a31ca63dc01b19890c1e00e830698eb00546514c6b85ba31d2629c48718f51d0e00c8c528de70b74635430585ba0c121c5c2e107150c0e16e830286130b74184441985c6106220bc2e3082d1056171841486030b74180432b85be0caa193c2df064d0ca616f832888370b8c20d441d85c610721c4c2e107110e36170838c8d9b0b7464e42c389d6320a095c2a1025506560ca82c30de61dfc36646f58586145c3a186f48ddf1bbc1614cfd80520cb25f1c0bb01051d6e05d80a687bb14a45f1875a87af0f7428e83d699bb15f466e4cfb97d21ae267cc1dd038933de13981cb038d33d60f5802701592fb62be83c317d933ce1e18c4499e3005c1b4403d837e00f40524cef83d6009c0c24ced85c214d25f8c28303911e262be86550f110c3e5f8830e913300945fe487d9132023443e4c478046311a675c5ff0bbd323611985f4871f13041c747a183aa0eb23bbc75f0eed1e2e3af878a8e0b1e1c382874185ae0c3a399c14d0d6f14a464686b6894f129c32b87330e821e82674c01d02bd339e03781dc99cb1dd43ad4be797c21bea3c4c62f17ce1e22671c3af18b533860ef866a98af18bc62b840697e70b5c5f94cdf8d8605b266ec6550b251d663c387588e9f1d3c2944bfd802a00425f5c021188d1d26299852b00360c122e2c74917f9012e2948beb061d01260258005009116f62de85c50a69336e150812c99b307dc2ac859699af080c064436787fe082c065436586ca148c1b34c7387da31ca66ac3f509ce1492669c3fd0191170613485c10c3133461488642999f16a465e4c9d802e14e464e4ccd8a3214741d54caf8902142c359c3ef0a4919b616782c7195d04d628b86b3026903e6001866d01f1332e24280e899930eac1814cc783d60722653c349194d065e12c8196998b0e840404cc380260042660c1cb010d32fe2d18537197b151429a4cbb85be005c1a583048f2b1e54358c7410d6132e62a3836a996f0d2c0234cb58b4614d2659c53d0a6932c62d28636995f153c0f84cad85be0f341c74cab86960112183c541060d32a616180e10de61a8e3bf86a2994f14e42b846af8d5e04723c0c7810d4b1d043524ca5804e0042359c7390f361aca3b9c7870ee5328e0ce8c9e994330c41084c9f8a7e058264ec35b06091d9e17687459922052a388cbeb0a5119f63a285288af719f43b345798af614ac2bc45d18ed21c422e5c5d10a5a172a64dc01900211d96387877f0ec91b3e00a8bf48cff19fc3674c998362057a64bc5a70a69325617784448ef72ffc38146458522138c30486450ef61e3e3c8878e99271c0435f814c99231af437fc7370dfd1a9e33f86a6991f0ba437cc5290df232363c2874499170b6402a83808e47101c338c0030e461d7c33846818f0a1a02644c0cf0021321e111814c990b1444292432d85be0cb263dc3f518f51e6628b86570f321ce2641c29d01fe04a2640c4eb18f131fe15682d098fb169429a4c7b85de0d8a63cc5050a4917e616e83ef0a0a31d42fc8525070e121c1844c7787f6168263ac4e509ce0c22639c38707a91bc637882c28bf30fbc2fc852498e30e1c1d54c6f836a06fc2a481848efb0b7418345f9868e0f522fac5f50a6217e23a1c67f0e8519ee33d877c8d5f145c35787910e751b463c886d0825713d403e812a8f331e6c3cc44c9870e1322390c48d0c351aa639087750d5131b628f836a98d714e41834c6988020342633c56f0b8d31962d4853498c7121c1fa82ef06d53186279865098bf1c5c3904c5d8d8a1a563ba869498b70b841c746e38f361b8a192c2df064931663c886ae98af1c843ba878898ab0b741a4832498a7075403f4c518a7e14d2227c517089e1ce4394c79b0e511d1e361816a8e171d1c29446cb8e6e1c2a33cc6cb080e19e43934c4f982e1b02336c66d0d51313633c86ca8d271e1c349466b8cd605ba613c23d184e3072625c70b0e6e1b22624c6710005311e00b8010988b0b6c2268313080e310e38287870e3d1c5e3ba871698830bb4333c6f90cce199633280028d7f19e435f4c3f85c2006c1d08308880b0b6c2024c3d97fe1c7261dc04f17ed2fe60018bf902991a5e3c2869681fb013c08b80fc8e4b1cdc392474b8a5210143a58c398ebe1c8a61bc1f1039130d61a485709867077c0b746c38a521b0c3c3874698631c9439b86dc985f078c0b74c2d847a303e2948c0f042930ae00d80108cd71b0c33586d9042930a608b80dc984f05bc612cbe10db1308e1088c218db2307e33586c302d9307611e821498371d2c2944c198dae305e3c286b6982b304c6078528980f0b646034c13843e084a344c7850d11304611085290426303e3a586db8ebe1b6a336c7750cd9303605d80210151302e60183848e331cdc38c4c0980520042603c3830cdf1c5c3378c058cda000a601cbe70e2d30065f487148e271c4c5ffc7850df12ff616c852897df2fbc36146758a521d34339c6750ce6000a5fdc00317f31adc3c2866497ef045c0364bf5804200425f9c31317e31c145f7c66b0cd319a40014bed8a520c4c5f5c74717d31e1c3824be78cde2f963a4852897c71dd43a44be18f0e1b0a5efc31506c1) (ReplayFast.packedGroup 6 0x3a0610580cc9cff12440744e7d8a76057273dc3570aed39e625f838c9cef071415781c69ceb139c276841a845f021c0408203019508b611782cb045939ce14e822a99c7124c6714e71872222ae1d7838a82d3061c0b4489184e60722443c8ab110e034c4484e6f809a19ca1eec3dd0b2539b6392876e9cd7341c20247458e8a0baa734c3a10d99399e0c381609ccb0b5433a4e6380360ea23ccc50105561e62730c6f905d9397e05d80429cbb0a0c0e34e5b830e158a2efc74d0ee6158c69885de9cb30dcc33a4e57832205aa644c01319113956197874097f72fec6a94e538d2602525f1c01317c5394660b814a9c9f01441cb85c49c9b12842024e4b80ae0e12601cc0306f9392629780109c8f19ec39d4e4587ba3372721c42505d5390601581829c7f306c71ec6db042138ee19a804a9c73077c0e246c38d8630ba3a9c6550ea538de16b86749c6b00846444e3380460042718c4c1071938be1d0838a8ad701042b580428e0b0ee43828c8a861b111c1864e2d80560caa715c1d50032057a714c023002a06740234e21802a3882713c5ad0a693896180801b07551bb601286ec9c47063c0b54e21833a057a70fc2230295380e70182129c3b063c0a48e1b989e05aa6dbc1871b6d38660128cc29887310c1894d3d9a7a316a2edc5ff0bb5385e36587409c2b0e441744e138afa19d2708c1e302d5383e02986729c1b36841754e0b804a0caa704c6f905d5381e01280109c0b1e3c39c4cff809a33fa701cc31080938060a48c1f983e1ae238ac74d0ac51c1638287149bff06746fec023030137ee19a8d709bf31dec3a04d718e8235c43814c8f866a323a6fbc2630c3537d627284cc9be700741824df183fe167a6f7c02b0309050e15d81429bdb121c23f83249bd714f421c834700361df26f4c5ad0986379e067841a8abf17fc2af4de5865e15d26f1c0ad014e37860fe80cc9bbf1c942034ddd876e0e026edc44d0625376620f8dd78926106a6eac2330305369629d81b106a236940af8329040a35a26e9c23d02d937462238dcf883e10626e6c447083e10526e5c4c3019e35ca6e4c2cd059e08aa644c2e31911371e0a080ac9b8b0a6c0fc82d09b330b646cc4dc3847a05a26e0c4250b7536fe11e82109b7b0fdc2d04dbb891603a26dcc2050b3d36de10b81609adb08f40b681871ada05826d8c5491b6136d619b88ea9b6711341884db1833e06026d7c3af088e0c9a685cd0b0ed136b60d78dab844a327a6d4c4930809369e1fc8cd69b4b14ec0d883510ae9368e2018da1865e111c1954d9f888e0c4a6cec52b0651366e2238d4a9a9f0b240df435b86b6353a6cccc050cce1c5c3cd4d978b5a106c20c84571b01365631e8635053219426c9c29f0ca1344e13186188f0b0ee43c2424d8836105400384471a25092e12682c704951e163c287409b230cd41744d8f81ea025a6c6c19102d9362e29c83490609362629e843706111e6e197879a9b0f124c2238d729b0b09b430c4d839aea106a6c0c4ad096e14926bfc63b0ca20b143314d7d8a7a0c126bdcc171aa535e621b8d77883235d600383089ae716b420e4d7197fe0ba2333c66705d135be3658d4a9adb085c10845c587021c5c2e24d6b87ee167a6b4c3f10b3d359e36583109acb10a42014d638b4a358629b85349abf005c0224d5d805635226adc01706961df26acc25b0de9355e1a283289aab151c1a483289aa706340a44d518e22352a6a7c0170de535361f683049a93151c6a44d4b876e0c4a3afc7770ebd300660083849a930d241954d478e220c426a2c391083e0c226a1c30508fe350627685249a7f120c30c4d3d8926101a69dc2dd0a7214d269cc21f042134de197841f0ef934d60c687469a4b0cbc692877c9a670ce41884d318466061c0c14d2f867a23a2696c19d02b534ae2ff85b88f231e442944d298622310e62184029a4f19cc36e82109a4b107c2014d2384be0922690c2250336327a68fc22104211e1e2a087869a3b0fe40654d1b8e7e1b5a68cc3a70611345e10b815a9a2b0ee45f94d138efa0cbc1884d11866e0c423cdc79b06512c362138b0c9a1f109c1764d0d83260522685c447075e0cb2684c4a106520cac1d78447070a317c3b44d078e4a1af2682c2a30ca1340e10e8cd8994310a41108ca108053406213877e99ff02c4602868b00d5336e10f8cd98422306660c814c8e271c4c1744cc985ba0042659c2dd0b4a32ca662c7730bbd32de2a083089957150400e830898af17fc21485b898a30b6c001479b875e0e023c8c72508051e1e00e81628f0b0e04197839106091dfe2018c3d05d91dd62d28c508edb0d2c01280428ed71b7c38d47698942101a3afc5e1080e194c249863c8cf30b6c33c475385b6315a39bc2dd19911bde00b8cb68ddb005c65542ed85aa0bb2173c2d505cd0bae16a82ea85d30b54174430d85ae0c32188c2d706210e0616c838087070b641c1437f85b20dfa1bec2d906f90e1616c83848dd71bdc37540038dda000a36fc6ed0dbd1a7e376869e8d231bb434846878dda1a1a34ec7370d391a3e39b868e8d0b1cdc34246d58ed21b52396c77f0e591c3e3bf870e8e631e44398472f8f361cba3a8c75f0ed91aae3af86aa8d371d7c34d468b8eea1a2a3a6c7870ea51a0e3c386828e7f1e143b5473d8f0a1d42294c74d0a51145e39f85168e77)) (q (ReplayFast.packedGroup 6 0x1b1667286c48acb08242b28fac9fe314ac1cd83051fdf0fbc1c54fed8c66141c330460784b6181a7f5c57f0ce93fa661486970cc9177e2ff85de9dbf153429a47978c7618e42d48ede8dd71bac3cb4d598b56118420e472f88fa3562356c72f0d593f9e26b862909513f9629b860b0ae13f8e29b860b0ae5317e62f83829807300c6034fe1889a310a7efc6510c7533462718cd09fbb169431e4fdb8d3e30a239dc73b0e5a1142723c25b08fa391c3034fd98742006c717838d1eaa3f5e2fc83049fab16b425f8c5b1dbe18f27e9c44d1ac93f460058007034e15240c180470aee098473f4fcf801612fc73c841509da3f367ac85249f971bec37e8be918721d0467184049f9307e40ee4c3d80160ca4196832f088e30f2586c42916193a3e2758e8e8ce319c42024fc785b60b545b74fc58a662fd26a3c2d7066a351a7e1c1eb03013f0603e8f049f7f080c0664fbd80a6000a7ddc439087614927dcc3c518b53ede19583ef06593ed6242848b08293ece14d82289f630e341f68c5a9f5f005c1814e6389ce0eaa042c08500fe139c731474d8e9a1ae27d6c3f10b413eae624869b0db603747d4c0f30425382e1a58e0a98170b641de8c0a9f4f109c17586fd18723df27d2c4251a553e8e273830707ea3c621c7c2e1071d3e860f681e705a1346600d8d189f3f171c13485ce9f3b0e841c44cb98a3614741968cb9064d3e6e3808727084e0dce7be837305d93e6610e8f97829a3e5667b82129f270d1c3be4e9b87da16b473a85ad1ae63a6c20d436f85d20dbc3a04f91885e1bca183c2dd060d3e3e34d86ba9f1b004c5fa4e6185aa39827c5c5451a753e2616282811e463c6a3a5c2db0e953e1e2a383490a7215d27c2c19f0ae93e0e0ef8cdc9f0305bc10a8f7f83be22427bec42708093dee13982129ef315f429447538afa1d4a33cc67902d53dde2cf85789eeb088460c4f73865e061c2bb404b866e012a625cc4b0e813dc601483cd014d306660c82129edf08741094c03800216046014d618a9235827b6c5370c1615da794c3f31e513dae132825d03053da625184069ecf042c7b2c4eb02593d8e1a8802506513d8602380411bbb12041fe852488db0f0c19a874088d315fc6ee439588da146c234439387260e5439d4f5f84be07ec0b881bc9ebb0b5416c8b5a9eb7128c202474987421d227acc48708fe0caa0edc5190a420f620ecc1d903b60b4261ec403187a0baa7abc3c907a23d4c292834706553d561e6838a9ea70b7c18a8f171be613b41834f518a9a31927a7c68100713d3634f87009e970ff40654f498a0a0f6a7a3c3f71be13d160c182b504ba3712773c54102c138a601180151c52099c1308ee702c13d0e0ea81c69c5301046698e289e8313a43274c6d87ea31b41d64ee9804634b412e8ee89e7f0cdc6b84f3d878635c279dc3c31bf53ce632785ce9e67073c7994f37838e07240e981cf1e6b07a41684ef18a92067c29d826904c63bc40b04f3383a615240cf853b038236c40bf8005055a058412e82d09c0b07547024f3187e2166a797c53b199d3cb67918660996b14fc65a4e05838a071c73b8e049e5713cc7764f2983fa02740644f27884a3a9a792c51907593c8e15e8f218566072278fc48d09120c1a757c2b51d5d3c7615e8ede9e3718e431e85a50ca13c2600e85411e113bb67418eed0c9d197e28882b90cbd32de65b838a9e33140c292848108fe0c1a78bccaf0a160c1c23f8524996f00742a08cb7071a37cc243850509ca1aca78ac38b18b60ca41968ecb8a063b2a789c39705d13c1e73b81f09c0b00640ea8e2b1df23c1c0b146419c0a1902788c0051e13071c0e2815f1e03058c78082931e1136962a38015004a3692783c2931e0d3c3e14181109e1b0a0c31d4f0b838e0714784c2af1e0f07ec1684f0589ea04b2781c4f102593c060b1826502bd3bfe00a81ad02bd39b62028e6d1a553bf600a81ad02c13bee19e82e89df3075400c8e2b04ca058a74fc02b1d3d3bde05880389deb00540ce815f05360582779c19f0a92057c778c00503053bbe015832c9ddb0a640e34eeb8526071a373c6d50dcd3ba6710819d1dcf14ac0c14ee587da0f62696c0151a593b8e3a18019010e056c1fc819d01953b861368569037d3b7e28886629dbb008c0d1817c9bdf153c6f74edb8a92358a76cc4bf1ae53b5e0e4829503893b560f2820503893b4e28886609da309ec0858ecf8542071a27bcec909ee043a766c1a71bf9178632a85e09d97120466a4385877a0e1262fcc5f080d3b2614186390c7a071c2d28d049d8f09f40e34101852e04040944ec5873e0d1c2924ec18a9e00ac7604ec3838a0ab412f8eb69d83060412f81c9055a3ae675c81c89d7f0adc75ec50f02893aee0eb81c69d73071475bc201052a0b4275ac42d05d53ace0cf85490aed3ac60be8eaf855a0722756c1cf03893aae0138eaa9d4f3a9c1764eab83d60292754c39105d93a9e61e84049d4b06340b58d7b0d813a8e1f88ea183fe168274fc54f0651149e29386689d3b0fec2cd4e9b88fe3a6628585249d2f0ac4284810702813a562c084a50709339e1018ce69d270b646054be38176004c5f18e9181023a3e15081289d1b0334745c1fd03893a262f38d129d0f120c30d45ef8a1a0ae42f7865e9d0b07240e2829504060772741c2a30c9d1246248826f01d5) (ReplayFast.packedGroup 6 0x43ae1728b0ca1d3109c82b8f7d09260e341c890b1a1620bb284cc19306724262039c007071a0e2c15083f3019608bc16680ff00e539467288702a1cf316c872c3af1bf542fe60d90270cf942c638090558d7e41527dacc1b0cfa305c36d8f989f1f0e2c1c6850520ca0a8600390bf0106020415090b098f709dc60a456b8016001c7da80cf13b602ec63d90bf072242e42b580df020a316c1e7901b06be01140c38f8ea18b109c8734f8f9f1e2c8c5e290c514f13e3e8728f8f21d2109c5be50e994fe439e10e87669f1f088c2148f8ea1cb2c3452e8a5321c70bb4380869f2187088406d410580160e1c08280a6a17f001c1c680ff01013ed64ed852d017642fc85c80d10ad6430c62d83cf1f6a406a861c387218543867f683daa1bf38bc1d0838d0a0a001c86f4e919d220f6a86fc4ab081a3a4429283591f5d3eae0018fab0e4e10122b5c00b000e15aa85fc0bb000e0e3485f8be2a1bb3fb41c690db89760f6a86cc19321af19cc82550d59a0e387a7c7c0db1f1e387a869c3371d69434635f8e1ea19f109c17550cd8ce60374078840481cf121407350038176002c0039002a1970cdc3a050c9885a2f12801ce5f20060112863c5190a420f4a862c223085a036c7a6cf4d05d903960728040a187002c85e50c1866e249a85fc4eb01013186630863aa17b02ec6068509014d30360058c0ca177072c0578082a1730e842a14cc188520e3424984050e3a1a5c60b80070446330285bc0f101b9303605d8c0d216b029c15d8140a167109c80850b1825201f48584073825201cc858c4eb0719039607280e9091e0112857c5190a3e119203fc07f010613d40944e8183a2071a6fec5051be907fe0158f5d034e37f40c18e8103fd42b62bf874ea157063c0c688cea153406c29283c50715429e2978e18a14b316c1c5850309ce132a851c3cb2035347603f8d1d010d1d1619e81930e89419e19a9066a1431cfc33e509f8d0a1af27fbc25d1fed427629083da9dd70a6c775509b85aa382284cc14b19b333ec3a04c338422336436c81cb17c230cc0e250979862100a649cc9305d94256295905886df015c16a90450cea1c34380836ea1271c3418850918e1a1c041b7874e86bb0cdc33340c18026069c060835d0089423e28f846aa0d3071c0e28e7704f641a2846c3c50a49406e1ce901a9d230e741c583f31d2142262098459071a0e8c74c42ad855a4222845c2c5059a0b2c12481bf03054216296852b210942261578deea10f0a5c094508588ae3d6420c508383f606fa74ccc5b1f623a6283ec2d1048241f2222c5190a361112840c5210a46111283fc023030541f60d18182a0f71c041754c898046322283cc0810542020a83ac2bb028907fe18a81ff20e941de0fe80caa0eb0c54839cd690af141c61c384149c7b052c71e86baa0df0af433041ff83fe15e2836c4e90c9541ae08a8086a0d307941685067866e233a832c3f307b5418e35f86df1ba9418610f8dd4a0bf15fc294505d982e2ffc39f814b05d6156c2dc505b8dfe1c94805c2ed2016101268dcd1b0b75416635e86dd1bab052c0c38dd50421415e38e8727182e415636f8f989d531bfc7548faca0a715f451d4e919d22020a828c33705d5413e2bf8a1ea09b12c41c6504b8d7a052a754c4931d5141262fe85b8a08f1394276838c8ed341143938768a08b015c0015043885a109c5154d3d89260e32189c313075e34f23bdc33505d61dec6d95041866a37e66fc82eaa07f0bac3bd8310a07b06346a9816b2077072c71c4e9b897e39e474d8c5aa07313942924e5985aa398472c874aa06f305c36b8c12a06b00941a8832a888708440c68e510dad1106221851f088140ce141863ca063015c339467186e20dd4338502f9476160450f502d893e16043a5502b989a303c814cf7f02dd409e60b86db1f2d40967bd81c6a04716e422382330bfa17da754cea90719408619b818d0e89407e19b8fcb9f960baa80ec6290b753b1e0eb8ec6a0370e8c2925019843e405e13b84a31c0540567658c5aa02712fc73c83a31b2940461c5900f98b60e442498ea6a01b1d2c730900b89260e441c65009885a088c16a8c1b0e9e398434d86bf0722330606e8c87022a33023c2c0550f093d5e2a08f56981715fc6054ee383aa3b8a3c8c2db0f21199e16a86669a13015c6844d1580aa34527ffc2b502893fce2768ffe9c5306747144fa385ba3e8a7a9c5411ea53c6616e8f189e2f0b7478b4ec5868a3b123b3c2d50ecd3fb61f68ff289a3169c2684fe585ae000a293c04d0a4d3ac60f48eb09d1b3efc7464ec19d8237ba73dc5391cf53ab60f28eac9cbf004c72f4d798a7a35e2303c47d0c0d3f8e2a28fe49f8715147f141bb804e3f0a0dcc1bb059e06e27c8c3571f213bce29d8ef29d2b015c74a4eb38a763aca37bc0250ded3f061598fec9ec70a847e04eef8a9e3bba7aec5471ec538b62a78e2c9e3f0b5c7ae4e8985ba3c7a740c4831d1139fe1ff8e8084df09bc73f4e8389e63a0a6f9c5411be5320e2788c82a00f0cf41754f35830606140cd81991e694016021900384d603a2800c3f301913ffe21e8ffd8a460eb27fdc2a309de193a7fcc2df0a9e14d27fbc29304613fd610e814a9fe7148429183ef060a0c0c29e843e98f70e8463d80ff0719134621b8419000e1df2267c4d10a32133a7d6c4290e95))) (q (q (ReplayFast.packedGroup 6 0x1682537c04b138127ce2a08b7691cf310400183910e4e36a41c6474393e6150450146fb865e43e2353c335219d180e301804b05ae14b429586fb0a6e14e47cc86cb0d3a1c94862821d20aa43a43b886a7186619cc1898233047a013c223899720922662353c6a7043a29bc4c1842918511bee301804b05ae1bec29e8f99043a1d0c2148673009e27123a1c7250d3a0b5c86646fb8df63e6239ac04f0ce51bee02582d70ce6013c37d84eb13291bee87489928d4f2de450246038df6087416b90551f32415c3b8874f0d3a0db43a188df0852101420180db01ba16ec2dc84930892112c26c86250c06316c25483af0e6a426435380e091bf14f455847438a722aa237dd0e914f901ce7d883ac8097012c2a0853d0a720e843a180890df6033c86f8072913b30941084743a172239a2b5c6dd042515a625f8c5a89d70cd436586ff21e5012e0258a7c8543307c7fa404b8df6012c15081d509d6033c7a19087038a39dc77181d5038a13ac0678f43210e1d0c0fe8e770a76001c5bc80bb013a316c25f828505963bac2b3c1bd02b50a8637d804b0a860a841c880cf05ae159c216822105da1c045ff869f0dbe415406e8213148203bc3324567845a3ba4748856b165a14b4295821d21de08cc11e8ab711be42242fb8337031a159c2b4889c9dd33a44537c9db16f229ba748c0cf14ba08747488aea9dc71d0c0fe81d5000e07c468e8ee31dd23bac115502ba0561d3a87fc21f1f2d1bee37d8aa0a17f087c85f5065898a316a025c04b0a7e296a79dc53716550a86185838d0716239c15084b501124192025c04b14f93a468628f9680974404067853f0df60c2c79d838d0716012c25a84ab1d213cee87f83911b221bfc8588f3b2207276c5bc8a6ca20343fc37d8b7120aa43d287fc537155143f68628f98a1f7014c33a4e91800e3a42872c39121c943e60578044a1ef0e4445587409f2f1af436e8f96a1eb0cd4386870121e71d047388d90a1df087461950ed88621052873ce79097e0e4487344eb800e0e8c1c684eb010d41262fb8429209143ae35c86bb17c21b6c71190e39efe084a862c2d71c1d42ee33990b09f1f1afc660c18f02951bee37d854107420e34717830b1982141420080071f1d1bee37d8a7ca163063c35e86c92023052481d8e22a01305bc7e5c1df17e13e9e10e852b001641627ccc6dd0d7a3e6268bc6df030e345c1094f8f8112438279fc18504be060279ecb770a6e2df2555c53915553b0e16b8fbc8df7109c85983af20821bec72ac53b1551394629f853b179d35c66208727072234f47be4c7b866a10947e548f983aa397237dc30b11f202247c786fb2172154c1c88c7b084e42cc1d78df90662109c17686fd18723df43a887010d3e3404225844d14ba438c11080dd0b7213647234d53830e374a63dc391084e42c25bdc335084e3f2a535c241030923ee386872706251bee29b88f916f623ec1c882e90df62fa4535874096f70e4479e832f18f6002c003821d084e431417681870e02011c34f80df01b52b261e1874091f3239c4ed88f9159242cc29b8391075e2dec6b88c7b866e0cd44974b7b875e0e446b880bb0722002c003832f008a061c8624b798a562cbe0f58cef03763b0c6634ac991f2239c2b590b307220ebc79f8935084a087c1768701120b1afc36f8f9691f3239c48288f894d70ebc8594905a16614dc47d83af072235c247dc335165523e647383910ad623ec19b82e90df62fa43a090eb075e4042473c9db07160ebc66088e70a6e14f40258b0b21da0a84057809d121229ac19c8b76809714dc1c583af009643b415080af013a23e419b8a6a91f30e2c1d7892f066a1d0416b8be920121c2a025c53707160ebc16b90ed164639e4486804b05ae38ec47c48e79982276c1c583af071a0b5c003856b1ca2239c4828b2f15922f1420682a1015e0274535832f06720c0c5bc4ac987160ebc1c682d7000e39540678e79081a0a84057809d14d60cbc19c8303159231ec5bd4a6b801614ac3a087030d02305c01c8d53030e064c0c08a6a9cab087c84c8bbc965f14e45be8539165e033c73c8acb170231ee2be8c7a965f14e45b849059ca20e341c58905075e001c5918e79081a0b5c2a18303065e1d045f4870b121b15f459749058aa642ea473c38b0542027449a82d7071a23ec473821f07160ebc16b800b000e14ac2a190091c7e1c2c33e823317d2305c0c28905081a3952482c92711fe063c70f48e78a7224144859009019e39e460a88e704ee2432728c38b075e39447d383370e821c0c3408c171aa60e2c1d783370e821c0c3408df9001614ac15080af013a00e40c38181085a29ba7d3d0091f4e24d2804c57d125239e449c4fa7800e4022728c8fb066e0e2c1d787410e062ffc8698a5c9983276c1c583af198214dc29e8fa721da2c2c8778b771ca22422877cb77067224227d3ccc113b614dc876838d092643bc19b8fa6a1e307ac0e250ef925e0cd47d350ed81760a82660c56b071a124c1c583af21da43bc87890f30a7233045e783391ca3064c3a0821d1ca143ce1c590ed071a124c1d790ef19822df2878ccc11269395672a8302a1df43bc3a08709187210142148b2ca1df23ec19c90bb961614e45954d53800e06346a990bb007143b61c6849321da0e3424990571ef943b687584050e3a2ffc175833711f5) (ReplayFast.packedGroup 6 0xb943c98401084e444c8858c3d0d3e1b7c3b78fa70b5e088468f8dc10882037406d82130b72096c153847d04e6138c14681c9038e2ffc05c82790c3e188c45686a5857a3b4a05cc6e90dc61a9435886ef01c2047405c80591e5221ea5ffc15704591e4e2098b2a89d7063c7fa441389d63ed420944eb88263e9c21682211e9a296c4b1800703aa3d0c13982130dba1a7437f80dd20d60bb2209c41317fe442c3b791130dbe1a7c82a879309d52ffe21382d5044239423c9d11d2226415416a8fbd13ea14fc51b44eb884e181c27582211b8216e480b80db01ba084c12d847d01e633447be87930e3a1a8c5ff900701c1104e54b80ed1c1e10b47cb8e550f1e1c0420980d09f2f0884216911d05aa276c0298fbd0e021dc43a78665200e34ac34b857d222d383e54b911d05aa3e9c10e8f971c1e276a88bcc290826445a88dd11b08053eae1398214882714ac005841305d939467d5910b22261b7434f8e50a227109c8894e6580ae399289fc0551fd544f60ea8ce11e8544ee2be8bc88a8714ac0ff854288270bac1c8832f071a104c1955139844238fa89bc223085a3d361cb8f4ca26b10b46144fb585aa15fc7da51338a4a360421a8414a263064c7fa512f9dd644b67b58228a0d70e44835512b97de3842894c3d1079214927e7c00b0a560cb47db852d1f9d1e6e37f87190f360ba219dc33b08560baa7e7c3cb1f9d445e295800b174e2f1c5e489b9222e24a2893c2331a05449628780a6a247442c7cc43738dfe1c941b95005a00a01127cdc2d51f3541f6262838ca077079483e4e0d8f221bfc7065011831e4042329d03b029116463298590a0673c7426290329c8b15f47225121a1d22c4287fd05b21fd251e02789469c3b072c0ef8e1ca0fb07a483e511f8d9205b288cc42722314476295800b221d446e223849306560e34197839105cd446602982d51f7a35c288bd1112147428c25d84b1215107fe0ff9034a22b0b546204ce1838a09cc67051138a56002c88650a398b6428c1c6511188b60d3c195510f879a3c52886c7270e02368a885c4270a56002c884c6ff0e4a368e6d182eaa20f316c880838aa20b0b5487d50578a56002c82b51038bee0ae615c8ed2a2030e1c74f8ecb1ddd424622d832aa0af411c7e64f0d9eaa0f3474f90151ddd3b3e7b1810e9c8f10a42024e0984c61872634c6731d210cc602b82d71fd5012e025833114fa237e2a08a5a86ef12842bf874a8097382446f8b2b0a72012c54b8aa900ae0dda46fc3311c12237c63490fe9c1341543b89057043a1004198804b0a5a237c0688429080a16ec249863f152e127c7868ab491bf237c53e4d6f8a5634c6005874f1c7e1afc6984c698662012c16b8a7714f2033c339805714892ebe5b880cf15952d966b782d720bd1e3e10f89048f1b03b463447818f022ebc29c8b688f0314dc29e8b648c0f2c6429f8bb486df109c70443338c0e1e0407043318662391c19983350f1e1e341b78ece9f4f296c29f8ab09d9f3b3c06783b50a7e2baa3c6c33505ae10b411082eb0e021bf437f869f0dbe1d4429480dd0422084c2dd858105223344153878d0dc60dbc13c43779f4e440c1bb8a6c9f4f0b5c85d4b2b96562a823c7c333066a1e3c7234e959f4e316602a86728f1f0b5c82a909086670ccc72a46a1977a033c57343b59646033c55e43339c8e3cec216821d21fe415434e86ff0e321dc406e80db21a60bac17685bb0b72138c1488333072e096c07086a10d461e3c62c839319a204741da8e949e7744045544e5181ba03bc1094377a18a3e9a198c2d7084e391c198833505d61bf437f8c390a523df41bb8df8866339441988e559caa296a728ce4705ae394479d8f9ba0aa3e647cd86729e773cec59646eb8dd609e2723c04b152d13ae5d6853b16310cc6110842720aa415c2758f990e021dc47e98f7d08060cc434e82ed0b7213ec26a8e4701b5440629b8ab09c9b109472650cd8e3611a2647c2d7191d3d367a68c289a6334c47fa46039ef63d0a275c42720aa41ea025c4eb0096180c7c0c04f12c5180e3018b2b819e2922537c2ed0dfe3a424becc4d0dbe3e02275c4eb0a8225f453e44eb89d6296a4bec60305ae199434b90cd12fa14ec0678a6f165610b41108c2915cd2cae4be90cd1ca125f630190cd12fa0b5c3328697019e13ac5958abd0a6e2cb4619c42d186525f6275897ca1e70fe485ad0b50151433616b800321e942e629d8bbc92db014c4b64ecf978a14fc59144eb89d6087c30180cf21e60b5c7cb8673009e2922275c603019e43cc2759101149614f452244eb8c06033c87982d7217213ac87a8003009e01344e590b11d9d42e630180cf21e60b5c86690b88c07180c5505101809e422610e82d7211143e65518537153d3dfe7fa86b90d762f8436d8e231efe304a879c04b12c5437e27590b0a19f144c0a050cd809e3cf63398f9895573cf429e8aaaa1732b9c29b8aeaa133037402e82eca11319cc7cb504994a614fc53f4fe9809e088c7f44ecf96f2290a6d4c04f0005180e6d486030a76296a446c1171119049609282971d9d3ba610390009dc714fc29684c51cba0a0c1c681d318c1334e0208cd3008d36a66d48ee30a8229f2771c60314b53a4636486dd1f0125f6025897c9c2b014c7d54da996f62aa2619c22118513096381849317fe38541c64c1f840a)) (q (ReplayFast.packedGroup 6 0x3d7481a8351034e142c2bb848308cd1a8e1708eda8c0315240d3907e89c315247264375802a05821b8c02b084a087c831910c84df087410841bb837607ac8c08eb884af0b846524237879a33f205cc029221d019603280b906e2109c11b40b981722a5a11bce5906ea3f92070c00f199d02e6137841300ca02e485983af084e3f840078f51156502e6536826f00ca2dec00384130172109c1b9800f1552333c559406580ca2a2a05cc00f082609bc0708f51084e1e3430f800b08020b9480590e914be11343bd840314b21c7439385490d2e1cfc36f8c7d225e29742208221194237042dc90b31a02037406d8213046608dc11d84e10c020a2c0c280b904f1038607090e914a10386805826f16f6109c209800f01c22964667877714bd0386213826f0f1a187c10e91772166408434f86bf0dbe0ebc06e80db1fea08441098c430516095c11c844904f2038435186e4a0e71b2c87b50418e4e1c048a9500b80ca4482732c57f1cc93bd6384870d0db631346b64373889a0dca456cbe917c21d04456816a81ef03dc203463f982e08cc31f81489c9b07ac66381bb038a0a040d28eb692fb113411e897d11f535c63938701084a402a471c21f22ce393238fcef5033a38840e7917e86e7425c201871f0e4e2f8436f918b1b7d09be03291891522109c6b8837306ea2a7485983af208209ba1bac42706e909be03291891522104c8c68a61084e0ebc6fc832f066e002c0038aaf11c606c4023804502be09bc101907286e7462421382d5201a14a41b98a9ca31b46246b8918d21d22a72371c6e304f146362138e5906eb0dec1ba8ea69ae301948c48a9105aa000c6b883711539462e10b820f1ccd425e2269097183946268c38427205a2a5a8c3c57d22a9461623f85f6a30705840b1819b03b1460612181ef030945fe75882d0a2fb15dc8bdc2090b3d45e622684029ae3109c16a8fe51ae11dde226823d0eed45de380872720151d4e2268752a2cb168c6764da985aa36a26d8c5491b61458e20f862ca2c3168c30585c68c5b1b6c3c5862d042518fe0c3817c8c5b18fc3164edf8b463b7a691ccef03763abc691507b9fca41ea8adc57d173d448e21388e6a0b715f45d1406588020192819d03317e10dc621382d50e4e1c043a78f7d06e20bb2825c04f11cf0b544734e4b8942392a814c2070195403e286865a9a171284393871b1a16392a6f2c3fd06d5340e0328aa099c308f48774c4f99c2071a611c42d111922b60c38de487270b5439a4169842e061c6114065884e22b48ad82d50016001c0b4821d072608f46df8d031c7e1b7436f81cb0d3a1bfc392905b2286194c06e82ed1efa151c0c7811500ca0e441b8808713590e4e185821d084e241439387011efa100c8a982ed05d611cc27d8393153505a60b48a5a987b40a460e46538ca6307413981c70392072c0ef8149189e370a329c6d90dae2f8460b86531b852cb682d904a857f0afc3314afd8afa2eea456c427115a0b5457e821d120a1c9c380874f1efa454c176837116812bf6456816915f922b6456854f22ca05a48b08a60915b153c0b4915b08260b9400785350b4a1104116854f22ca109c5968ec10442079461e8d691e3a448c45485831159302e0298c0a8bc315f42f0436f8e4a454a0b4c16906de153c8ad8a6d08260b54559823d1c0a258c61789db18d3013463446a98d5203f2617c427079a403c7aa436fa2b605a41b78c3d01a20f2c005910f14da458c76081e91e3a051427b436f8016443c55989db047a30bc626836ea23708f4617449997de30ba1b7c42700161c9c380911b1ef905a654b857f22ee456c20982d5000e0dbc5db816916810dbe8bb830b14da109c20982d5000e1d2c294836f0f2205a424c86ff08e60e4c1764c3184ee3d6c6188c1c8727114c3968392a2ef153c891516fa2de2e9a8bac57d163d45ce10e82110dbe450a8b2c00b22c945c658a8581165145be2c08bc8a2db015c0298a1aa2d715f45795169884a44326d1c4251b450ae62a582b88e531ca42295019884a40628b3c9050e4d459610e914b2285456e550915b0a96458e55a91618afa448a80bc221202d457e37f9006a2bb15f42bf8a9ca2b7104c8acc54b001e31928abc2631d0d404662686bf20214556213900ca2a7109c8055151a0aa450a27bc283098a13dc3cb514f830e08cc71e4f83875e3e0a8a6c34d0c2615c28a5c6df0d7e002c6ea5103a20617c23bbc4030e4a3a422f0cc1b0eee17828a4c5210a3a0fd426583889f5708cc7d551478b46451a61ec4271879451e30585cca28b0f3480a8f54824304841175143884e44328a0c1d502c544ae30585f0a247109c0058e0d85aa38342944ffb894a0e0a2e4c5cd1ff6172288ec2d11f423d1613f81c29bff3bd46ff819d1c42060c0b081f9056a3dac1684e679cce05b26d8cdb1033e05847a2815ea22f3dac6e242b98bee17c415c832ca2270acc331510b89e60eb287fc1eb1d8141ae11e8e909f6b173c2e382691d0d05a63a78c4d02d13e9e82384148c7f18fc7d34169985a08f41398e3f0392085c0ef816902c13e9e10b85ce9f2f072c0e14e558a963192728c42521fd383e52380cf150d2ffe2508b8696270884589487b8dae1cfc69544138826012c545479383963972374c427200e314438046b1831e44aa209c41322461e4a209c4130a56) (ReplayFast.packedGroup 6 0xcb47db8c8498e712fc20d43d58a0a002c0028c7306060c241f7852d07aa10642558cae9e9707f47a5503b804640ea271c4e305220472915c523090638b41ed4d9d804a32ec1a58d9ca45307f4064481d83c6195440e8847057a1972913c285055e07126c1c53d0b4e360a912c057094a16047495223831a194a863c4331aea488418a838d218d48861818301000e14b420d4d75882a105c2968d74986b14e48e78c351f0e00141368d3f1a9133c61848cf1060120de111842d106d31060288c40a43f0a5463bc28105a115b6104856d18ed18261ab86f284ab09543044cb986c60f4465c521d856205128fcc4ed0c830fd4292462187f247e227ec4d709fa18843204c7187da31c290dc5ab08be107290cc293055e0b428ddc01d0056153c0c08e411dce46ec90bc2b5222d48560e78f0b02b5484e2178524a423419426282830f2d483e75682d104fe3cda906cc3f231a3e72905c00524130e2c903c5f9071948161d08cb68e230b5c3888db2a33f10dc8cf52038146072476b8284995311d41558ca8a403123435950c988c60cb2544ca5f043e2ada46bca7515120cf446b4b2585b219d2586c18d17dd19165868b07085a2c9223cc479084e432223ccb7108522df212dc47904b616c432251ff84ee2e028b3cb0b072e2c6281cc2b51b89396e2828cb898f3153c7778fb718f1353628284e5085e44a429285f91a99349629884188db3012c29a46c38afa1b0a0d1c44d0096001c36c86dd17d21c9469241a18342068c168435387da0d4c1824dfd8a160c141f68d4299d710646fe841c8bb7169c21b85da8ef3127c7494755866a0b9a2edd1670831160e00580a88abf14ac19685051f6e106484290388abb153c3bc87550bfe176c2c1855f0aba061c1978e411c5a08cc2238cea8bb717fc015854f0ef21d542ed85dd088e08cc1958e41065e396a8fec39b071547ee0148327231a316a62fc581093e317a8fcc0751f7d47de09c8de2887b152c272843d08c23edc63c832c9d17032466b8e8aa3e70b748f951f58772322a8f9c53d1dbd31562a38c54a3e314ac18b8304a3df14e42a38349064a0e1c1824ce98a8233a28e5c017239547b62d68414a3d707247e481c69a77151c69d51e98a9a33b28ecc00723b1479e2308eeea3cb001c20683088f0700543c143838afe0e0a8f1c2d50005384e16a8e129a4b34946d9466f8afe0b641de866e8f47045c3d147c181a61f028f0c32f060d30660e58c18a3bf0b6402890ba95933b0c3868ac89c9700143be430d875e0c325f7c2d717de05aa44dc3bd10ff15fc7254877913621dc019887ea3bb087471e509385ae424a8edc3c317e5476617d841aa3af152469d51d58afe3a4a62ec09518ba05aa8e9c18d21ad47464488212a39f0d2437950938006424a337c66f070121d601b803510e94736182832f20413246643842d19220bb28e5c2e117e9300e2c08c028c4f1c0437e86ff0dbe1d4429482130c4e16ea8e4c2010379471e1a58349037909ae1358ccaa38b13b421f51c38a16119a8e0ce890c3546fe64c818505760b428dec4f1210d080e2a0801d0352080c024503f866a40fa75bc01d1dce3adc0b14d7d8c363a1c24484189933060c0fd81848c9b19347a084350c9d2f7e2408bde82a7081c066414f829e054c2e747838a76326239cc43d1afa10fa254c7390e6212a233fc67f0f0546ee2a0815e84930adc09f4245848a06ec12451b983aa070a88fc1cf0352057a34cce6f223d1a2e34586988407080c0af51b18a9e37fa14ec29d025910d621a919c84c309848d851b784c203aa63fc25d18fd46d616d8672a02f10a480b462f99ba195431751b38a8e14d28d8c48501d546be27285070a49386e0c68e1b02953ea67d48404a35b3f341ed4ee7803a3b9a8c8d0472321469e1f88df08f17139c1c384cc8ebb139c266462f8c5e1e2c3ae44cfa34e133a8d5c0131c652d362168427169946a61ca846709020ca28d3c4cb09ce0e2a867c0a5219e02a28d2c02702f9468e2788128a3433c8c769519f8b4e002c20c80050a7a459a8cec5a70835466e2468616a333173c2e3848d04d2186a8cbc08107e6026c11751958b4e10dc20c51938a620e3420d841d09da464623f8e98a31f0ce4187518d89ca11fc8c5c5030a49459e8b3877ca31301441cb8382a3073ec46428c5aa3033b2c1cf8caf18b5459e1848ecb0835458628583d89a87350c3be514d87420c1267ec1f919f9452628983daa06740cc83251338a9632d2897c3fd1f7d44867d8911189ea0eb227bc4f720c940ee2a6903aa21f16b48994f5780523d5a38fc0230e3d42b600c9182a12f0fbc8a4507f85b242b282fc2d920bd3f3e7e78ed8a08b0b5c339503585b24112391c2db0e45408616b830e9c4f0b84713501385c231926ffc0231bfd402e2a3914c9fc316b48094e29859e38a27d1cfa319553b6e29b91609cbf0b8c7134e4d8a964442060c0230181134629e84d09b83008472f476d802e1db26bcc5a71af136c62a390349b1b004c05d8021008930261708c0899fb044c15d81f099430d3466a4c4385c20042605c027002229ae2998b2e94bb0b7c604416982c605a40af4a598942302a3c6cd8d17ce401a0ddc54d004e07ac53581ba8ef70fec6dc4777a0aa23ea2bbce7105d107fe2bb853703fd1cfe29d8db083ff15240ff45778a92)))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c66348798322384243bd17d0ae121d643b887510f200c444052bb859e0b2c0ee92b9a44e071a65cc4ab0a491bae2a7802b1b311abe10f92b28c87139c66684cc8c5318a4375864285830b043574c53a3f20bbc6298029197113962728f5918f14ade015854f002e382c1a592b524920ca295acfed1aad1d5619a87551ba20c42959c193029532e628e8cb8813f130c04f4c018afe30025f6c2d717d905e602b8178a4571234915524d83a6493292cc01924b14ac6214887aa42b0b3c90a51fb879a47ea8fbc51d23ed1da616c8768a52b0b5c60d4c95890e325291ec017252939ae2148e6a9ff7015c7fd431d819e0c727c2c0cf247931e60158c789d6f150475b45018a923e1223dc52f08f50aae28082aaa257168c8954d83886e360a921c017248531ce2d68c72a36300548d84c7189ce31c236cc00f0db14abe1b6915c97bf0fbc5ef514d803645323c5c5050f15447e00a911e9bff00546ff527d853249f292ac5ab24a9493e273924ea45f033c91751f9890e47e2766c5491d990afe28a82be9c9b0094726467185b219c28a3c60b0b4614dc2e3829f228d4aae2fb850d0be540a61fe803f2051498e012801518853c1e005800706a7151c1a943e78016001c05680a707ce4aac6f04de3a1a2463264ec4830a491d961fe80c687cf002c9318de283fb07f4783433f87ce156464e8765067d4ab62738505070e131c067878a87530fe41d583a900e21df2138c22d04e11cc639880429ec30fc41ec445b88b61492398c525090a032406382071ec109c60dc8270866708f4199472b8e621caa955c3f906092ade11e8ab6a55308f455252a7948608f452646ef883e1e42371c6e30ddd2c4e10e8b129ae70b6c8da85288e5336046b946778e5219da952c50d2225165e0fb8596a54718ec2838636a54312ec62d529f9e46198a09ac4ff02694a764ff80651435462e273918aa5370c1c11444c989ce141426448fd91e6241c0c788fca11b1414258908ca533152c23083249a37346c1094d679ace49ca94bd26f0972149294ac359060e122c0214f19996e0e6c1cf8f191e2e316a600c3b71802352a949c24304820b42948c01314b94a3e25f83888c5f15f43174d8f877a363c1c2497f844225fa946c00b000e49241954fa78a960b842d584610a6a3f3c881928b09563e9a945c46107960f142a5852524021224195800b247d4a261fb8db8a50f16ac20e521d8a26028c90e46a989461aa47ad4e6b9cd6321a839c2d5066a323c8398528861f0b5419b83b7061d06a60d4815a9c2f0ce470b9272a50b3eec184528389121822940c2df0056340c008518f8c42054c1fe830483af0b2c0eb9068a01700ac2a78180986b151c1a485390ae2402c308848918693af632383aa99070b5c8c74b09838e18e42798d0486a70d241a945db8a7a176a04fc2e319060a0c5f880110226027c57ac2bb1d7913f61f484fc91e723cc584819115e949fe6e4815c92ff08744bf527d8c623d02155c2ab0cad49ee00e873ea1a314742918464980f01446034d2b844634ac0c790d10ee12c960288b24a4f30f240148345064d49de1cd85249d6b0cd475a52419c5e453461f83ef248149d621b919ca4e70b5c29451fd878a47f22afc52d0abd49c6116883ca4df107420d926d88ba49ae2198524a14342846955269873e0e6c1e58ec50a9642442924e8f81023a3c041526787ea0eaa7bdc53f0b4e10dc65583070b8e123466a411581ba04547bd8110a39f00748e752658a5614c42e650c98a964322931c3ef07fa029a7f1c77d1fc60fdc7dd5261878e0e2a1a9c53906560ca41a985392491470e19591c30651497e28980a320e947661fb8d428ef314f421b85a7060247643be467f830e3b9a23dc04b002109562c083b90ef102761f9809c832f156c23d82550cfe065a0bbc5310a5a060c0b0818102ee057a92ec5030999496e2a6819b048205fa92cc1d51c0a0714297841300223974763807f013207f468e80cb0a4204a292bc05520890e1602a857f07094956003800524a7152c2309251883a10647e6c32d1f6e14142728fcc98ff0a4c63f524f8a0a0fb4292524d839e3c8c168524b83f60b3c1648eb8a493142c6a152478a72005c6d8835b19763d7423f84ed0a160d4c29252458692151c29c84610b560cac19280050016473c6a6841ca3670b7c8d952438a8237fa8c2c489230944ae2a2912a90f7088443d8dbea4833eec17784bb0719478620f91e0a47f16ac20d841909561164292523d89820e841cd839f085e149483b92178a260e3a83bc113021a0a5c782431d8982464c91790771886485c177831d082d485e1cd839f0efa10bc292845d07960c9283bc39f000a0bcc19584571d31027604e9076a0730ef42bf83971915129612e81c92072071a0bcc581094a301a0bbc17702f2485a720c54f1c813c062978f00818b081c0624f01838e3c040e2523b9f12484266cc33919b2343284fd09f0071387672e8e1d17e11e76396879c9b6b3a7c71683ed1ea534be69783351b6934be6978ad4a473043490e81108e9b1d342b15237888e373c1754c839bd2130c72e828319060442787c3b71c2e417a2bbc6cb0dfe15dc3a04d91898a3c3a174cd9105d20cf4488522f8a5a1304917841ca46b42842dc455f8abe1072919ca9b24631184542522f8a5a13048c8841aa45b) (ReplayFast.packedGroup 6 0x1acc1824deb8bd60c6c809804b05b60b5c74d8b8e86370b6416b8b8680e74b5c18d82d705b20b545ad8073196617ac6f5807290330d243bc431b8b4a01cc96b881906360b4c63e82d905aa14f453b431b88c2143416c82d50a560c6c2a38663058a0b1c7438b67086e4a6c2e652d7a5ae012c74d8818a5af0b4c2d2853500e63e8e2f58deb8a1a4a7a039c2d505ae20640398deb097e3a6c0258c5b1c4e0c7c53a4deb80e632c616a82d914ed01ce039881905b20b5c29e8437003637ac68c8d890efa0e94240852508ba2e1a039c8190b4a01cc96b8fa30c6a206496b84370a7a16940398fa30b8e173c13485031ef632c414982289f4710dc323864924ce3e8c8f5d27d23d5499e6c192670ef14b5e16a82d916ce01ce40c84bf071a206425f92410b4a18d43238072a483360c8c087789c9314f46f5c01b2481206640c8de185ae0b6c5c748198b4a0b5440c85230902120c23f8de11c9214f46f585c71d7a0c026f0c81905aa0b6c6f08deb16e1378616a82db1bc20c7c6598b709bc311fc24184810b4a4b5c29e83070b8e316c93e81c91e3a071a6e3d0b5019a37841648dc6a5af148c28f83ad0715206640c850b0a064b5616c82db18b62a4a40cc819246649c4963c2d505b62dc293bc5471ac549c61cf9276a4670b6416d8ba69033387c16a8e490a7a16946598d3b1ff20c6c2a58df31031387e1c5908d07192cfe1c5838d078a22ca58ac5530bfe185c438474d8602466c1978cab05b21d3447a8a5505b2064c54a48f585b223d44918921123a088c2ff92708e9b0b6452a82d9162a2a6454a874d1c3d2c5616c82d72465206616c82db162a2e9459f8bab0fb7063c329405f8fb6017c03088188fb71f6c03187d0a57b11849525237a18e14927f7cfef0601471642f80d501a6210414e87e6a29f195408b87e68e9b17fc3a647d3822e1f4a856cf5509ce32b2599c7911a6e1c42272c54f0832139420e434d8a8e3edc1a6832a91fb13048c948a5914a23f2479c6c91cad229647988a503262cca668ca6311aa064453d4cb98a36140c1b58324916b316c459c4b5197122c68c58c5a8dd3013c37448a79b7a307c166807e914b06344794561832215821a6c34d0a4906660cc819b05a1089e0cc819b0a7e42b411382d08f2b2a342128a8689c733443ca84e28b6716cc45188a50b62229a2d9c8b30b6622c2459c5b50b6e22d22d9c5b31165452e3be91c506093fde28e85190756193c25d863c894b3fdc25243dd8afe0f72724c2db05b22d8a6e2c963072e01441bf4249a08e121c29241e783ce07b46e282489283014c4a04d33804a392249fc05700aa24fa0d4c015039e06a2272c02b09c934ae2168d2a99f74acc67d8d32a27f012c29686cb0dfe48dc188512f8afa272262cc2d918b143de02a83b9204138ce025852f002a38ca724c01500963922848c04b2121197e2f7865f0659429e22688faa12311842af507f8096429a82bcff50d7e450a186c391083e0e2c1868418a06f1af4364903ca047004c6214f7f839608740a642e78d961bfc87b82e69eb3006c1d28302837b05cc19280290a8e009433681bc807f00fc8974da780ea369a78ec2a31f913bde71783c71a0d119624084649dab40dc3574c978a7e325a74ac33d1ded168676a85a09c2b012c7ec4d6f87864082683c04b187e45347178c3da08e121c610c3cf0a492bd60258c3f074210341c648df847a30f2454c4311143116420a489f8016096c025800706524324762852518d60e22445c0651615221e2148736910b0d1c22b832a91070b6c296852b044210a489c90231ac91ce602b8fea80974b1c02588de8e6f0b6c70a44138a3e12146e0873685e3387c6838d6484b70d1c848413f9496033c551404ba58e14f40258ab1258e14e4554818f1efd012e0258a6d15162de4963813f115247f41e5825b1c5a0bc41a3838d0a4a12ac25980d084b7104c963853d184247f41e59057001614ac29c8f3d043a1504116804b0a5a001c18a873924d20e841cf91011e3a48a42928d9508de115c91584850c96034457a804321163c144428887021e09cc10986d7182e3fd419f889f1142222c441855704b522a610e852b229641fc54b45df85b22a5a09fd2c70a7a08742a0822d0a56002c95e83290696177c09f8f4b1841177e963852b00160ca41a592bd0bbe247c2bf8d6e827f4b1c29e85410a560b6c16c88310f56287c5d3808f019e04fa2efd2bd258e14e42ef8bad1d2a28c22efc52b00160ca4197832d257a4b1c29e92b30d721af435f87250bbe2ed462c8a368bbf111c025852b0016177c6b2907f24662e9a447c2d9227d1ce6963852b0016001c18183291c5a3d642058739208e076a442c8a9111e034c4424f3d9d3a3cc41944c21843a14ac0058185229e06023f6c2db1e790aee11e8c20849348640e3413f80161fb4124813f05760612969c1df1d811ade35b8ff4a5a31afc83f50d5a1aa391a967c7590b1d4b363c78a06a59707140fe807ea59315fc16c90110e9d3fae16c8feaa58f104c53e52c5a10e148406540f18d3a1c942148e4701ba03c48da4249845a09243f64c21984234e2221c23d08853ea67d480dca587079468e52c189e618ea818c2d920614afe9498f34a57b14ac00583290a56002c1968c5b1d960e2a892c00b065a449485a517d80ca2caa440cc5b19ea)) (q (ReplayFast.packedGroup 6 0x2e8c4d4886315b921a616b8a8f0caa1f2a3d6c38701ce0f2c3d692e71d8a16d493848658a9616ac9459102908f195441a88650bae211a3e5d1c50f95218e08b84c68f5b0f2c16d82d501ce1eb47168ec516e11eb61e582db05aa1eb49388b708f5b4b1c1e683cb05b60fb407383a11d8a215c7988863018e000474488670f5a28a416d8929016226e23d6c7b50f5a15543db486785b62ef2431c84d1bd6122c37b8ee90ed9215e6a4928f000a4a0a000c3af00020b6c4228a27136e2d244938b2103c602c40c68c5c909b009400b8cc8908b0b6c06381b9125228a45a589b9016206443d3483590e2218c2ec88448fc721c4414858910d11bce16282b31fbd1ab616d8bc88b6b10bc6f58416898f1f7c3f385d50fc511fe02585348823078c61343618b6a21aa08ec3f506c103ce14884d701e63f9c356811c81cf4b9c1cd839f01ce32bc80a43218742033c83b42fb85ae2a3217cc2d9100e203c40685b11531039e073847f05f20bec924918d064249b496a432185b20b5c19083a1170d0c8607384ed05f20bec924918d18b60eaa17ec2990c9d039e17e80e71bd60c842088e63199a48cc20d85310a5a0ca422dc0051a85104619082fd1bd64b7416c82db00360e9c3be852d0822106c54944118a06131c22b918a86430c6c17ec32101ce316c4598483073e1044205828f05f9104620888b31d31104614784830af237c4204cdb903890c8607382db05ae0c8437980051aaa2e3a190c39f01ce0c1c45882db05ae2e3c2428483051e4b7416d8e9f08b61bdc807859b0ab22f0c4938b2117822d2432a818d1021039e07384090a1649c4241828f05b60b5c5c7831f06424a3c79e85591779102691980e78a1637ac18382d908120e7c27384f51cea10d42968d43002e08b407387c108222ed23e0c2d91631104611187d50f8220d2204c50b0a4a115c18d850b0a4a115c2418deb051e0e1c8c98e7b05fb102416b81c51d420bf2204c2d7183e0bf62ac8b96851f4b742ef92e7051e0bf4285840909fa10441d0839f070e49c46578f17090637ac8c9841b0a5a350c00b885704020774165884c90af0e1c0e381c5243a07ec83b92bb109b21dc0df4411a5ce0a3c17e850b081213f42ef8411090232bc45990c689fb11fc9354411a5ce37cc1808faf0a7206e4973840905fa142c2ef828f08162de41ed440985fa177c973828f25ba0fbc1f68df3081248841808f591f5e130429c92bb210620f2204c2fd07da177c147840907190bf696e85df25ce0a3c27e848108fe316c2088e2f0a7213046f5830705a60e2c17e8011257620f40fd8173036d20f675c81c51dae0b240ee4411851e177c97384fd0a46120423f8c5b0822130418392dd05a63c7c90680170a6a20f40dc81752576353c75c483da5ce13f423f85df051e148c2408c5b1e3e1044260920d002e0c1c96e91d7257606d416481fb1d7113f697385df09fa0e6c45845b798ce3ed22dac8730b0e215a27ec38b0bbd102e22b845d24e20bfc22e845724e20f1418a926d1166488217fd1fd11660e22147d2e70bbe378478c91fd22f60bfc147838b18b6441c8c5918d186a356c0dc428f85fe177c6f092e723fa45ec285840b08ce30d4147440b862a0c848fe845b24d2411c180428fa5ce37842ef82d3215e47f417f83152492005c78c81b91d8207ec0df826504da0b2c96e850b1e5a0f3477484670a3e11bc23f864f025a0c042e585b50fc64404426887110de219c2db87b7107a0a3c27e42ff9bc24b9c2ef82d3215e47f478c92dd0a5614b4025853d0a7202e4977850b06423cb4621801705fe0bf40dc838d1d8207ec7af81bf1dc20b2c13292bb0be63d9425985b508154bbe78a9107004a06e2857ce15003600441908e2e9bc742bc1d0801b1c5e0e346578de306054bb60258c42962b2f1c32a8bc8818b0b6c5148bbd162a14f465d892925d603144dc80b10f754bae70a92e98036310a58ac2db178e2c545e252e785aa29f2972c2d505ae2d7a971c019188523f606788fca5c3161c3fa47f79ad235ac1c547f18fee1fc2209c017090211fc20947b9800a0c123d8c7b90f614b7e29e85a71f6a13cc2748d828c83006c29e84371b12212c320877c909710cc68c4801809600422acc80110d221342ac880c9003212c40085551015212e2ad855710951fe631d92a50c691ee63db85b10f711fde3fb85b10ff13e8e1a2877d060200147d152dd80e6177a96dc2d917594a6e1a280251ab63ebc2958fa387da355a2dbc85b107a16dc437440b90b620f406b87e280e7102c0398fa3253616b422e8461097e35fe6ca92a51afd16d616d80c725b20b6c5df8a27136e249c05885b4a5b32f1c2ff8bc4a28b47f40148cad079a02e48a291fb0a061314717852b1ab6371a019c03312514b5e11680d510794a6e16d8aa088b7118c22d528f8a8e0d2429c88769b2747f424185250a063a622dac7b10b6a16c43d58d930f713e8e16d82d51f4616b49474fa3881612c47d1863505b618ec95e82d5251f41341cf8b709f4712c4279838c8817102c6f085ad1f4612b418d863509e639e27d1cde10b5a102c0398d951bc212fc18d4f1f86123b2c3be4e8786aa1492205c2db05ae102c5c74deb800e012c3be440b9bd6143474380070096102c23584810efa3c7c7d18e269d0f0b5c16c8e9b170d1ace9388433251e) (ReplayFast.packedGroup 6 0xbf41c6418183be00fc0d2855f0b1a00140c085490b0d16362af81df034a13e401f858d0b6206042a48e9c8b6313e401f855f0b1a13f417a80272411163618285390b0f3cc41c5455f83be0694805831a89fb0c2429c8e9c834b13e401f856d1be608240ef859d0a720694182801b107913e6972803f19623d540ef8ec105aa2cd40f18a0489bf012c2af44dd8a3a32e2263c5190a3610fa253c03f071235e4657838a891f001c025830488e300fc73c446fa4120c121c4c4ab218e0e2222accbb0a56382a206c03f07150fae2a585ab250e17c4005922c87cf35e41a282ff233618742a592550b56098c18485fb086648b48d7800b250d0be63e082f9032623d21cec03f05fe08dc22e846109fa149496f874c870f10cc9368729252e33ac19242ff885e0d1c6f58301060600148424237a3fa0bfc45983cb246d024616c8091046e21f21b0c5411c090bee2a08e2a854b10346f5429f8b56152c1f68d59082a012c177928c84d30b6454d8835046f2a6c54a85ff153106f611e881c826b13b4909412b9b0247b207ac53101ce186c16582691e71039e298926505f6171a01fc03f0bbd024e21b86170ab22eb2047c0171c6902360148326807f039c07a803f05aa04d409581c51b4e023441187eb0f52023c4e8408d81ea00fc073813502560b540e28da701261ebc3f7808d13a1024e07a829f0ad20e3c07381c91dae0a1479181c52512050a048c09301221e920a1c58d0b1621b209ac0e701ea00fc16a82d7025602b40148a748257039c07a81c91d2e316a073c3e706c203d4073829f0ad200fc16a8c5b096a41bc095852307ea0fdc1fc839d064a0c9c94c8547005206f4336861b0ab2241c501899301620e1a095c29f01ce03d462d84b51dde0d841c788b3025608dc014852b0a62151c1938c63091a371c07a829f0ad200fc16a8e051e5622940dc85c7101e201c40685b114fd04ae14f80e701ea0b5401f812b064a0c9c94c85310a8e19b400581bd0b3635f42ac8a7a825703d40738eef05aa0a7c62d84b5071e050c459846f0ad241bc273836103be00fc8fc8ca1091a3d2c2cd845504e6071c3d081f9025622940dc81f10f4e202c3e78807101220143f482a507d6137c047813488ab0b5422a866b1669115616a82330bea2a044238a8286c303d4073836107ce113e012832687cf00fc972436181ea0a7c01f82d505ae0fd45af834f11690a7e01f92c6837b07ec0de40ab8a1241d201fc0f501ce0b6c1d0839b007e31542cd80ab05de0c94193854b004a00a462d80c705fa0d8493891af0a1212ec1c383e710da0a7c20743e785b628a41f38b1510b10f9e2c3808f0ff50e1e3d787b50b0e1eea1b0c32518b60bf42a58c550a3610e4244929f10ce0c9c0148025064a152c16d8c550b363bbc42285591e12073c0de92d90fc50bf621788b2826332b42848130853f214c3fa808f0f6904c61f38c0881a73a0c327829f0f0d02ae01f80e701ea04c41a580d30a3613e41cd82db18aa166c1d08c5b0156141c28484bb1e563a347b882fd06c20e1c2e98a2908aa113c24787ae889f0b6c16b84a710a6213c1f584dd08e2113a1c3c2db070e103a253c08f25c111563d98851011e1fca1c3c455070e214a22ac455091f161c3da4455811e0e1c3fa440f945e1954516438785b62f1c2c388510bb217544218df710a90bf616d88590ff61eec14cc08f145104c619283270a56392a069d2711d8a0c94193852b000a3e4a055c4b51d8a0c946f58d24807f0e7c1cd83a101ea37841c785690262049c62d8f2b096a22cc217803f04e6071c20780ab1e5a1f9c3e5885f091e035c1838387108102ae16b80ab0fca188c5cf40ab85ae21a405586231dd608ac42e826701a61f22055c2d710d2188c42e80d7107d00fe2178569071e00fc40d87d1102e489c77580d7102900fe2178c5b096a15a41c7840f05fa070414a8285058e0b24158822b03ba0c1c7448ee7007e02ac14c42fd85fa1f62207c53d1ef6169c2e78387a5763eca17ec84901ae20b4775822b04ce034c3e142fb853e193a14cc2fb11621ec43f8808f0b6504c60e580f51bc215a41c783a105ae3c240e39227052e3bac4d182d715ae2c4408b821d0fa903d643183a10b6a0f3c28985110a3613e428c87ad070e039c16d82d7081e41dc093864b133e283c56981170f9a1f9c3ef87e1026203d43ec82fd0c3e229c14c865108aa174c26385d90b8216fc3eb87d50fba37dc13180d506b603ac3de445585b60b5c22a42fd822e1f343f080f50fb21f9c16d82d7172a195417e84a68c97039c1c387ad0b6a146443183a1081e144c83b8127079e144428d82d710de3b64943864b15ae0b5c4d188b1022e129c3f388730fbd103e3d682db05ae103c5c7445588aa1e7432b48a7822e1f7c3f38635094e16a42d28873898e176468987d6881f218c1d085b5079e144c28885190f5a0e1c0738321024e21bc453840f1b2a192c43982d71162268c56b84a7822e0b6416d87cd0fce1f843f28131094d22c616b8a12914f049c8f684150b560b5c547887385ae2b5c16b895b229e2a42437c4370b4e1052435c41d082e169c222420b9b7a082c45345b58b6a218e3d692e48b6b1eb41c380e705b60b5c1d0839f24e22e3c2da842f2402123c20b91ed082a033c2d5886290d326a408b8adc90c7049c16b865b10d2))) (q (q (ReplayFast.packedGroup 6 0x1efc0938031006e1ea43b2881e824f1954496407382020b4c2a58073024e069437681b5048642bc2f4810100be00fc1c58d3b23fa0002121c127034a06d408086ed00be00fc1248d8b04860ad41c581f123fa00040e880828493040402f80050036035c6a480010659090e09380610f5206943fe81b502021bb416d805f007e362c0fa80350062207c3df8347236d07d647f8927031e23da0dac24b02010696080803f051e0692093c101007e0274147825f2052081c22a8df303690276080803f01d6009404e812723fa031a04ec09d0715049e08080eb00c21ff4717802506ce018441382d3020242bc41282d505ae0c6440f8473067d03ae08092eb0202035c9148cd719d23a1206bc3c51aad01ce2a581010056096c9758241048600cc02f803f07160e3465b8ec103ca47f48f983cb1da6320425291a702e241d491492930a4a3e1c3768287208e187443380eb0ab20c5409380d700e6155c43640d78ffe201c06b87ce824f216c96b87c680e709642ab87f50f6a21843e281f5006232a2019c03f071600cc01f805f00e6001418c8303258d01ce1e2803300e6017c01f8101195611546a492eb000238b41a38e1e8203017c9634033807e01cc16d82d500be0e2c1c69047078a0f2c8468249091200cc1a6859b14f238b402f803f034a1564433403380e600fc1c583cb078a09247168033071a41f402f8005004a02749638cb723de088c4228866806700fc1c6838b211a122c24483cb078a0924823907d00e6017c030881f10521efc0198127000a00948cb81010391049e02f8073007e41f41c59047078a0f2c0308249103e0e3484684891052122c3df803325d60d348d682691f8d00ce03082db024e009406380330f51049e03082db069a46b413489b715c2049c3e9426980c215542ad88270aca1ff202fc03f1cf2103402f83af007e38c410482d500c22e04565838d1f4e124c5bf91ff0c5d08de16681f0846316ac91f84b50835088e00d8e8e83bb124c316405f807e0e34255838b05aa0b5c02f8b5f030314f421b8d79195e0c02043c3f1234e102202fc03f071a12ac718838b05ae06040e281c725ca421c0438f2915ae268c02f87a2810f006c043418188e200fc71882d703964b9465b8b1117362e7c56b8223190e1aec36d809184ee084a030c03f05ae077c27c8091046e09a416c8181003608c45888b9b1346088c0e28e851c6204940ee87ab0faa01844174181812208dc16c847104d2060427c803f05ae36245888b9b044608b441d858b0b1220c48d0884084630b6411b84f9007e14f421b84a70601077614d8231059e077216cc091063509a604882d905ae09a45c342f787de321217ac3c7184109a627c824b807e32da11bc0911bc108166f98cab248649ec0a1c48706d1024e6838ca2812313e40c082051f0e00fc16c83d3046e0bfc17a8091060a0c0492a8092812308dc04885ad0b5600fc27c82f5030208147c381df07a60e1c1a2839d07ce35e4805824b04d23c8432e4091807e13e417a8237030208147c381df07a60e1c1a2839d07ce35e417f900b05b235dc17b84330a4a050c20e83eb0016033c12582690a2214540568ed7234608bc3b28091143d050e17a803f09f208dc17f81811a9a46bc0a188590b12214a17ac03f09f208141e98237070e0bfc0c08f870a5a012c2a0853d25b60fec1a282f524de10646cb846120da466c17c43fb840a077c27c81811f0e0f4c01f823705fe4b6c29e804b0a5a14ac2ac86170c3a11846ac82630bf63f040e4438785fe005c65d8d9d0696009402291f10a5a012c1f9838706050f4e27c803f041208da18bc9f7119a06445134237840a077c805803f05b648cc7aa8a2903c62d2a102d2d3040a00a416c8237062e2d0211bc28f09f200fc0d2420985fe08da0d2c455034a32dc1c691ef0371081601f84f9051e11546a481b9196e13e401f828f08aa35240dc8df3068a1504102820702a63be48e3420585a600fc27c828f08aa069400881df040a160c16c8209062f078c4ea420985b2299a102c4f9007e0a3c22a8d4903720b6453381e309f200fc6f9831705b208147ab8a1e840b00fc27c8cab05b20b6c2198ba6834b001400e8d490371060627c803f03020694147856d1be6081422a81b90a721ee46a4420589f200fc0d2856d1be606040ef82d905ae081459b81e3141a08241f883ff0152001401083050a7206e2104d17b0349081601f84f9034a15b410482db05ae16741c5838d0a720fc418082fd150d06960c084f9007e0694002801b002e007473f820507f60bdc27e83d3081a161c1c4855f195e12d46ba458785b60b5c4888b0f16720b5c16d899f03be00fc0c6838d10061e9c76b80611eca1f3a2afc181034a001427c8017003639fc27e820507f60f4c01f83890a4a0d5c74e43d383be0b6416b8b3703c6283405483d3014913f627c84fd040b069400284f9007e08142ef838b07e2157c195859b0a720c048c6838c8abf151c2cd420589f2069400b801b1cfe00140c081df05b20b5c1028b3703c6283405480a507e20f4e28983d2840b08146b4840c840b13e401f82050a720c040d28007059e16646f08437086610bc17e85252326486c30c8876840b00fc2c341a589f200fc0d283050a7216741028e38834b13e40d284fd86923a720d2c31b007e13e427e83fb1bc2) (ReplayFast.packedGroup 6 0x16262d887b90b111f1e19c8f0e8dc70a2437147b38afe1eca3e2cadf0f7a2af23e1c391065e123a3e0c18d1ba51efe0f18cdc8f7b15fc3ddc59d043a409c2d847b98db63e523d4d1950f5249d23dbc57f081316645f084088f6b01444b547b3876e1d723d8c2dd188d0f9e29c85a307cd1ebe67b85f28f0b1b2c38c87848f5b07a40d047ab805613e46ae8d5507e245821f3c60b07cd1ea6223849318010a7e0159245053d1e9e6ef92728f4b30e42d847a3843e1e8623190588f3b450c10e90628f170e5c6cc4789839616323c3c4630db91d9610e874e8ebb2fcc6c38e928e9f16c42d986db0d7e37523a6c5b30d7e16c436d906085f3087417c474780aa018239accc50b311bbe1ec86ef25351cce7dd85c68e53005c02582dd1c0d1abe35786bf0b65141e5f48598865716ac28f851b099a22a217bc28708c216ac6ac8419085e141c6fa429f850e11842d5888506563edc19680331b020a7c86382f68a0f141c01947218a421332385c1cb0be515ae231856a8df300a41a946c38a720b7466746b7893e160429487251ef9095602a82548d6330e42da46ad9fca43321eec4610b56356467583dd0831137623186c887bb3f346fa802509b9000600083dc8d4b00048504699800238ea33ec00117f519d600090ba8ce7000486b467180021ada334c0011a69199600090d88cbf00047bc465d8002310232dc0010d85195e0008d268c4f0004313464b80021cd2317c0010d31188e0008e6e8c3700048154617800231a22f0c0010bc117fe00086b08bfb000487d45f7800244e22f9c00117f117c60008fe88bdf00047de45e9800239122efc0010f11176600086688bab000433245c1800230122dac001189116ce000874e8b63000460d459d800219f22cdc00117c914a600085288b33000438540038002000a2c6c00119fd1626000873281f3000407c4587800230422b6c001181d15960008c2c8abf15fc2adc001217d15661718cce866711f41994555886e1de426883010a061d7228ac3490a72467c21b88191aaa1e2c18044fd847a064418b44f99f0e329c61a8d8489d310dc8ca927525be4972253c017004a382c1a58dfd0651129600091d28933087c2214287850e0a3a248c427081d11c619a8f0e88cb0ebc7274463800219ca22dc0011829106e1cb8c071bb2398206bc02901ae0caa207ce590ce244541bd8ea6881b00042268d508813000411e816f03be224461643ff831a0c5a1fdcdb51be50fae015801087cf15342f985f7255641bc0c290d108ca116a1e9c44d16650e768758ff486e7005c2a5834b004a0dca1c3c54b000e002c1b9c32b256a118c6a143678d721aec5f086db21c605aa1a6ce1b0d76077c36d91d0867f00742a08ef5003a15041b991e11b650c8e000823d1a4e19cc10b86c91aa6327a18dc2df1c0d0b4e2fe82d28633061c01d43178002337a18ac5ab0a7632f2181c0010df2434a17fc54d0db10be60008d3085b721bc2688d792256141c66a42d98b4e0b8c6b042d7800238fa16ad13f21290b4e5f48be106223dcc0b642b5800248d214dc48310ed0a3e8cf886f1af22214927832c850f118422e84570a7a10dc96f8fa30a4909b6000849884d70b8c64b4269a00e2f9c72b40d781ae0ca2130c4e90999097e29f8e0484b314dc8d9424b895a10d2124c3591d0d091e1c68fb12215090e2458487008506f62d683ad075610dc21791831b2906d61f68d40834b0ce419e898e82e308f454d41278a063272089c18d11c10406000874681d73d9c08940d788ae44a2063c5110cb5031620f8376813b16ac20d9191250d01ce06790031b1a370428f851b04d6122c5f190711819018e19c8c4b1cad0186000867480bf015c8f1403f9c6637fa019c5f11c1217ea000c0010bbd00c61518f410719000602f82d705b62e3c01f8f55007e04048fe80d70002031c0658207013a4bac295920b0e91000601f838b01ae01cc018803f020247f401982db00be0f2c030800500560c641918d8b0b3637cc1828303037200042969047215246142448559144e2d240de8bc080c3018406b8031007e040401982db00be352407580630a9e37bc64c8e2d0d4a0d1c0da81bf04da17d458a80c481d700c47208063836a04040308d4901ae47f402f92eb0001018606b8031007e04048fe82db00be0184169828f215e0c547a98e4100023e1c94791a71b72124441087a910ea204c03188be81af040401f80171b3a009422a91f1051e03ac376407385b6017c0198bc8806300fc08080730066017c01886ac80e7005c65d802525d900c603981010066017c0d2802b0a9e035c975865f018e00c40b891bb048e37c47c3824322ae049a121c2db04861eec32a8bc6848f05c48dd854f0056197c16d8e2d1dde35741a38ea31bee049c12187b30f6e1ed43dd87a70aae17545e0412785b6049c493881110da155c438424385b6091c0588a27081e090c4f8424785b626f44db897b0caa090e0c98810806304040d2854f0056035c97580c700e600cc32f82db00be018479f803110561ea47168d5d104a103c09380b10e4226f42ea8828834b040401f8cb700e6069415a81f1059e091a0d2c10100be018416d8031048614ac2a38fd923fa06e406387fd0f520c5c0fa80b1130e06444db403180e6040401982db00be0184169828f215e17bc13087fd1056)) (q (ReplayFast.packedGroup 6 0x194071c0e3140902a60fe81c480930d3c2918547053636c2021c14302d605940218049017200a47aa83cd195a088c2a384930fde22943fe83f507f20c9c05481df088e19e23fec223215a0eb47aa47ef82860124111804302d601943f740498ffa050c3f88e1f24e2010c0248909031a1f5450247fd8092050c021816b0ffa200c7c087489007014c3e787d7125d1ff63f387f58fea27423f3c5230a3e1f9c94747f580a6151c291851f0fae1f540c388d51cf61f9e6c988568093010c024816a8fb3013c4a647498cea46d481b88ce85e30b8402987cf236a000c6b882f11e76404c63e87e317a90bc62a590370fc624ca024d119118a24f41c99036808b4464462818d0fcd010e0a187f101da00940218f55079a42b402290f30a4901167aa8223215a3ff2021c1430fe205ac0218e1f24e21d24024804501c71f3c5bb40498e920b842a38d63140a014c6d884470b6a30e46b28b7c808705ac0a181650e920094291834f1d16012402180170a463a2c178804592861f64501404380860114071924b036d0bc63e787d5030e1bb453d4049869e0b842a38d631b62491c22384850092061c3ea82f1140d1f5602987d48e931d243fe8e1f07221fd421388e705da013c380901112951ff6726877f084e239c02789510fb6252a3bfc0530fd91d2617085471ac636c47ae8447078a3a2c3a48e1f07221fd420090430efd1fd621387668e930d446d884850092061c3a487e7880208748218b2c8e93014c10e867280e30f347aa80290a36019452e807121691aee1e6851b181a1f92111ccad09760f347aa8029228a3b141934143828605ac0768749101e1aec3f3804b04461ff45cb47e78fea404c3f346bb8286203c3a4816b1022012c4028b5f1966472c5cb818f1006087c0a586b90d762f8436d8c1304e607240ef8e57122920463a4814305c2404c63e8803172e063c15d8b9c901f1d243f5480d843e1292404c01b074248248a64803934a1f645cc4223874238bc651838d0137026c1114749828605ac3a4880f101a202400d83a10a72200a407c80d10162022406c2e11ac62e6a405c01b074238bc1c685391fad20267288b5e8e930b840a18d6302d61d242d48f8b16be39445cd474982d620243a44807a39609242474803a4c2201a0a1c1431006202602789a29007200c0b585450e91201e1c6904d060a12ec1ab85248d631ac42024805884e08748bb8f8f172d200e33a8b968fff013c02989448e9346d48358b9c8287050c0b54445888a1d223f9c01b08891d26295874900360e849038e2e888b14ac3a48c3f1c5e3fc461e41438fe614ac2228b970fea050c3fecb5f0ff7404482047f585c23e340328ef716bd1fce22287eb972e1f3c50947dd80a61f8a222c545088a1f743f3c915031a194e3298b9c8fbb0b847c68e6900ca2d7a222c9d300a61f8c547416b82d611143f385470a961f743f547ef803e30223f5c7ef0fd51fc61e592a08fdf063c3298bc68fd726dc5e087e9809e1f8a3eec5470a56152c7ec90a30fd23d543ee47e987221fac5de8b71031e1fa4329892c8fd7146c07687e51a062dbc3e78a01079a30323f4cefb0dfe42c20a1c749187e006c7f8814284db014c13647e7888a2e3a3f1c46320d511160b584451cf214c42a584990fbe12fc62d8fb1063e10543f0d04703791f7e25f90a31fc20e3428d82b2893314c425f849918b63ec418f83cb221d126622b90ec888b12fc222864709320e341c883a30fc2316c323853102ca15444548e9905ea1f7a3f0c4bf088a191c24c838d07460e447d88c5b0a62184c3f0901a8c2714c429584310c2610542e39265195e192411482cf04ca3dda3f0c3cf0a161f7e20a841f14ea284c3b3c0532229191e920886e8933111425f81651cf23ec424c85510a6222a41d685190c8e443c2f5863489333ec42988545048e0eb431d86350a32444a222c4bf0a62059424c84451d363f841c680070016316c1d08b130a2229d42a887670fbd111625f85311d3639e47d88445073e06f46f591810829111674d8b130016001c24c8165088a15423efc5eb0829111625f8c5b1cf214c42228a750ece10542f582470c691d9e1c8841f208e32540da848b0ece061c0c7818d008e244a222c45f088a105224cc4bf0a62151424c8fe1071a316c28882b38cc60b141598c60893312fc29884991d36001c73c8c5b1f623e441cf8c851b2912662a284bf09320e3462d8fb1079e137428f83ac89bb06d4235812a893312fc62d8fb107b6146c222850b025505b626e816c82d71f7c3e6816b171e03b406880b905c2404c6b187e30fca1f845158a2d093223323f2c02520451f8e3f18a2b145a252410f823d009e129469c88cd0dba491c34e8a01208630a23f1c0530fae118c364911b125a26f45e5924716ea17c621685f082d71f343ef8b8f017205ac83f89db0fc3014c3eb88da82d702e4514816b12c6188c35e86c9207a24a20b5c1e300a614e429685531b620d447ae83c51d16118c36486dd02d6061c02484851c3e493c123863b04e6304c87c47d198e63b642d684bf1ab211743e847df8f9a2e3c05c87dd8fa628a23ecc04f0ce91f5e0c687d589ba38423e9c0530cea2a7a3e8cd7f09de18ec95e86348f9f014c33a47cd9c4e1f2e0258e9a8f932b1c2a78abe8ebf14c461c875e8f7316c436d821d23a1) (ReplayFast.packedGroup 6 0x38621cec0530739010e22a8a2908aa010c016807d171e1f4c16e8539248e151c494818d08c61b246328dd3178d1156016845500fa46d482f8a1e88ab010c016807d00061c6c22a8499113612762ff8bac8933491c244c0030e36226c3eb891e88ab00b403e839d80061c6c44d8b8683eb05940c681f486ff17fc88d8bb08533077c7cb416b865e00e207dcba10f82245a021c02d00862dc403e85b518722d7c5b384a101f619d45bb40fb80d203ec10f8b7c81f7101c2238db10a1901a616f92768087010c1ce89b9005a01f40168455072e000c38d85b50d561754344816b06fe045c034829901f505ae0168455072e445433385d50d12118c35e849d092e045c03483e908ee087428b85d102d5115616f8675177a17c42a38d6317510e76016807d0b6a30e42ea869708c61b741a0c42704e308747d4416b894a33041a04043805a010c5ff8b8e80fb015c029894680871ffc2da8c391efa2e3a016c271008600b41da807c819716b425f80ca81e3142c18f83da80fb3a6c03e40939e9e175203ec043005a2c8a021c09300fa03c40498e9b0096389c25f8c5b079e32b47d88e790b5a010c0168165073a05ac2a88baf026a2284938416b82d63a6a1cec09301e212fc65680431d3600b40b58a4721ce1a820b5c04b05c2059466792a721dd03c6021802d15c501f6262907d20ca01f415e40938126115474d80431cf20e840168baf005a1154049824902d63a6c02184bf1cf2316c1d783911bf61a8404984551d36012c7138e7907460e4406784bf0b5a010c170816501e2333c74c92a7082a107c53742499d36012c71385ad041a12643ef416b81263a6c02180cf148d024e016804308aa05940498ae28197316c1c6816b073e37ac6578414805b0e74016907d20ca1314065807d85062fc472e80a300fa043a065c165012741f41d184c505062fc47c48e8103e1020e83e8d9100fa3972016c271157a0e742008489012609c41ce848901960594185801b1c5e0e841c6824908f600b424983af188a020a124c01b0bf24532041c4010616378c405801b088a32cc1d0838d097638bc8268249229a14b40418a4c8197100404983a1071a006c2228cb30926202c0658ad515b2063c86a434386861c3c35a439d857a09c455e82bd04e2184c2f686390b523e2c10e839d15cd18e64be8aec8c2709c422a85ed04462b5a2f6c2bd091116fe10e839c891309c422cd0e91595115615e845504e225c222ac2bd04e2011402689ec857b13141418bf11cba3c7490882bd0c710c4e3f3807085670acc6ca42f1884e0874649429b8a9602e2094ce712041032e1d0801b05c242bc8fe812908aa0b3406590788253428c70a884d025101c63f8807084e3010c52d420d8a96404a105c1911d2906e693980e38e4a1b2c2268312817b0cdc2bb40878a8e02e2038d2711c3d010e0b280ed00860c2c1788071010e148c07184bf0b5a3a6c73c86d9000e002c078820b0aa2116445484151fc2122424586330bda19640dc82711d8e0b447d080bd03a20832078c4bf18b616b4291851f0c2616fc3798fe081c70bc403880f1008603b40498b7101c60a6c49446338176090a2dfc4bf18b6146c291851f0a8a184c3318fe085370b8435d4087810e0e2c62d84bb2035021e1e782f520364132038c2f100860a6c74d800b000e12fc7d88c5b1cf22bd4043807113a20c2c0b290df01c6233c1ed851b023a4014054c075015101c674d8af500a61f3c0388a7a810f12fc73c83a31f12316c1d783911d36012c7d88af50b5a3b1c18582e1199e3f541ed82730a36142c288812b1fc218d420f85bf010e1ebc4e880e305da37e4380832f0d7e1b7c2bc8c1d0c66234a3d7ce9b00960b8466780530fba01c4540429b81e20bc4021830b0f5e1f9451390df053628023f2c7af05e23b1c078816501da014c3e7821d094a17cc49381cb00264b2a3d7c0f113b60b8402987dd057619e65518cbf154918ce0c381b30292072c78543678d9640da041c38d09760f6c29183f30066020c791863303a230da07bc9dd197e277a078c04305e203c487480ed0802024c0b282e101ee19e410e86bb114a0d9c7fa46bb81a23e3233cc0ed0802024c1708553043a2dfc6678cbf1f321a7439291b508022aac23c809a81e30bc42008043061603c414dc01b0742437471740f180860b8407b90e901e22814862829a81e343f4504821d197e3e640788a06813742dc723409380360e847178fed071a026c049450d894a2422178c2f112c503de07b87e2873b063c1ce40f7a14e113411e906b0dbe085439280f688870874202c23d0cad0d3e029804483fb41ac365872503f90bc602780448577118c36e821f0f5e304a14dd0b114f508be3118f9883fb45e469b8db282d70e6c27684bf0379050e2868d9481c70cdc2bb903680e312fc2d68e7918b60e441d791151b9a2fca024c04f00a6252a022c4631f31010e0b280ed02d6050c02190a3008a02e401483cd195a1fcc35d8547092601c445289090a9640dc3928407080a2dfc223841f08860aec193821716fa1234932404581da050c02190a31d8e012409481fd008a038a094c5230a3e006c1d08129045d07f60b580450092050c17887fb1461011602480430286428c40587f50092050c2a382e11ac601140b540498086050c851816b004a1f9483f92eb0092))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7429c83c105a6333c51c42d38a723fac1bc844d047a15942cc85b10e6a09cc3af82d286f30dec1bc8c4487830a0c5f88e5d199e077c0e58a23047a11340b78cdb0d8e28843af8c7c85570aac01680430f8a387404b8a30855700b421e809700861f1431c80c50a8e14e416e8c6513bd03163618a16812f115401680430f8a0aac04b850d00aa05947f2871b0b2a031204bc455087a0b9401680430f8a0f0402a83b921ee316468a84730d92112c2ec869317e238740ef8096878300b402187c505560d0e70e8a94855700b402187c5087a1154099853905ba18e41558d15088e372c6678aa4855714e416e802d00861f140b28ccf05562eaa099c55305ca0f0423b8055077243dc62c8d150bb21b24224844b0d263f2c04bcb0d02de025c04a823902660fa41a144778a720b741f0cccf15350f0630f844d1a2a135436587251b66376c8bc840707c20f0423b84d309511356364855888ab135422a437f8a72015416e802d00861f1462c86c90ab2165c923854705760dfc6328c7d1275165e02a80030e3614e416e837f199e246436683910c25115621e802d00861f142fd804d0cfa174435d84550b2d1aee17282dd005a152c5f88e1d18ca077c4d6878120fe087c70d891c88ab08f45f88e5d1c3a077c0e589ad02de11543608d7b123919f601680430f8a19f421e46b5847a22742ac467d8a720b7401686390bfe151c6328a9a8c73156436386db043a36fa2fdc21d07c9174670e8b848b2f38745d8458f88c61b241f2821f0a720b746678559171649dc5dc4559847a402221ec559087a281401680430f8a12442bdc09f1451156621e802d00861f1430f89ff013e062c50d443d805a10f45b3851798b23e62286ce1d013e2e9221ec43d09ab00b402187c51cba072c02a821d0be5130e14481cd0dce09e221ec02d00861f1404f8ba7043a39740e5814d0d7a1c940b28f7d092603120c5c21d084e0bac35e86dd1fea05340c5818908790bae37f872505d510f6108821304721b8a175cf7d08060bb417584fb09aa11cc1f184a887cb1c2c72e437f9cba072c33e42ab89860312070ced101d503161418bf119fa397204fc09f1b95010e0168043018a0aac1bf805701c219d44ec42ab8086031401682ab13aa015c9648a11043a10141f28a328557038415543e580964562070c7cf01c10dfe4ea800b000e014c2e08695087a1f541e181e3030e408437d80948557012c007805308c61b241bf8e550a19038630f80e0818b1ce406240e180ae170434a80030e3631643b086c903c60ef42bf87d52236184c04b858f0b260aac1f2879f0af6165a062c02d00860314025800f01c2333c2e840e18096156428b40c5808600b406280e1069e28a42fcc0570347000c38d83b710fd03861a7929d1436012c007821d01c2333c51140e1834636fa062c043005a17e431c85fb00ae012c00780c5031a118c36480e11e0e374c6678a0881c3015c23186c90096374c0708a16818b17ec00780c51e0e280446384a11b62111c2039277259a1c9a062ca0f119203144fe4639808600b42fc80570fae010c01685f90bf6015c025800f0c723c1c2a386b51b620aec63e890a8d6b111c3b48a788c73015c001871b18b2226c31c46598576245a31cc6dd0d92012c0078ccf11be2e4a309c3bd0afe322a062c0c506b517ee0328d03171d17e600580070bf217ec4ff8353141917ee02987d70bf217ea2ffcccf171517ee029800b000e118c00185d50dba1c9c34b8a7706a62e0c487835b083e09c22fcc065174d17c619b800321261c042f6c4471b9e41422e8cce1144516a602b87b280871ce4021459193b2277c69589dc8087010c0168a1e887b1f5c2ff891c8087010c029843c893b16b469d443d8fae23721c2cc4d0dbe237a021c53700a6010c21e849d00a616442d485ef0e360e143f584931ab116a602985ff1559165624983848b2317645f0911a887b014c24e85ad0b2210f454545918b5a014c2ec8be10d2616d436d85ef0e36078c88d826d1b1e2a3c6098259156d10f6923843c8a6f00b454b451780a6110a286c5ff1709110e2218a9a893b0ee42bf875c887b00946ac84611c9a10f420c44998afe1712244cb5b1322115448141f5804a0d442a38d08808707d40218a2886831e142944043808600b40fa834122da17645f0861f2236345487b84730bb21a4c7f287630e360ee40f1857f0d5a0e1404b859307c6125c3cc4341868245b42da85d90db62f8446f8bab0b520aec5d4853709110e762a28f6c83eb010c0fa802d0662287a0fac0431d861c6c0fa889b005a0d06029849c83eb00b40218ec30e36226c02985b50d363b0c39390c50dba0e740fa85a91f160aec1a08b6883eb014c0fa82bb17710e762d28537073a12262a290c50ec2014c2ec83c303c609b45f988ad0466111c2ca85910bf50e76761870d0786376c54d41f5a18a1b2488d4043805a010c1ce916d03ea283c2448675144d122616f916d24ee1154515880d119907d6016839d22da010c24c802d091231643e786bd171a11540fa8ff4893345b424c8b8f08aa0b7c93b8c59206e0aec495449997060b7c93b82bb1751122633a8ba4873b010c016839d0912287c24c845500ae1d2224cc0570cea2842244c39d005a275402b8a1305be49dc15d8a36873b010c016839d00a600b4244845585be) (ReplayFast.packedGroup 6 0x153c21786bb07d6457417c8a54885f12bc21784bf0c3a012c62d8fb91cf2389c07887e123d9187674d842e8b7b12fc2d682df0a9e00ac7fc909100963f3c63987f90b7a1f42217c5ad085e18740258ff8895f0924257861d8d7612e652a804314cd12be257804b0a9e397a257c249085f1aec1f58a55012e299a1f5c2df07d5081e06482cf040e36ec37b42f784422bfa162c1451d7e0b148df428f8b56152c16f9245051e11fc17b428f8a96118414792450b56033c6ac8419097210bc2578033068a4a643309103058e1872366c3171b6e0b5a27ec4fd139d05a611e81688d8f0d4c8cf84d48d8709dc2b246c18e32417a35dc88f13b513f64ef89d909fa231235ac1612392058a359c581170119fe2028dd3042e19fa32ec1e304d113c68af852889ab135427c865d18aa0fc427843dd9dae33e217bc2f707b919f61cb86ea88bb16ac8488534818700ac2a782df110a382c2538017069611740258e9f200a330c1ec80c3200105ae8dd83fb030e05aa33cc2df113119d634485d48c5310bc35944d789ae18a226ac40b09a90e1e02583868aab14f42aa40319d0600c2073c52b01cd197629188568c7310dc96f46338a96227a30cc04b2519184e44583b4853f153c14f44f98a8e13e22ffc39b1fdd104e291841281a713cc069432189820c822fdd17d14f9121e2438c528bdb146c91545d1859a48522e6c5031cb516fe719871e8b53012c7e845978b56494a222c01b08890e261cf83888b2b014449f425b8a96096a2c7c5811ff500260048f00863b0c74718457b80964792280c53b0a01010e0a380428ab314e47f14333872e1972129c2530665154e31685b486ef09cc1bb81c48a6f08743d0450d80aa0aea26ad2450a8e135427c845d0a19135629c8547233e1352286c50d000a3d846aa450d869214e48ec8d8a89e3151c27c928f1ad20b3c30c41818056153c0c044ef8f462ae221ac0cf086912be29280cf095e105c2789238886b12bc21a44d59a92355421b845d1f460f62232c4651eb906066ae8d5508ba076c77283d907e2060427c44d38086295a169c43905a640121cec00b000e0e72256c04314b512a630785cc813f033c04f40438f7a010a1a6c18d043a0d347fa4043805a010c252c5bf175912763c987c4892f0874213874488ef01447f5427184e20baa22ac0130176039221ec44d0f4d0f8e02b8fe50e1a15fc1db86ad1a963a4c81083e309f6125c239873a80871ef4021439d8c66400a07dc0030e1a1c6c1db84690f861d02021c0430096003c0168ccf01f50b4e05f83aa81af0afc31b404385a614e416e8ccf01ae39745f8802d0086072c0ef87bd07390f8611e8966873b3a9421e42d38086035c3de8bf103be027c01682d31236087470d42d39cba072c5f881df01da00b430f82d31d4a240a169c42703170bac7cc404381ae010c01687bd03150aae968814c8317027c30f8ba704b203b40c58a7682670e743bd8fc281f733845db40e19eba4a4405180e081af00b43e2804301ae096407d849d026616a416942a1831a05c415041338266015c155437f8afe0b5a155c4630d921b7446f9037055504ce29c82dd0bfe488c48740fb8086035c12c80fb005a1f1429c82dd199e04cc02b84630dba1b2446f821d094a24b2099cbab2446246a06bc02d0f8a035c1bf81330b5229da099c37f01ae00b43e280430b5216b409983e1123d04ce81b81330dfe17b221ecce112450f861718f8d07c20fa602789ae87c30b8c15d8ce10aa63cec1f0437f805a03ec06b8ba7005a0cc619887c486ef072c7ba40d7805a1f1439c80d7005a03ec0218b8705be00a400882df24ee2e9c92a837e81af03ec021802d06ee2d8c5ad85471eba0d446d883c901ad0dde02180fb005a1f145c382df0a8e3d741a88db1252249dc1e4822d024a035c4d58ba9088207d610f8c2281af16b406b84611b2e12b427787f8834736a42d940fb805a1f140fa83e9087a015c0d1804300ae14e416e83770ed246d420f84470d920d6c22a82bb199e03ea22ac0291a9110f601687c507d2015c0d181f5005a1f141f482dd00ae14e48da86c90dba49dc66788df17390fa60fa82d3805a010c169853905ba0964667837f953608f462781cb19b638040c6892085a716947c58a9b04b208f462781cb1c02063446c425985ba2faa0fac02d0f8a14dc2fc8537005a1f14021805704b207d415d805716c200a42a3857f06fd07d647181f500ae0b4c49a41f5894210042bf81f50f2a1d2a12cc5a504b239945af437f8006342a1bdc54722a10de6214888c86cf000c8864343889a2a02169d1b5206d04ce1b38d10818b1bfc8284043805a010c3e2813306f204cc01680430f8a025c06789d7012e0194099802d00861f14005800713a20d4c1698639018904ce01680430f8a04cc1bd805506850dee0998675155104ce01680430f8a025c09980cf0096003c1f48055199e33845d54133805a010c3e280970096003c005800700ca0dec02a837f06a604cc31c85fe86ff087466786b516d50dee04b837f06f50fa623186dd0d92033c00782bb11be19e21bfc02d00861f14099837f0b1d0f06001871b20710dee23186dd0d920194025800f199e237c54042ab8a720b746678918812f00b402187c5012e0aac1bcce1d13b10aae1558097087a00b402187c50af60b4e01680430f8a)) (q (ReplayFast.packedGroup 6 0x113c39c8e3314a9113e2058739085e009402582df198614ac4d78427228608747ed442f8e722d9a208c4272211102e39c83c980f22e9a1b5c58106d502fe2a0834b060e37cc27680251c0a0eac66683c9017d0f6600b834b00f238b474f850b1fda0f621ffc07905be340c367436b9696134c5e44325a55229a20ffc07903fd0c7e1cb8ea6863b15f40d143178afa1b0a17cc57d03031f6c5d9407980f200a416f81810a96117217bc0570f690bbe64d804b1c090ae6028878a817f02fc85a418183022aca14fd15d08110a1e00c9140841315fc5a0418183020a1c14f840900f200a48ae80b9079a3d5465690ad096a14ac47e90b51c0a08241fc83ac8533313435f818f1b860a640a442a18afe45d214fc287047a060414f90ef12190a7e204828780f20a1c536428f8afe15f45a342878a9e348a0c0c181152e1edc03c90ff03022d042bf807921fe027c29490311585092610e82f6841301e401483cd23fa0a1c65692eb096a371a0c0c079079a15a2089c48d01cd04361cb8713231101e622b829f021a115c03c8113063a272a089c079021a0a844e540798226043422b8079030200742058209050e0e8425c86c720a613f20c0c10d0226060413b857d13be15944e74181821a044c03c8249141627ec51f823d20d644f41c989528227115c2de828f02260602147c40b09de08220c0c10d08ae16f4015854f1476139451c410d851e0ae422b810d0302102c10483a100f213bc1c88287063a4a9c78481cb0cb625a42c688e4857312bc147c457021a102c10483a109722ad2086c457051e0a8414f8a4d051e0a84124810d14861bec52742a188ae01e42608e31019e48bc1c78fb11c0a0f2c8889238821b0a3c22b829f04920434577802b0a9e1394576428f88ae0a3c14fc2df06490a3e14f828f00a6384a11bc1c5038e0abc11b9226851f0a3c1248abb04921f74539429f851e09245418a8104ee1044531424988ae092425f8e9b1cf2316c7dc804b1c4e0eb418f84ed23d90a3e22b85bd022600ac2a78ab309ca2ad20b8cb810bd22dfa089d2550b5611842a5807900561cfc8f38e2d21220ae47db91b10bda0daa086c02b08ae033c08640c384ee0be204bc04d00c101e603c809701860c74205820903020a1c1d084ef0972135453689f5022608f44ef4113a156414c18b40c38d76287c04bc0790186044c04b818114be00b423f4097812e044e0618079008605c418e8181050e1354089804307fd0a1e104840b23fa009400b834b089e137c3be83cb026905c60618079050e010c14786bb02e2491c150892282e3010c14786bb17762ec40c78170850f030c35d80430df62a72061c0c300f20a1c205820909de2942143c097018701e421780c3081608242778b570303102c10483a109720e7c8fe88650c664a641778230818710bc03c86bb053e0a3c5a281810d7601e41478bbb0d76153c1438bb9176215f435780c312450a7e03c86bb16820a7c5db442f80f210bc205820909de29b226ac51509a913be7168eef07963b1225cc0cb1db110be21786bb14ce027c1f5442f8f8a01e435d84ef085e12e41f584af168d12e602585ad1ff212e2277c5d30d760604533442f8f8a174c03c86bb09de13a41f58b47168615f421744ef80f21aec25c86bb0a9e00ac14380530f462a62217c27708b50ffe55787cf149d0be63c38c1c82e3078c2be8100821b23f42608e31220e3ec41e5810c80f301e44e6807905f205c4217925513be001c11e84ef0afa17841ff844709ea151c47e91930926177c13b87db13d513d692a8007000a49444e888c50b4e36c42c8442f89de10bc4e744ef800e3a6c4f0442f8afa153c21741718d76287a03cc2f900f2025c0b8925514be001c74d847f847a196c530417182e2495452f417182e215f42cc875914a200142a78ec11f063c520b8c0071d36298204bc6bb163101e617c9255000e01e404b817124aa2ad432d823d0afa14a400380050226408c311896682e31aec0b886bb19c22eea03cc2f908ae01e492a8a7108fe15f42ce8c1709de077c2f483af071e316c521849304ee177a277cf7f038911fe0038e9b14e501e617c800708ae4954002854f00f215f42778f15078a0f2c23f85a71512153c002874e89df153c272cec109ca3c5203cc2f908ae153c00380051d823c5492f83c500f2001c74d80050a9e3c541e283cb08fe169c527805309dd13960ef83af0bd1115e35d8a96821b48e427a91ad0a4a115c20b4079898238c408684f500f20eb223fc4e508ae2cfc73a8524885f00143b243258a9616ac23f832485f3198417c842f0dee2734530857d14a219ac2fe86128cd7078c3358a410982356452f86fb847a196a335c2770cd608f41928a5e8def10bc3738ab48de7084c375c6db0b611b9e2be87ba822715f40f1865b020208f408943258a9611842d58d591f4e106425a838b064a37b466a46e391fa48bc67646618cc22734330802b0a9e10bc30e89e08cc3296c015854f05f210bc330861d019e012c015854f149e014c7fc85a709dd19a613b856a8cc300ac62142f9885e1aec17c80cf0f8a27548ae910514ed165e13b8f6e85f31aec52a82f9085e1aec4ea86bb0cc2165c0128a6722ba23640f186688cc31aec54e8a6702e305c432d43eb8056153c1f5461d8afa1d92257c57d0bf90fae8ae876485f3) (ReplayFast.packedGroup 6 0xae61a582df002e009408680111bd6123c27682d2821b005c1a58025021a14ac3be8cbb083e13b415c4207802e0d2c0128439200a0fe4103410d802e0d2c01280791c160434194416785be000400b802500f2059a147c0bf0f8a03840008017004a0b7c147801112ae0d2c6f5841f091e13b4012839d057315fc1c8902d0a521e443a58719088e124c19383af1dca322c2888ec913f50a3e00b802500f20b7c0b3c801256d0386000801706960094070805902ce0c1c6f984ed04930eac0d9c52307f240120b3c0170696009403c82df00220e1c02592b715f20c9410e837e81c3005c03c831b00960dcc95b8325130e381457c821d06d60b5a000c001092229f2000c02505be01e453e8d0317fa009416f807914fa340c66181b301c209242bf807900022c84232897a800301e429485b30e321afc36f846300a226dc4df8f5d043a3fd41d7821305ae059c000862b1b89092601282df00f229f46818cc303660384124858122e2477c4df424980f214a42d986ff0d7e092402883971e26171419783af064e0ca4223854b09d62ca4593823d0bc10926275897a8367038405f802505be12b400a85fb002106067d081c8821b142c8e185230301038603c83991a060cb415c802505be03842a58cc30366319400880150816014408641b3804a0b7c03c8d031986152c4c38c6500a20e5c0088b4f002a160457c879b1f31038603c83991a060cb415c802505be0f64661824907fe004400a80e10366151c6d8844708160e5c68041b396a62624213849f063d038616f80791a0600940088015198639745f8828303960a3c2a38db106a23d7403480e10a163d842b88575036634fa147c98915f60e5c1784249804a0b7c03c8d0319860ffc1248011002a0a3c29486ff08860e5c68744438f7625da086c10d22a22c0a205d15112ed09261ff802505be01e46818cc31cba00440e58015081614c406b8b4d04920ccc155897681af0a0c5f88e5d1f923b4432480d6881701e416f8c7d169a092488691090d7e1dbc0a68b011f4a2bfa1ffc07916950f6619680790732340c05f802505be330c4b48051072e1f141ff866f13c50e6659a832d85720f64196840a827343fc09c432d8732009416f91b100f2340c66184430afe0cb435b898088870e6401291b10afe153c03c82df18fa1914706410d8b020432217c54f22a1043624f8397021a368462f440b857246c41cc8b0a87b301e415c83d92362009416f8d0319860e644bd80510afe19f21ecd1b100f22c1c1ccc57f0a9e00943b24139804a04e4760432d80a219f215cc57f065a009416f804b198614ac4b182b916690cb671980250732009416f804b1986258c028832c873314ac3b2432d804a0b7c0258cc312c619f4585426d84421a9209cd03b1da241d492f90c8814f01e419680a7027246a20c0c4850a3e1cc207ecdaf0f2102fe07e8017248e0d2c39c80ed081601e416f826d07b202fc5fa804b1bd60dcc20f842f00860e6457e826d00f21ce420580fd248e03b41ec80bf002e0b7c5fa804b06e60d2c6f5841f085e010c6188180885f2c7461884ad163d0f6616f80fd002e009403c82990e7203f413683d90e5211842278b18880b0b7c40043d98e7203f413680170696102c1ec877d083e101439c840b01fa09b41ec801706961df420f842f0885113e65d8e05002e0d2c3be84ed004a01e41d58fed07f20c9c376876d035a332a221c01706961df420f84a70a6232ec01285b30f221d2c36f844709260c9c77285110c7a09cc140856504262c7410b8efd1d6d10be02184058b661d2c62684a3144a446c5dd43d9869600942958e0b0652111c28586ee8733010c20f874b094606045dd426d81fa005c39c807905be09b45fa833b80964adc5a0429990020dca136c0fd0e720f645a040fd8e72102c227842f01fa09b42a5840b0e72009416f8a5507fe27542f787270e0232d46d18a9884db0b7c2a58c650a6a168c54e9019153103f6244842f01fa1ce4205829904da009416f80791a06330c205873906162c7423f89b307fe288c2f787270e02109c7be833b0ece100c24d8495073219da17cc62f1b6e195a136c7390816122421780fd053201e468182df04da1b3c58c426d89121ce4205842f01fa0a6401282df00f2340c661844f00fa09b400a823d081610148da82170d92399a136c23d04da27ba14cc02505be01e46818cc300860a642a39173047a2eec25789b28533009416f80791a06330c14c89b3009e110a14cc04305f103f639c840b091210bc07e844f05322c741ff85fd14450a6611e802505be01e46818cc30b661594348827305321b3c0e389790396013c8b38bf685330a642fe89ee8533005436640fd804a0b7c03c8d031986010c07e85471b62111c14c8bbb0f4a3da214cc025047a45ca07ec0430b6216cc3558299177626cc13b84a301f90a66021856504e609dc14c8bb289131ce42278489085e134c39c8b4089a700942a7879d081512be21382770d51122653391b114a911fe58e8da51761115e59891b11609113e39c840b0a56012c227845708c211fc2448d33084a009416f8cc312f2443434f8c3289131ce4303447f8e72113c22b84611a662c12230c04322b911762be8b6c88af009439c840b08ae14ac208852886cf10941b34457809600bc18585290c961222227c7391682))) (q (q (ReplayFast.packedGroup 6 0x2e1c205c5ad0afe106c5af43c9809a013c506808313cd0dde04f8e9b0f890ace03c805500ae04a604f89e680e706ec01eca5b025200f2037c57d0b6500f601e8a5b198e07ac1bb403d80de2ed403a8079007a16b425f8e7918b63ec41e784dd0a3e0aca037c06f00e62a5a0a0ccd9175901ce03a85a700f212fc1898e9b1cf21a8c62d8fb1079e137428f8431075a47b45ef807308c901be52d803d22ba01ba03ac075028207ac5f880d0874f15fc5d3435d8afe2e22164c57f176d0a062bf8b86840315fc5b341d18afe247a0a0c07503d629ac0e28cc705022fc476b8027194a339c86741298afe01ba083c33702520d72081c44d19f501d6081803d22de01bc52d403d807a01d41d3410394b6040c08341098b02012c00383c8820f45743dd4103804e296c0f581c9038a09cc0e581410afa041a03ac1eb1dae07140e4802703a201d414282c71d5e3ac4158840b18dd01d60f581c50392040c0848eab00ea0e320a0c141007a01945c04141828200f20f0c44d12cd050677b83a6820f167431f856c817714148fb407b828233d2037c1eb0f7100f603d806f007a4572037c07b165e14cc65281eb038a072c76b8cc714b609fc10082d122ba07ac0f0806f003e449c76e403d83d6009c12b81c9165e3b5c2a48285058e0b2475882b1007901ee3dd8a5a80df07ac0e281c900de01ec75581070719010610e84991ef9004e05d80130081127e027904489374b3c2cc4499a0c61c9a24ac5230c220d5c43b448f866a0cdc48e44898a3a148c2339278890f008c81144858722398223fc0170b5a10dc6c48deb06aa0d646c0812b08be17ac3208ebd0c6911960f581c5198e0a04013809f1cf2188486743139d363bdc06541b7862606da051c0a320ed118600b85da88af01e4190444f80f22c42221c54b22c90b3e167804b239510fe2a782df06961864623408d80520f3405c8cad1eaa429429584cf011a121c2e68c3f05e604c221dc3a11c5e0e347f684b3097a201c1ed44138a7a346476d91470c9d104643c86230d910f7600d90e11c5d0786597844503c10b3e1a58d5b23fa47ea152c30b064109162d3824483c307ac10083dc832f0cdc2bb865e82df195411e8dd305ae05bc2ee81e1032d0916089841084633a6c57a80ca822710dc29e864719da0e242ff823102260a92100ccc704fe07ac0e282cf040209148d2409d819e130404e4411861614f421b85a70c8e10441c48deb0bfe1b64089c4b502261492208c53d08210c8606784c1071e38c47d883db242e142c190886a882310dc2d39275232a0e2467684b508d6120c073440b81763aaa202c04d1ae50ffe29484251d510fe61c68c5b1f623c941ed43d98afe2c621e8cfdd16110f261db8398874f002c0f58cc71d0a02942c181030562480a1ced25720bd0e6624f8c031a8a1d2a192c04d06490e1e282909d09950dfe29e85a30c1a1cca041c08305790dee25182770ea50dce1e38e8c86d70e2c62d84bd24e10d461db922486770cd4188432d866e0c462cc8be90622374484d42eba2361b141754329883e124c8ce428f866e0a3a192c0b11ca6176218fc43908763eec17a92a08637033c260927485d70f0c3df42d38786376a15cc04f0b690a8629486cb0dfe1d5214cc335051f109c84d4231886e14f42ff823084db013c12440638786078c0314243866e090a124c19106723f948108bef0eae162c2b042438aee14a2090c01b074e04820ffc02b085d06de29c854705be13847a880690f5506ce015854f0a6d04e613d81c2821b118c07ec6dd1f2a17ca000c025017e0054000834b0a820c1c6f984ed01f9000605f800100f219e46818b6681c310a413640bf81c2059405f80170696009416f8011091e37ac0d984ed02ce0eac1ce80a881c302fc00b8001004a01e416f833b002102fe0008b19000202fc1e4802501c2338408681ff06f62ec2086c043031e04342a59056821b2eec2be867081c3000453b40bf81c202fc0008025021a04e40db8b3115ee2d140ffc54b22a106de01282df0a9e06dc22b8b1d18ca109c1508e0c836f0094217854f004a0b7c5b5821d18ca45743a7413982722cc457b84271f321eec2be82ea8273174c01282df0a9e07fc09c8457162e109c88485290aba0a8463e8b1a827300942178b66821b038405f800115be0094025810d036e04e45b5842f163904362e98025017e000456f80e1021a06de2958b3122a22bda086c02505be012c661852d0a56150c06b915d0a521eec2088b0481c30f24000c00101c2150422740fd9c0a0922070c10d01c2000400b834b004a01e416f81b70022123c6f58387073a0e440d9857f083e16cc07e87910dbe0144223832707a23eec4bf8dbf12cd06de2bf8165002e0d2c01280790a521c94394877d1976107c2018447064e3b9428d84c7200a02a4103410d8002005c1a5802501c20594202877d197613b4253857f021a3f140d9839d075504360128017080a01e41b983250219059e1219004821b00949238017080a129c65d856d04e607240e381f90cda369c0db86ec81c30004070810d069637cc1c88307083e00940b380510afe03f607e85c482cf0d2c1fd836112ad04360008017004a01e416f829901c202fc3e2828f02ce014402c8001002e0d2c012807905be0434008848f1bd60e4427682b9087e104c19383af0931) (ReplayFast.packedGroup 6 0x175c38a425b843a0c2c514853104b63a6a081c21d02061f1429b805722da01f446582e30b5a397c36c8c2b13fe0cdc16a42f18f662882159c9e9009e2522081ca2901c716b436c8e9a818b0aac4f6821d0556007c062854d0a92011402b80e31196288c0818a1c81c7013c8748f9901c628242228950818b0aac00f853700ae013c17e82b31442232c65989ff084e03147cc42b388020aac87482e101a20bc415942fd843a10a47cc809b8d3a1c9404d42f199662742159ca071856253a12dc4bf1cf2001c62d8fb107b603c428c851123da18f48de8273037a306412d42ab803e43f45244271a18a1b747b7401f803e296a0dbc0cf188d007e37381b7003e2e7a0d3c53d086e30fa060c549034e180476684870182079402585a90b3e33b41af85730b56344a12dd2c3038907fe00d83a11c5e010497481ff071a38c41ea82fd07e63a3a0ffc3a11c5e0e3428283dc83eb0e444558324837f15f42c441b7803e06dc0df802b0a9e1ef430e8a24837f06fc03c81ff1451016e19e86850dfe00e402d8efa837f09c4502802b0a9e01e48fe81f50a9e47f401592eb005e3b0478a81e5079628ec2728a3904b649a4292838d09664aec0df8e410466087471e8193146109c650291fd0056153c78a843f11a1024e0268092836f06dc00f8270852f01e45b8427184e200ac2a7807922761d92138c02b085e00ac2a7861d170108b62be8938836f06dc00f83ea83eb14e41a48d5d1aaa21dc1e5848308ce178c67641b7803e153c01581b703ea153c01592eb1d823c540ef83af064a18744e441f58056153c7608f1503be0ebc49c85e90afa24dc3a691f3126906de00b92ed094d06ce14b8d1c8317006c2ed40938162024a07ec4c520fa448408840f38442315a00fc01f14b501060258808803f007c079804101fa0104025818b097e389c73c8c5b1f620e4407891ed083e415438082ed16bd062e0208b5f00ca2e3a079c01f01e6010407ec2810f7503ce020804b000e08c423783a11426268c5c7804d0fd90106003807925021ef40208b67001e012c7a88ec103d21fc4331807901a2051427b40418f7a153c54b800b23fa3c5403883470c31007e52d804100f2153c015801f1d823c5404183c501e606dc65992eb00e210fc1a3825b1c5a111c8458fc9038e09cc07e821d1452418c10987270dae28c42018c17029610a40c540fd8a9e00ac78a83af1d82077c10e906304261c9c36b8c171fea03f46b2818b12620c944e1418b832624d207ec02b0a9e01e405f853681e7010406b802b085e29f206bc079154102fe026896c80ef014c565401f808202fc00f807701571ef44ea40778f7a153c659802b00ee24840e8874c80ef153c65981b7043a00ac03c82df0366013402980110f8a006c72e89ab136226b40e58f9920aa10a476a8e6b0d3a1c943b880dd0b76100c27d80f2803f010405f801f00ee01a43de854f00f228844ff8371143501de03c87bd119627fc50d84971439007e020821d017e00ac2a787a100560b7c0298ec100221f1400f8e5d050601dc08580ab0221010602080d71426087416e8c47010603f456b80530316202c35182bb1349062e0fa8e49117619944d040fd86da0f2402240d7808203f411680d70a922a14659805518b20aec1ae852881af08743d880d700aa2e1a06bc1f5031632cc8f985a517e2035c0bd8ca2845b1ef4506418b8f8a062c116866514b22e32116ca59122103f602087b10b5a0ddc8eb80fd162608b45068a1505660aea116c05303e903f62ed801b01f907d632c866505762e620c5c90f0cca2e1207ec5ad23ae14f493a9195086e47cc7da864923d5010607e8083008227f41a78ac680833a6c0418041043a43a4507891115a6014c15d866517221a8c5c640fd81fa27f428b8b5a81fb010430f821d01fa07d45c18a0d084e1cdc0c541f58a2e3e6c50740fd843a0ddc07e8a0d121e014c3328b8505760b645c440fd843a0acc5098c5901f9010601181f500823a6c811899f21d2263a020c1f5004601044fe8b5b131e087476391ab0a6644b41eb82aa808307d4116802300821f145f88e5d03d2072c4d18ec72356068429991270305010601189a31d8e46ac299912d00822e0c3bf8a0c808314cc10e804107ae09c4419404189420102138c3bd141d08b617191ab134507d611681f516be43a45c741f5845a07d41388b5f0b4a016401182f10f8a2fc472e82830396035c2a6903b1da21924140863b2546124c7ff8183030e052435e8719231201045c142f1970e08747a68427171d09c65898b6117122e4421383971e9a1274178422d9d3608b42058b5a845b284c02c8e9b06ee01f41e08b8683eb008c2d7822d083609c40419023024a07d44cf8e51131d07d62d7822d02ca11940fa87c91ca22b4a0fac5af0882087c0fa837888cb087c83187270e021194563915315a511962d78441045a087c232837986f22d72232c5af045a07d2138c5af0836110413889fd141a20dc8d58945226e0e5c3e28793192109c610f841b0b5e1104138846516b6267441b91aa88cb0f5c15591ab133e263c21383bd11450aae1de883284e3106c10f80230c3e0aac5c18b5b084e11942a6854917162e147d2905d0ede1b5c38e869d04e1119602685368557087c23287c51cba072c15544658d82226c81c8b5c88370b8c8d589631d36)) (q (ReplayFast.packedGroup 6 0x9cc2c981c70552072c0a481f7032903162be89c9018a2e0201ac03505e1037e022804d01b227040628b7681b303b406c90550e19036623689950bf6121a05bc039003e02dc06c805315c5036606c82bb00c244ec5de86a31789036600190f516e103160328486816f01140298458810710cc25f84b9028618a2020c57f068100e60068039010601041b68331003d010602080390f76287c11890528083003401c804101070b740db4041803e0034011801700720bf41188c430082020a037c6e7145d00e63de806f0072003400f8a1f002e0c2c21d82bd06bd01be01c800d016e01bc50f40b7807228a401c8a1f001a007c4f687d9002e008c23d846f072208747cc80b70d1e1a744a68bf7022e072c06c81c501be07940ba8cd2816f0b747cc87bb0e4a414c6598f51146e3f4c51c4039801a007c01c80b7152e005c185843a816f007c006803905fa01be00b84870742012c237403980de2e9c0378039016e013437382bd137d02de037800d003e008c00b8c43016e148c1ac8e8b02ce37aa037c039152e007c022804d00de47cc0f0877680df0af400f8045009a01bc4e240b780061c34030801700460e9c89d847b08de0e6c1cf92711d1612ec62d8f8923060ebc1e8874104fa0cbc0d08d5e807300e4041c04500a6013437389748073007c006801705ba008c01c80bf008900e617e847b20aa429c7a8821d1f320434862804d12e500de3049270801b1ef400640358b4a020a006c00d06be007c0628035001a00dc0418a1e806f16941af400d806a031400f800d006e033c02a83b90b4e3454223841d0926475201bc035001a031400f80370071022e30585a70b8e451c32640378786022c0b285a7019e15f45f685b10b3a14a4223869b0db6305c365841d08321d04260841f043a3dbc7fa814d0422036c153827503e6094401b89030d32065201cc3c30b4e022c04f80b7028224942d782d900722eca0a0c5a70dc502de06786e316da17c4492408b819e0c6c8ca84370316111c6f48bed136a00ee02691da801b223c00f8035001a00ec549915d11b202dc54d8061011606fc54a8a770b661b7c18583e7046609ba05bc5290d960b4a045c5290d961a14045403b8f76007c01a8045009a00ec89d822d05c232fc185857d139207fc5ee8b8119e60b4c19b8c248077007c0628035008a16bc11683c30afa2f4c01cc04d03260ce410f874103961c0c3849069038e1a0460b873d0db6093c139803900764acc2b18215016e11f410d81cd0da61b4433d86f104761812006c01f006a031400687ba8117064c19c803901161d02041c08305fe40ca006c14b06160f5c0e881410a92358c72e8bf103d2003488b83c3043a20ca10fccd91a1a064c19c808b213d050672e81cb078605020a5c14b0096020a0a5c2e10b4a3b7c8194035829600d411780c513ba157c510821f0782289210fc0cf01da0dda0a5c88f054900d600f822f006a27544ee821f047e23341db857f0f8e16742cc85b108b6289c60b8be90db609cc2a4814d0296432c3a090610396061c500832f000a070c29c85751e8e0c1211fc01f045e00d44ee89d5043e05942bf859d05ae116c60b82a7029a052c0f9828904a23fac2068051047e1b8436a81cc837f141c1384035837e016401a821f018a03b4152805518b217cc33986570e8e1b740f9858118260a9c26142a5845e2a5a0dfc035045e0314152850d043e0aec02681bf13690a9610f82a500aa0f92152c2bb04ab01344d74035818a007c1178255054a2fc472e81df03960f0c5da805518b2176435e86930292025401a90f684ab2f145da825517b50a964478920845f031400f82a506ba0c3c1178e510f1e44ec2d9422f845e0c3c3738b8086bb0c3c117801f06e20d7411790e916f90dc649590e912150d765b9819717990c3e06282f1857a41f41d19065098a3b1c1418f890ca21e5a117c22f018a0bc451b878f20a616ca117c01f018a0bc4117806f843e0c2c0ff878f021a013403789c8845f007c18581ff045e2712178d07d07420af207dc0fb0f510916118824485ab002c74d42718786432a12dc04125d10316062801f04e2096c1ae87c5061e0de400582f10b4e0b6416a857f06e10c3e1e288c506f20c3c4ea43c5940217e44ff435d84b609c4062800b06ba3a6c1af437193a2002c1968311066a233a1afd0530f750d764eb90e91409096e00f82fd003e09c406290fd06ba002c74d835f05b20dc410e81bf04b50dc61e1830b204234bc522435f86be0dc412d83c18afa156a1b8cacd11de45ac121435d88b22b8a138c01f018a09c41ae87c506e2001400585db06f20bc600585b505760bc436d859714790de602b8a1e86e3275c2fc89d486bb27b418581ff0fb20112138c01f04e20bf687e87c484e3007c18582fd04e208c412281ff06ba0d3c1afc061057645aa1aec05305762ac2138c30b04e201140ff834f809a25c2138c30b00a60aec0ff8aa100a6476c1e1827103be0c940f091f312c909c60e4827304e10bf687e88ec85ab232c2f889fe8557249419b8b6c818b1b9c062801f020628ec12dc21d06160154026805311e225d456f81ff07862b4487480bd066e37e42168ae50d7a2bcc95982d915d1040e844801e818b0aac00f821d018a040c2a6854904b61f1402280571196288c50e83392262064c67d86b923ba) (ReplayFast.packedGroup 6 0x38a077c42d1d6a0cd481f87010dfa1bfc6fc869f0dbe1d4427f822110f6189c83d8e9121860374109830b0b7203bc11c847d052209e4228872d0dc90946262923a841f013c33a8c3a81c716b425f80e323da091c31a85eb0aa1062e4f2809d1411043606784c11f0a105a04aca97021a062c04a820f05ca0a2c5e2420f86c22df2086c095021a10b42078aa0821b083c0c5822104020432107c3610317062c54b40999fca15ac32b86b10ee20a9c04c41158442019421682ed1e4e1c04249869f0dbe04520c5c18b041e025423b8250851711e42078b7c84a326ec2488996841f11dc0c58095137210a4207899483cf10a4110828d0b6a15ac10a86b10d3630e43a890c31aca16ec23a84fb1fce1cac229418b952e083c23b80950316150416e89b9085240b44d189c9066227049588e55138d062e00e854101b70afc4b14099831616ea04aca9704a2079c0ea801901b601e4171828b1d8e0bbc0e2807f0132077c0578aeb00ae170451b8695012a0ee45cd428b80f22e6c1458e3700ae292a128c22103ce15fc08641e783ce083e23b89c483cf036c0f3857f041e2c94128420f86060bdc71b41e781b6083c0f3857f0b5a00742a0822100f216c434d86db042609cc52382511852107c3be830907ea0eac73192c084a301e44ad41e781b615fc0f3420f81b601e454592af03cf38dc02b805112a9036e04f80db03ce0a2c0ea8019227a04341078e39045d079e06d809f04424abc086c5b10db6180a06dc07901b6027c0f340db81b6027c15a40db81b6027c08683031c6e01444ac410d8b02094421683331391036e03c809f021a036c0f3c1e705830184028895a821b15041438ef9021a08aa06dc09f01b60ad61458e3700a22592145c58117b5036e04f92af00c20144110801d0a8203b42d985290bee1a7c36f86cb0e3208e410983b716ca1d04239832f060a1df41c88ccd026a107c1be83df056a037406d84fb05161364160872e86d70e5c356435f80f21df41848ccd07ea398c1d5908f23d90d762428e7885a715041694193803a064c1a4914a86070884129c42d0b3a17dc15a909b06061a5c19a825301b50d2e27180dc8687033c56f40f38e86280450380f3110628221a0c45f08290ba6001870105d2199c8608b8c867f271c1468aec83b300640ec4321875e0f6c3a0851b064101be05f806e843302fc0014203884e1e32064cf7d1c8e08645b04025804a00542a091fd06960b3c6ad914b247a122c10180c8826f04dc05243318a8e150400e86f90692473c6c5914b098e3b946f64321865e452a18acf031e0a0c2215cc59d0d2e30a44d1428d851a0ae2187c9fd142213c4464430b885a16ea17fc3090efa0d6493841b1836204cc3c142fd80ca383a178c2170de50a6614c89ac857f014415f42d38196176c04142cd85520da2041c5ad0196020c63942bf876e1ab41c891cc857b169421b85db1b121df40658ccd07ea398c1d58ebd10de147c2e3846b0c160da215dc63d057e043a159c0030e4e09dc7ad84a3083e154a154c51b0902133443742a5803a176a14ac0071d35016e0c8805a851b1a6c6144289859a0a542b342718afa2ad2137c2e30629055e10b815720490946359845c849f15f45c0423f82ae4ae203ec07d0b2a2b7a11dcfa1034306840e2422f8b66345c080422d80aa01444a540ab82ca33440804045808a02ac4a1421f8fc62a020ecc1d902bd03f614180fc8303487c0c042198686101a10ac5d917c219fa108ca39067e28a20ffd21f249a12ec1e841f795da0cfc57141f38b1e1dac04841e7970e16045cf41ab839e06ac93f41e5929a230c03189c0817f02fc15941d7938e0bac4e441cd8a360f3c1b541bf83ce07120dec80b129906de4d2858d122d06860e481cf04fe0b420cac02108a9064e2a28494811b01e404641138b56044a053c029014d062e14684d6830b01e424441218a4204820c1c51b06fd05d603c928080270084009416780f24ada0a6ce290019052e039800c807b00f4006414980f2340a0a1c147001901d603a800c82630f3c098414189da06f207ac52b01e9049e1c88788821b09ec75d40e785c6169c29e84370c8e14d42ff83891166039c246812709a1040e110809081bf09dc60e40d9886e104a062c44f14ad030628e83ac8157013c4f2406fa276018201cd053009a44ba01ac509028900360068a5a803f0884443400d801a0d7c3dd801f001a413a00fc01f0072003401a8a0501c615248738a30806b0304006803500de40bc3dd406fa1d201ba01ac01f001a031401a80aa818b003406287c50e72287a062c0c1001a43a451440c18072003450240778a9a01da05bc44d153501de949802303061eb40c2404580a601344b5400d816e007c00680452112014c02a804d0f8a322404f86e71369011605b801f00720034185832100ee0114029804d12e2087448290f515ce0b64060407780ee011205bc0b7018a036402a8ba681b30e9c03040c5816e00e4006801f0206014c3e2804d00aa008c062853316ce26bc0328cc2818b013402a80230eca008c185915d1cba2fc40f4911716ce01944d78cc303ae40ec1648395089a087441c40b78072003400f80b7018a00d489d87ba818b01140268035004600bc0b283c301b2037c2a486011d9a08cc0ef80c50b3a166c3a7856d0936305c67282190436)))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c139801900b202342148221042608bc2b58e031a361b74312869d01360d2a046c095004a07547028f4302ca006429d82e11cee0714025806b00ba00e40ef8f0908f22dc45de8269125101ae7c681f11b9206a202ec2cb1dd60a2201cc04b245e3a6c9134025812a01740b28039004a14ec0438da50142072c4e28a37126a078c0fa858c804b00e402e8079012a00945e28479179e27145be806522ee30bc9318687146e082c49a402580f2150400e8cb71e1200941c88621039601b44e28a370b1a24d201cc05d012e025429d81ab0fee0234043806b08520b8404c8a7d1ae20e14001804d1472333c01c900c813310a44ca894d00ca35c400f8c51201a25c407e8038812f088404c806b0852017404a80970146498c14685fa8147028c1108429051a02ac6b8900d070a000c026803913da28e4771820c81572ddc50284111211028e14d8c2f16fe4ac45bb409780ba025405192630096025a051c09500ba01ac04c8221014610a44e08995129a19744614097812a017404b806a814710a4656829b185e124c4cc8e6d132502860e281c7055e07c40fd927e813301ac02e8079012a150400e8cb71e1200941c881cb0c4201b404b88dd0b1a276a04bc2210852028c10689c12562271a036c079195a0f341118c0902620414267406b80ba01e404a82e100d614ec0d587f7011a021c03682970292025c89d8ccf01fa075c5e340978a52188c514408d8a7601e40c984f880d7025402e807900d608840368297085a0524931808d227603f41468ae2811b426c5de833d125101b603c89b880d7017403c80950a820094035806d0446083405f8215178d01b603c913b011a08642d9406b80ba01e404a8cb71e120e7c68282e504a2062c5de405d812a028402e806b173610a44d1806d044206840f3406d844210a45af8b9f0afa189c1b7852880d701745cd80951e1232dc1cf8d0503960e4402e80ab014210a44b1822101de01ac1288ad680d710a404a8f09039632dc1c8822101de2b5c04a853b03561fdc0f6836d01c615f404b8a1280bb025417080a1015614ec02e897d00d6333c5ec406b814201ac02e809516fa109c138900c80bb01ac04a82e1014202ac29d842900da08844be828d00ba02646678aec81330964565405d814201b404a806b044210a453e8d71022a1a7c7f2805d01b901b6050842900d6025417080ab0a7608844be806d0132333c19f409992e244bc80b8303133501b604a806b034244bc181895880d7025405080ab196e3c241c881cb013225941078a4b012a32dc1c88f09039625f400e853b01ee01347f285d505f223ec3448239046a112c224806d00d6046c08c80b501661bd207bc53b035632dc6b581ed05c203da0f6cf0903a632dc0e6823b24e206bc74483570af102ae0558ab083cf2d7c56b91770d3e44d2055c0ab151506861419065098a2fc412383f903da1e5a077cc3b0d1630a2071ca19009a079a055c221014210a44b18095051a02640558acb18f62b9a055c42904420a342fd80fd01562ddc5e9857d04a502ae63d8a7c813302844b18099085208841468a488133025465b839f1e123414128839b003a1504050896308520884146897d0802026402680ab20a614a47d686cb09260c8462d40ab996e3c640e68ab304e249c4796861b1d12323204dc4290135028e897874b0b6616c436f87511392407410940a1815603bc5e2809504de14ec0d580e3138a1fdc05080a3009e1f8c5ec40a3a2d6102457840a18a760b8406784c111fa38c41c7845701463ec483b86cf01423b5c0d08c43035e00742b985750c2a0d8a13ccb91177e2dcc13c892a8147028c22b4279817a23ca077c0ab178a025407782e504f202540778b9b179e2f6c2be907281df271404a8b7d1e3232dc784810d0722072c1078aea8147130471880a3071d02ae05580ef05162e3c216853b012a0b841488ccf044226e45e3906b0fc61a7437f9098852344ec181428b812a09bc071828b173a2e7c11e857d0bed0a2e04a80e304b309c418140ef815603bc55041d7817e1f8a0ded13b081103be04a80ef16be09bc00e8f19196e3c247c88391073604340e5927111662e7462d823d079e347c36e868f1346188c61d89e681df025453e80e304de007478c8cb71e120e247c88391073604340e588b318b60bd4077820f15de2bb417589ec81df075c0de40e384de0a542d684bf05a639e47d8824702821fe48f640ab81562ef404a80ef172e0b940b28259097e038a12cc42d044227041468ae7013a38c41c882ed0e02189c1c28bd681df025453d8f19196e3c241c8810d039627041078ae6815702ac12c80ef171d09660558095031626e45b88cb71e120e7c1c881cb1a0a083c1288ae28317088489d85b10b3214a436d8be1042609cc0e481df1cae26e4325862314f224a45148b2b04b102ae04a80ab085a062c110887b05ca0a2c13cc5ad097e09e2145c42d173a027456b915b0571062e21682e5012a0cd46fc83af0716316c25583ad21020fdc1fa83030b0a22ba055c0950156062a13cce791f62091c0a091ed0f9a18d42f587f883172d7c14589a2815702540b282790442025417089630516093c2d8852908121b6c325862304262ebc0c582730d9e07240ef80aa85173c6465b8f090722072c107810d149109e614a84bf05a6038e73c8fb10282) (ReplayFast.packedGroup 6 0x10248a9913a813f23f413540498092026c04e897d037902760188ab2812b00dc018824f081200dc5bf40498092009404d803104d623f404a8ab320d60e4c52440958136009413588fd009200dc018809520d6192c52240958136009413588fd159e013c10f406f937225f44e3406b8a52102437f872522a626f2024c031225e0f8430d4031813600dc024803116be2e3c8c38b9e8063026c0248031013a01ac5cf831d15ad01ae01b804916bd018e01b8a7c8093026c1708025197e2aa404d803714fa09c4839403192b6026c012912f05c232fc01b80310092264c8aa89b68093026c01b912f00920e441c583af00dd012601b80628063026c012803700d6026c04e8025225e0b8465f803707220e2c1d789c9012a264c71b81970062012204ad12f00df1a644ca406ba25e0b8465f89c100c7323c4ca40318062230201bc09b004a0594031809f006e01ac012809b196e034c78481cb07220074037809515ae02ec5ce8a13009a0c8a04acc3b0d1a1b6c5ce80df173d01be012801d0a7e01bc0fe8ab280df009404d8cb701a63c240e58391041e07dc05d8bc704220bac5e440379e12073c65b801d05c214fc63e85511b5a07fc01b406b8136009404f8063003a14fc4d189b903fa271a031c09b004a05942d18cb71e123e2c1c8839b03963d8c04a80b300d602dc050820f00de23b456b806313d901be475858d13d501ae059809b196e0e6c7848165004a02542d18f6303a6073c0e58391013e3e2c00e80ab01a601ac0c182d124e202d4037820f15de27b42be840481670594012809b012a168c7c589a301660794050cf0903a6073c65b839b003a14fc035924d243e18dc7fb80a08167026c65b80250b463e2c78489a30736059404a8f6303a6073c00e912f0156034c035818305a249c405a8529129a43144b84049809225ba04acf0903a6073c65b839f0736168c7c5801d012a02ac069806b03060b440599270815b078c0268427064a338c358407180e23eec7c940999976356c167820680b3009429f8442806f0e6c7dd8036808f14fc04c40318b4614fc00a805900d6447c01081d300623e8416880bf03920ac406b80e9015a047402383cf036a053a06bc38b071a12ac17a40bf8b46183421885c681773c240e98cb70736073411d8fbb24e2089474485ca816f0a0c83284c52292043a04ac5a3196e0e6c00e853f063e025411284a8816b12f409d827f021d02ce01082f5027a3e8405640ab996e0e6c06981831e12074c0e78f19003a14fc0558369044a1df492682d10b863abc2fa40a19f760bfa04fc01d05a6039a04dc09f013602cc2a380250a7e0b7c63e829e813702cc04d80a1047a02d404f80011d221f8c20489af03a22d9c02d8bac8137007405980b703aa026a05bc09f004a007405f85a50166000405a85d30a7e026c19181d3062a02dc4d7804f009a2b7c82782830052061415d80bb1cc64a1205bc0b7016502fe059823d004a14fc8ae86cc816702d40598bb6816f08f4012853f0d9902d6012825f013e02d424880d6816b027c05a802514fa01e400e91cf0692362c21c8ccd0ab2119c0da8c54816b028405a805112c502d605980b50fc62f4205ac0b3016a06440b6823d156502d604f800103a20182059c09f05be44cc01240ab8b4614fc0b180ab0d69028e2ed8d89086e212c06783a5059a1df204fc09f0143097c012409f8142027c5c340a1813e0a04160409f804a14fc05180b3014202d44d7809f002a01ac0d88095016e013450f40b7804a3f9419182c90b65027e05f804f009a2b7c72e8bf103f2027c01280ef03a2413c1d38337012e109c69481af026602da05fc4630d921b7446f806103a20b2419b826f20f6109c1d340b5804a028405980a30a7e26bc05a801500d6025405f804d00fa413c04f80da817f3f94030870d209e11b45d640b5935e02d402780bf15be1b242948bf103a2077c72b8a94816b123c03080b520f62b7c213809f074d02d605a8bad04da247a05ac9ad049222f2050c0a3016a02841f48ade8143009405180b5016603748ae853f0b66313436f80a1002a06c46b68a9a8143028405180b5016603748ae80e301df247c1478ba681c745742cc87730b66313401285af028e169c067826f06220cb45db816f055503768ae80dd15be013c4da89ad04ee0cd464786991a8e0ecc1df82990aca426c26d842b0e7503768ae802501b6033c54a85a70675036e29486ff175a1a9c5d340bf935e2eb402d891e816b457471b4099802a0262059c0a116ce028e0518491014229f2055c60f0b91028e050896300a2028c1b58b708147258c028836b004a169c0288201076e2fcc7498447092610740038baf06460f8a050ca9715160074012853f01b5026e012853f02d1025604a81cf2496057a04cd11f00d6025604a809783a6060204ac1bf02c502360e9823a80d706b46d5405d9cf212fc2d68e5f1f62091c31d814123da18d42f592a480b3447c00a81c5038e3bfc90c816280730e6c09a82fe804b059404a8025003207547028e77038a14ac01c80b903e237242e84039812a0094702804b03aa071473b82e102ca01ac02c8025012a38140ea8f430a763c2400c816500ba00e40468b9b16fa11e480f8934811b025401281d51c0a3d0c0b280190a76017401c8059038a077c784827880b300940ea81c503be)) (q (ReplayFast.packedGroup 6 0x12fc0508e7918b6274487289d8816700a44fc40af805e0cea056c19d06e9025e017806080ff08c407340679c0a052a027c07907f601d2017c06704e201ac017804e80c70eb4031402f815e02b40a5827101560b2c7568097005e01c600c81d51e863474962807e809f019c056814b00e23ec4249852304e2017405580bb0716387c1d7804f017e077c571925b15da311456b404f80e2019c05d838b07e202b40a583ef0a0209c42918e1f0166017406b804f01b62d7c8918b8e8177025c0178067015a052c03880b304e201747d8839107da44041fa83f70a0202ec06b804f01b62d7c85982e881b7013c03380ad029602cc04b810714f9035e03380ad029602cc0578097134627040d28ac9129902ee03880ad07ee052c1fa850100ce3ec4880839101662b9c4aa80970176163402681cb0006071438081df1df602fc1e18b5e8167148c28e9271196d01c61388067015a052c05780970166441c1c58c5b0722124c25883ad1e12072c03889550b1a272a038c06705c202b4138814b0a823d44055801d1a423c240e580af00e224f40298067015a052c138805d12be025c2da8c39005e1c8c72381e1036d01c6056814b00e2019a059c0af015a052c13880670156066c165805d012e0ebc06d852b0a8214ec29f85a101ba3cd479f80b3024a110413181df017e035c1928a31022e11e444b88890aae225206ec0ad0296036c2a080af04e2019c01580b281b702b40a580db000a00ac78880ad029609c403380ab1a4202bc165805d012e00bc03183db01660e7c264851b0a223c6c8a58f3306d1036e03380ad029609c405583af015e025c05a80b31d82077c05f80d7064a276a06bc0af129a02b4033854f04e2052c05580b500ba014c0018a7d2286257a05fc09701760c944b840bb815e27b2059d0db07f102be056814b04e2019c05582c7012e00bc5bc81eb004e38145f8888106e6433a056c27100ce01ac0578ac300da019c05780b3015a2cd2059c0b304e202bc0338b4b0133017404c40b3812e0b9413880af00ce00bc032842722ee00dc52d925901fa262c6d48ac2816305cc0ad40af804a019c016827081430284189800c814b15243e640a1852a48141694073803214fc690822703b1019e2bf8073014a457410480a1209e2de401381eb198e38145f881c504e626bc56f81cb00cd028605080b1015e35bc14040b18afe01cc8ae8053009a2b7c47c89ae8143028405782810afe01cc04b832f066e080417d8df319d2049c4d740a1815e0a0403980a504123ab42bf915d012e061c0cd819f01423d0c4d7809306722eb2057c0a5041215fc039915d012e0b7c03c90ff0056153c1d3904f05de1dd44d78bb5009a02c41b3852704021a0c0b5407380e602968ae802500860f6200ac19d1c6616fc00a8161029a09740f591a4812f025c1384067822e013c2ea80f90d1204bc03380af0149025e059814b017602cc04b80ab1df248147199259121102ee05980bf004e02ea05fc0b3012e02ac0cd82c7016e02ec5bc8f0d03d606840be825d1102433c77e8372817702cc04f88dc81573ab405540b79d5a3c2405a921f1e6d02d6170801d002215047a8805d033605dc81980d08167027404b40ada40a01c44c5405d85c20b54177805c813b026c53640998132296a04dc0250059025e04d8097013902ae0508f36812f026c04b809f03a1028613e8c76813f38cc2df8e050299025e04d809f1d5a2de40f58cc7038a025c0e88edd18fe3bf204fc09b013b0094104409b895a01ce04d80730411026e00682088133010c01b40959b4e0392043c2750436084a037c18f00dd01c67848cb703960e44107406f831a244a036c03714b501ae83e84c520ca0a0c5f88e5d24be3b3a034c03714a1017674d823100960172031c38d1e920e2a01bc03714da016e0dd814280b332cc23f8460809316ac6f340478d96366c8ca4037828e00f453640318062278c02689688063013c4a040298086296c012c02504be026c01b803100f20094014814924c6011c02485a500d240cc02c906b0fc60e4c476805b15cd01665768bc7126e1ba45e84049808e00c404d80290292498c172803700f2009403180a114722f1c0568936808f00c404d80290292498c01b8079004a011c03489c1138e26e4461823d0405011e0188079006e026c014912f00d500a604d8037006200944b180590b4a40cc0248029008a087a014c0490b4a40cc03480790a7e0f340148cad1eaa011c1c88ff318da0c9c7da8631038e072c1078aca80b3258c01b8059049e10245bf406380f202e40438f55215a3fcc1d6852301e9016604d80370062009429f801d23fa026465b8f091d1a0e440e5806d00b208f430b89da80b324dc2c68a3880931fc429f801d23fa01c201bc09b00b200c602480370062026c012853f034201745af89a3171e109c8258ad68093026c024806312fa2aca031c0630092026c01b80310342009429f805d178e1fa457140638092026c01b8031004a14fc02e806e8093018c04d803700620684012853f05c201747978049012a109c8258b7b15cd02560128ae3177a0cd41368ac91252011c51440498062026c1708f2f00c6009429f803700ba26e45bd89c08063027404a80490062027c83589a307262b5a04fcadb20b6068c4d3409d804a026c04f8095013a028683587250dfe) (ReplayFast.packedGroup 6 0xd6c00d802514b6000c00b82450f8a011c91183511535011e04b805711b100fe0128a5b007e06344748317123100fe012865314b5008600d8003002e187c2d3853d086e01e42a88ced09d215540038d89004221bc8cc8e8324fa071a010c0170c3e000c2d3853d086e3ed431c8eec8037000c2d3853d086e01e406784350636176c93a84190a0611ac29184811c49000e21b853d002e187c00180cf011601e41528a5b0b4e10642238461022600847cf85cf04523ecc149801a804310dc29e80170c3e000c067808b00f20a9452d85a70832111c23080490226193493e82a30037070c0ef80370042028406d80470035008603780908007005c30f8113086e0cac00182db1db6117c06c803e800710dc00b861f02260cac2aa853d0b4e01e4010844708be190401f8f9f0b8e173c2f285e7042e017c1c88ecb07ea0da402c8cef0006296c3e282291f6600dc14981c303be01840bc923080c3005c2d3853d086e0934383870d0e2e31342c78e231759000e00b843700f200945a0800303e62b0202cc079002e187c08985550656008422f805f07ea0da417983910b4e10dc29e8641007e173c7cf832f233e01647758229004a2d0403080e502164894560405f802e187c29e843700f2360c3908cf0807f005c30f8555007e09846c1403f9d9613cc9334021802e187c08985550a7a10dc2d3919f00f246544378d77000e4ab4635808f07ea028c85e80590042193c93e8eba80433e7c2e782c3015238147d9808480372a5419c88d8802f006c00b82a50295005e00d80170b4e10dc8cf8079000e37ac6c48021029600e61fa853d24f634841b4803f1c42153474191c10b8d008621b8deb019e008400b851f0551008600b80e68037029400b8079167a006c1228b408037029400b8079167a169c21b8021000e006c93a8419131a124c223805118010086052801700f22cf42ed80cf158a015c07d4017814a14f48cf80cb0202005c6c4802100b200e45a04059801a38840ce8d21012900e605281010042017c00b80cb086e37a429e807902d22b0401c80ee804310dc29e80170efa0d541ac812b233e01e4010846b00b2143c285875a82d310dc29e8101002e1df41978d890722042a080c1690202223c02f41698202017c06584371bd22b7c094c053012d032e21b8c73034e032a080d19f05ba0404177806c820310dc6f485a70a7a467c03c82bd000e49d420c824b096e04046578ddd2169040629e8079057a001c18984370602092c1d4919f24ea31c46f484b72169029601284ad1569023e06786430af5016623080170a7a10dc065835e807314f400b877d06b236241c885a7233e30fc3208b4100ae00e481a871b02020e0c09483af092627e420a850f0eb500e603c8a648043005c2ed8deb06b214f41aa80a500b1000e0108b41011e000c3e28169060d00862d58021002e11ec1848039096a0d02001c5ab00ae000a0b4c32f0141000e8498003065e1c6c6f58dd7070502360468f0882bf085c0864081874a02041fe8df2821b03cc10940e1821a38c2017c02f01c1056601783fe829f00bc806414d805e0aca0a1c02f04850506017843c827b00bc150413b805e0e6209ac02f065904ce017909a826300bc3dd412f805e0f4a094c02f23e9049e0178670823b00bc70b411b805e18b208cc02f191d045601782d6822300bc22d410b805e1c12083c02f0b6104160178586820300bc1c040f9805e15b207bc02f0ac903d601781b881e700bc37540f1805e16ca077c079086e0af402c835e806b044401a810a81cb0f0c1de8b36814300bc6b34091805e0402009c26704ca004a03bc077012228a4006802b0a7e28dc29591690dbe00ac006804b0a5e00440aa81591c823eac0e34091805e00342a0853f0a76050c07285b080ef00bc048800d0a7e28dc29d8541028601dc51480a113fa4a54072cc390ea203ca03bcead00ee074c69640a1805e14a437f80a081230034719800d0a7e28dc2958a29012200ac072842501d300bc70640e5805e003429f8a370a76150450480e114050246017800d0a7e28dc29d85410a521bfc05089fd1412024446340a1884a390c83380a0812300bc2a0853b0121038e63c918d1e3d037e0af815d000a3dac11540dd83363dac0ae409181221c42018c031012d036e0178528816724f402889d4815f00bc8394091866e0ce4501406180c2001c01289f91a4216fa030c2a50b4e01e403089e513ce024405789ea8123009416c89f880c300944fc82d9005e017c01289f9054a169c03c853f00c2286413b85b10db6024410b8c750142107c0ee919c80c300bc2d382a5016601841968a0280c300bc2d382a5015e018412f804481670a942d3805f0166282c0578a34816700bc01289f9054a14fc13b80b305e202b2059c02f0b4e231c467906701660ca484d40d78b5647a205fc1c71de631fc0ae40bb805e38da059c02f066a16c48b1909a814b362401c88b308be21ba050c02f061d017e02f80790142283439c812880bf02cc006805f014a028401783b7003a15042948b650d961c6422387411b960cbc182839108d2381403e405f8166003402f85490a76397a02fc02f0b6602941db8b65088e372c4e8869900be27aa052ca1f014312fc3e58e270142107c8f68fb101e2316a050c02f00f2029405980a106ba27f2052c0b3014a))) (q (q (ReplayFast.packedGroup 6 0x4e015854f001f109c074400d9e6e052a005cee3003d001e907827b1e6d000600780290002002c003802514c61cfc53d800d14ee004c01087c711a900a6016802900ca00341a18a92805b00a403280130002002c0038025005a1cfc23886a08053036c0069031152d0086025808f0029004e545800f029229f2000c00f001a004c0008a7702922a12000c00f00021ef452940018002015c00980650292031410e802100d2016c01e4021808619a45484001802600040a482fc8003003c3098013001a29d403c800100ea23541a68a6c802702ec098800f001a184c02b8a54801f003454b800f0e722922007c0ed001e004c016802502620ed2009c021019e003c0068a930096002c00380750e7e2a7c3e3839d11b6275c0098014801f003454b80cf00420034025800f0016001c1db802f156a2fc4014806d14da381439f81eb013e3d44554801b13b6320c01c402f82120086545802f004a29b400691bb00f2034401082ad04f60662010c001237601e40688021006e066c2a7804b0016001c01d85190242076c77782c5021e048c18a403b806e46ec0cd804f068a0d1c02580070a4a00ec087805303a6075418a40538096001c0b181c31ce60a740f480728077144c2878eee806f013c1a283470096001c63580e28043066c756804b0016001c0f580370332447401081d5231d00de0e98138805f296c0a58a6d001a002c003802f06a61ef4252402f801a052c5368043005e2a145438a91043a012c00380f1022a049c09d902d0dbe08d411c818907620eec2118421010e1bd2017c0791515006e059804d00aa2572006c00d003600bc2008003156a2cac02c8ab0805f006c006807f0016001c01b80750e7e2acc55a8aa1155201bc5458053089a0dec4b18a49005e00ec55889db1a420232037c07500fe003402591fd0a9e013c0b38e152376054c19788dd12c6061c04989db079a029c068405380ea111403b403780a60094536401b801a026c025801b006e01bc00580b7013901fe03f8131001a002c52d80030096006c200805d010a15340404085805a29cc02c8b5480ff0174098806f001a002c03f8a6d01033ab478481d3257d01fe02e854d14d901de025800b000e0e848a682050102425c1f780ff1f3901be03a8a5080bb0094029c13114b5003653e800d009601940a48e0f00a601bc0678a4f013639e4713802d0722152402e406f80ca0524707800b000e0344553907d01360e44016814b0e7e017608c86a080a7003403281491c1e002c00381310c260094016873f0d42046419a80f1020e0e4409986870dbe10b409f8d2100ba01bc029821280df012c003821701aa02b40b0831911b50176012802d000e04fc690841f0096169c0298d3d0235014e1398f36805b290c0678a68801b01fc006805300ca29b40a48025005a031403b8a9080a7003403f8a6314ea00940168a8304ee014c14d80f71501014e0068a63004a00b4541827714a601fc53a811114fe01e453c804b13a2014c061806f15010036076805d0112011c006405d80fe03b4025800b000e01744e88a75079a01e42a78eef1d3e01d48928dff09021cfc6f2405d80fe03b4025800b000e01940ba8a8713a60214547803d0e7e3814440805d024a256c00a80c71522045c1b288d70caa224a042c065000e05d4543804b01ad004e056819d0026065203fc07f010a298c02580db0c96019c4ac408580fe012c06d8393011602144ab408f833a38aa045c00b000e052c39f80db0726012c0578e0512c1021601b8e0514b501fe012802d01e21b7c03f905514c101fe012859714b501de079859680df168c0a6405f884e053a024cead003e067c3fb80bf0a92067c2b98f331de23cda023c01f1c0a025c029834e808b0fe41c3838b099e139c060401f8096150429f804716f2012402f806f00ba02ac03b8045171e2b1c00f8b60808b00ac9718045012d01de29589fd00ee00ac7b5406f80be01240238b790a8201fc03789fd00f201da037c05f009215040a38b5f1596412403c801f16e1017e02480471c662de42a0805f00de2812041c0b1038901fe775823e80df2424030c3c30239017e29d89f30093011c7198b790a76012c296804900c2017c5188135025223aa030c047009201e45bc8ad70252284a024c0491e7601240ac90b88093011c5bc853f009228dc030911915d5018629f8bc48093011c719853f0a820564494833d08f204ca023c0470092009459d404980de018402480250a7e0cd406d8b4d05cd01be0308049004a14fc5aa853b02b22d22030c0250a762d440238049004a2cec02fc04b0a5a0cd406d813d0d960c34173405984ee0412024c541004a298a023c0250a822cd4024804b24c614ac05c9259008d0126012852b017200c2023c1d5046d010601380eb006a051428c812c807f057c0ae403980720104097891a80730e74491402183de04da00dc00305aa0c4c14a825b0105005e77885728007005c30f85a70a7a10dc8cf8079007e01fc00184d1232a21bc6bb82f3019e139c01b82a914b600e406980210c86171c2b78e2a8007011c01f8003002e187c2d3853d086e006c02485190a3a140c3bc803714b6034c1d585b71c55006e00b861f0902006c2aa4049800601e42354047807e10dc655806c807f05940018017086e01e400d802106b600fc21b81650042) (ReplayFast.packedGroup 5 0x4e0f48f44800f003c536800b21e2000c00380230056014402a822d116e1f1c4a2400f94da002c007852b20d2071c0cd8273007d003e536800b001e0b2c79a82330026071a007ca6d20d2002e536800b03d629ac0128151006d002e0ea80030035001e12a8a1e800701b4001800f05c2007422b800b000e000c007801f1c0a0b8400e80308007003c001806d1c0a007e917801e8007002c003800f0006036c36580791676240456180bd071e2cd41d78d9f01c1000e005800700062d5408386db0016001c007809902062d62001c00f00f2002c00380030b4e036c32589851306008445c4001800203aa012c001194900860008134803b0004367401180020042007c00b1696001e007814b1d5a1fdc00e8049002e001a00ec01d001e019c0128029005e2cbc47e8020805f115c50980db13da127c4a640298296022422b8046804b2ef40a5801d001e019c00a8025000e00a4514892900c22e3a014c14b033600e2012c14b001e019c0238a29004300040a580151d5a0b84010401d801e052c03c8f0d004a011c514400f8002052c00f80070596066c007802b220e3b0472092e324be00d4075401384e603e2007c14b003e48bc71985410a762e3c5b880af0286249a005c001080229b403a801301e21b7c00592e3003207540ab80828017100403a80130a76003c2a0800b01b61c94295801f16f214fc29683f9092612f42598f2d00c6148c86880330191004e000800f080201d47568067002600740148007008a302c016c02721e205440e9917e805300742008075001e017c017802d00ce066c014803983d600de66391a5006b09cc11980f8805f00b400e805f03762812016c001003a100403a806700be003c1708089008e0fe4003849309660b1c165819b025a00b476f854d01be496c0e08034805b00b404b40178336152400b402d809a263c6798998803b0004200807500ce0b84784801d03a600440168047000e0b1c0cd80411dce09cc0af402d8002100403a801d04ae276a009c40100ea003c1708f5100262cbc035804713a603d44ef4013880201d4055819b001e0b847a88067002a017c75685312066011c00980f100521b7c77380b5042e05ec8e84013858e009c0f5801280530fe45048493028227f2010c027194a43c40f581511d62004e44090cf078e0332007c001080201d4015854f1e1a310c00e801301da011c0078a048027000420080750056310c00e92e3002600a407e8021004900a6000802b18860074786804713c90096000802b25c63b04883854f000e0b2c06e925f038203aa010c0010056310c00e8ec103be441c1d7801f02aa001c720824102e1)) (q (ReplayFast.packedGroup 3 0xc7568001000e00245bc8e33000a003403e81d5003206cc95c400994da002c0ea80191c560a1c0048217002205cc00d91b8801729b400580011d5a000c03e8a6b005a0092005c007000229b400182c705963be41428cc700f9001e0008a6d000602ac163819b000a38ac00a807d004e43c40f590cf1f7e14741f9807a800b29b416580011d5a000c5bc8e3300e201f2000ca6d1d5a00142a4819f0a7638ac00381d31e66002c16881e902fe0adc000400b8a76005c778877b1d65001e5368005033e3ab473e8ef318fe071a002ca6d1d5a002c878800f000a008c0038d1d023e004c0cc815b042e071c00dc2730219) (ReplayFast.packedGroup 0 0x17404b806d14da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28243 : (runProg 6 (evenMask 217) (s28243,get4 s28243 0) p28243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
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
  intro h2 h3 h9 h10 h11 h25 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6273 u11 11) u54 54) u75 75) u118 118)
  have u80 := (R (R (R (R Z6274 u11 11) u54 54) u75 75) u118 118)
  have u64 := (R (R (R (R Z6275 u11 11) u54 54) u75 75) u118 118)
  have u128 := (R (R (R (R Z6276 u11 11) u54 54) u75 75) u118 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s28243 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4275,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1238 96),Z7130,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2083,Z3055⟩,⟨⟨(R Z295 u69 69),Z4969,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1507 85),(R (R Z7360 u11 11) u75 75),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2273 112),Z3351⟩,⟨⟨Z654,(R (R Z6813 u54 54) u118 118),Z654,Z654⟩,⟨Z1759,Z7499,Z1759,Z1759⟩,(R u48 Z2411 48),Z3641⟩,⟨⟨(R Z985 u81 81),Z6958,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1894,(R (R Z7762 u54 54) u118 118),Z1894,Z1894⟩,(R u49 Z2698 49),Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4387,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u25 (R u10 Z1317 10) 25),Z7149,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,(R u10 Z2140 10),Z3108⟩,⟨⟨Z344,Z5614,Z344,Z344⟩,⟨(R u96 Z1559 96),(R (R (R (R Z7378 u11 11) u54 54) u75 75) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2313,Z3433⟩,⟨⟨Z706,Z6860,Z706,Z706⟩,⟨Z1809,Z7546,Z1809,Z1809⟩,(R u112 Z2478 112),Z3701⟩,⟨⟨Z1021,Z7003,Z1021,Z1021⟩,⟨Z1957,Z7794,Z1957,Z1957⟩,(R (R Z2892 u118 118) u128 128),Z3885⟩⟩,⟨⟨⟨Z188,Z4467,Z188,Z188⟩,⟨Z1395,(R (R Z7293 u11 11) u75 75),Z1395,Z1395⟩,(R Z2186 u74 74),(R Z3181 u64 64)⟩,⟨⟨Z392,Z6725,Z392,Z392⟩,⟨(R u32 Z1633 32),Z7414,(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2339,Z3498⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z6888,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨Z1843,(R (R Z7607 u54 54) u118 118),Z1843,Z1843⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨(R u85 Z1070 85),(R (R Z7022 u54 54) u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1995,Z7821,Z1995,Z1995⟩,Z2985,Z4071⟩⟩,⟨⟨⟨Z262,Z4679,Z262,Z262⟩,⟨(R u96 Z1445 96),(R (R Z7319 u11 11) u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2229,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨(R (R Z590 u11 11) u16 16),(R (R Z6777 u11 11) u75 75),(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7468,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2362 48),Z3577⟩,⟨⟨(R Z933 u81 81),(R (R Z6926 u11 11) u75 75),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1865,Z7738,Z1865,Z1865⟩,(R (R Z2651 u50 50) u51 51),Z3824⟩,⟨⟨(R u55 Z1155 55),(R (R Z7067 u11 11) u75 75),(R u55 Z1155 55),(R u55 Z1155 55)⟩,(R u48 Z2035 48),(R (R Z3025 u51 51) u57 57),Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1245 96),Z7135,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2110,(R Z3078 u64 64)⟩,⟨⟨Z300,Z5081,Z300,Z300⟩,⟨(R u32 Z1521 32),(R (R Z7364 u11 11) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2280 112),Z3372⟩,⟨⟨Z663,(R (R Z6843 u54 54) u118 118),Z663,Z663⟩,⟨Z1763,Z7525,Z1763,Z1763⟩,(R u112 Z2431 112),Z3647⟩,⟨⟨Z990,Z6965,Z990,Z990⟩,⟨(R Z1919 u69 69),Z7773,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u55 Z2796 55),Z3869⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4411,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7153 u54 54) u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u10 Z2146 10),Z3115⟩,⟨⟨(R Z349 u69 69),Z5634,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1576 32),(R (R (R (R Z7383 u11 11) u54 54) u75 75) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2319,Z3445⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z6864 u54 54) u118 118),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1814,Z7551,Z1814,Z1814⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3716⟩,⟨⟨Z1027,Z7008,Z1027,Z1027⟩,⟨(R Z1971 u118 118),Z7800,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u113 Z2930 113),Z3995⟩⟩,⟨⟨⟨Z192,Z4527,Z192,Z192⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R (R (R Z7302 u11 11) u54 54) u75 75) u118 118),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2191,Z3191⟩,⟨⟨(R Z403 u80 80),Z6739,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1645 96),Z7447,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2343,Z3505⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6894,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z7612,Z1847,Z1847⟩,(R u113 Z2605 113),Z3769⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7030 u54 54) u118 118),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2010,(R (R Z7826 u54 54) u118 118),Z2010,Z2010⟩,Z2994,Z4115⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4711,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1452 96),(R (R Z7325 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2239 u75 75),Z3319⟩,⟨⟨(R (R (R Z614 u74 74) u75 75) u80 80),Z6784,(R (R (R Z614 u74 74) u75 75) u80 80),(R (R (R Z614 u74 74) u75 75) u80 80)⟩,⟨(R (R Z1735 u2 2) u50 50),Z7478,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u112 Z2377 112),Z3595⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6933,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1869,Z7745,Z1869,Z1869⟩,Z2669,Z3830⟩,⟨⟨(R u85 Z1185 85),Z7075,(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2048 48),Z3041,Z4191⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4311,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z7139,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,Z2121,Z3086⟩,⟨⟨Z310,Z5125,Z310,Z310⟩,⟨(R u32 Z1535 32),(R (R Z7369 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2287 112),Z3380⟩,⟨⟨(R Z669 u69 69),Z6849,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7534 u54 54) u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u112 Z2435 112),Z3656⟩,⟨⟨Z999,Z6993,Z999,Z999⟩,⟨Z1924,Z7779,Z1924,Z1924⟩,(R u55 (R Z2812 u51 51) 55),Z3875⟩⟩,⟨⟨⟨Z158,Z4439,Z158,Z158⟩,⟨(R Z1359 u74 74),(R (R Z7158 u54 54) u118 118),(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2165,Z3141⟩,⟨⟨Z354,Z5820,Z354,Z354⟩,⟨(R u96 Z1601 96),(R (R (R (R Z7389 u11 11) u54 54) u75 75) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2329,Z3456⟩,⟨⟨Z738,Z6871,Z738,Z738⟩,⟨Z1819,Z7589,Z1819,Z1819⟩,(R u113 Z2512 113),Z3735⟩,⟨⟨Z1031,Z7013,Z1031,Z1031⟩,⟨(R u55 Z1980 55),Z7806,(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z2958,Z4023⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4627,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1418 32),(R (R Z7307 u11 11) u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R Z2212 u11 11),(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R (R Z6743 u54 54) u118 118),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7452,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2347,Z3528⟩,⟨⟨Z921,Z6899,Z921,Z921⟩,⟨Z1854,(R (R Z7618 u54 54) u118 118),Z1854,Z1854⟩,(R Z2626 u119 119),Z3793⟩,⟨⟨(R u85 Z1124 85),(R (R Z7058 u11 11) u75 75),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2021,(R (R Z7835 u54 54) u118 118),Z2021,Z2021⟩,Z2998,Z4131⟩⟩,⟨⟨⟨Z286,Z4727,Z286,Z286⟩,⟨Z1463,(R (R Z7330 u11 11) u75 75),Z1463,Z1463⟩,(R u48 Z2243 48),Z3323⟩,⟨⟨Z627,Z6792,Z627,Z627⟩,⟨Z1750,Z7486,Z1750,Z1750⟩,(R u112 Z2387 112),Z3615⟩,⟨⟨Z967,(R (R Z6941 u54 54) u118 118),Z967,Z967⟩,⟨Z1879,(R (R Z7749 u54 54) u118 118),Z1879,Z1879⟩,Z2675,Z3849⟩,⟨⟨(R Z1199 u119 119),Z7088,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2064 112),Z3046,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4335,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u25 Z1309 25),Z7144,(R u25 Z1309 25),(R u25 Z1309 25)⟩,Z2133,(R Z3101 u128 128)⟩,⟨⟨Z332,Z5289,Z332,Z332⟩,⟨(R u96 Z1549 96),(R (R Z7374 u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2306,Z3415⟩,⟨⟨(R u10 Z688 10),Z6854,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1798,(R (R Z7541 u54 54) u118 118),Z1798,Z1798⟩,(R u112 Z2472 112),Z3668⟩,⟨⟨Z1016,Z6999,Z1016,Z1016⟩,⟨Z1937,Z7784,Z1937,Z1937⟩,Z2885,Z3880⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4448,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 Z1371 25),(R (R Z7165 u54 54) u118 118),(R u25 Z1371 25),(R u25 Z1371 25)⟩,Z2176,(R Z3155 u117 117)⟩,⟨⟨Z365,Z6718,Z365,Z365⟩,⟨(R u96 Z1605 96),(R (R Z7396 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2334,Z3489⟩,⟨⟨Z765,(R (R Z6877 u54 54) u118 118),Z765,Z765⟩,⟨Z1828,Z7598,Z1828,Z1828⟩,(R u113 Z2551 113),Z3758⟩,⟨⟨Z1038,(R (R Z7017 u54 54) u118 118),Z1038,Z1038⟩,⟨Z1990,Z7815,Z1990,Z1990⟩,(R (R Z2970 u50 50) u57 57),Z4043⟩⟩,⟨⟨⟨Z247,Z4647,Z247,Z247⟩,⟨(R u32 Z1431 32),(R (R Z7314 u11 11) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2218,Z3250⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R (R Z6771 u11 11) u75 75),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u48 Z2352 48),Z3555⟩,⟨⟨Z928,(R (R Z6922 u11 11) u75 75),Z928,Z928⟩,⟨Z1859,(R (R Z7626 u54 54) u118 118),Z1859,Z1859⟩,Z2647,Z3820⟩,⟨⟨Z1133,(R (R Z7062 u11 11) u75 75),Z1133,Z1133⟩,⟨(R Z2027 u119 119),(R (R Z7846 u54 54) u118 118),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3018,Z4147⟩⟩,⟨⟨⟨Z291,Z4816,Z291,Z291⟩,⟨(R Z1490 u21 21),(R (R Z7355 u11 11) u75 75),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u48 Z2255 48),Z3328⟩,⟨⟨(R Z639 u9 9),Z6800,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1755,Z7494,Z1755,Z1755⟩,Z2401,Z3632⟩,⟨⟨Z980,Z6951,Z980,Z980⟩,⟨Z1887,Z7756,Z1887,Z1887⟩,Z2679,Z3856⟩,⟨⟨(R u96 Z1229 96),(R (R Z7102 u54 54) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2071 112),Z3050,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4279,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1241 96),Z7131,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2107 u9 9) u57 57),Z3067⟩,⟨⟨(R Z296 u69 69),Z4981,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1512 85),(R (R Z7361 u11 11) u75 75),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2274 112),Z3352⟩,⟨⟨Z656,Z6840,Z656,Z656⟩,⟨Z1760,Z7500,Z1760,Z1760⟩,(R u112 Z2428 112),Z3642⟩,⟨⟨(R Z986 u81 81),Z6961,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1896,Z7769,Z1896,Z1896⟩,(R u55 Z2789 55),Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4391,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u10 Z1327 10),Z7150,(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u10 Z2143 10),Z3109⟩,⟨⟨Z346,Z5625,Z346,Z346⟩,⟨(R u96 Z1560 96),(R (R Z7380 u11 11) u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2314,Z3434⟩,⟨⟨Z707,Z6861,Z707,Z707⟩,⟨Z1810,(R (R Z7547 u54 54) u118 118),Z1810,Z1810⟩,(R u112 Z2481 112),Z3703⟩,⟨⟨Z1023,(R (R Z7004 u54 54) u118 118),Z1023,Z1023⟩,⟨Z1959,Z7796,Z1959,Z1959⟩,(R u113 Z2921 113),Z3979⟩⟩,⟨⟨⟨Z189,Z4483,Z189,Z189⟩,⟨Z1404,(R (R Z7294 u11 11) u75 75),Z1404,Z1404⟩,(R Z2187 u74 74),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z398,(R (R Z6726 u54 54) u118 118),Z398,Z398⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7418 u54 54) u118 118),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2340,Z3500⟩,⟨⟨(R Z774 u80 80),Z6891,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1844,Z7609,Z1844,Z1844⟩,(R Z2574 u118 118),Z3764⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7024,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u55 Z1996 55),Z7822,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2988,Z4079⟩⟩,⟨⟨⟨Z263,Z4683,Z263,Z263⟩,⟨(R u96 Z1446 96),(R (R Z7322 u11 11) u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2232,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z611,(R (R Z6778 u11 11) u75 75),Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7469 u54 54) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2364 48),Z3589⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z6927 u11 11) u54 54) u75 75) u118 118),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1866,Z7741,Z1866,Z1866⟩,(R (R Z2652 u50 50) u51 51),Z3825⟩,⟨⟨(R u55 Z1167 55),Z7069,(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u48 Z2041 48),Z3028,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4299,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1247 96),Z7136,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2113,Z3080⟩,⟨⟨Z304,Z5117,Z304,Z304⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7365 u11 11) u54 54) u75 75) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2281 112),Z3375⟩,⟨⟨(R Z665 u69 69),Z6845,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1765,(R (R Z7526 u54 54) u118 118),Z1765,Z1765⟩,(R u112 Z2432 112),Z3649⟩,⟨⟨Z991,(R (R Z6966 u54 54) u118 118),Z991,Z991⟩,⟨(R (R Z1920 u69 69) u117 117),Z7774,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u55 Z2797 55),Z3870⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4419,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7155,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u10 Z2151 10),Z3121⟩,⟨⟨(R Z350 u69 69),Z5636,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1582 32),(R (R Z7385 u11 11) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2326,Z3446⟩,⟨⟨(R Z721 u80 80),Z6866,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1815,(R (R Z7552 u54 54) u118 118),Z1815,Z1815⟩,(R u113 Z2506 113),Z3718⟩,⟨⟨Z1028,Z7009,Z1028,Z1028⟩,⟨(R Z1974 u118 118),Z7801,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2933 113),Z3999⟩⟩,⟨⟨⟨Z193,Z4575,Z193,Z193⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z7304 u11 11) u75 75),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,Z2200,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R Z404 u80 80),Z6740,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1648 96),(R (R Z7448 u54 54) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2344,Z3506⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6895,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1848,(R (R Z7613 u54 54) u118 118),Z1848,Z1848⟩,(R u113 Z2615 113),Z3771⟩,⟨⟨Z1095,(R (R Z7053 u11 11) u75 75),Z1095,Z1095⟩,⟨Z2014,Z7830,Z2014,Z2014⟩,Z2995,Z4119⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4715,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1456 96),(R (R Z7326 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2240 u75 75),Z3320⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z6787,(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7480 u54 54) u118 118),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u112 Z2378 112),Z3596⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6936,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1870,Z7746,Z1870,Z1870⟩,Z2670,Z3842⟩,⟨⟨(R u85 Z1186 85),Z7076,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2050 48),Z3042,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4315,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R Z7140 u54 54) u118 118),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,Z2122,Z3092⟩,⟨⟨Z320,Z5156,Z320,Z320⟩,⟨(R u96 Z1546 96),(R (R Z7370 u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2295,Z3384⟩,⟨⟨(R Z670 u69 69),Z6850,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1791 u3 3) u51 51),Z7536,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u112 Z2436 112),Z3661⟩,⟨⟨Z1005,Z6995,Z1005,Z1005⟩,⟨Z1925,Z7780,Z1925,Z1925⟩,(R u55 (R Z2813 u51 51) 55),Z3876⟩⟩,⟨⟨⟨Z159,Z4440,Z159,Z159⟩,⟨Z1360,Z7161,Z1360,Z1360⟩,Z2167,Z3147⟩,⟨⟨Z356,Z5821,Z356,Z356⟩,⟨(R u96 Z1602 96),(R (R (R (R Z7390 u11 11) u54 54) u75 75) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2330,Z3460⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z6872,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1820,Z7591,Z1820,Z1820⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨Z1035,Z7014,Z1035,Z1035⟩,⟨(R u55 Z1983 55),Z7807,(R u55 Z1983 55),(R u55 Z1983 55)⟩,Z2959,Z4027⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4635,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1420 32),(R (R Z7310 u11 11) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2214 u11 11),Z3211⟩,⟨⟨(R u10 Z472 10),Z6746,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1659,Z7454,Z1659,Z1659⟩,(R u48 Z2349 48),Z3530⟩,⟨⟨Z922,Z6900,Z922,Z922⟩,⟨Z1856,Z7622,Z1856,Z1856⟩,Z2628,Z3794⟩,⟨⟨(R u85 Z1126 85),(R (R Z7059 u11 11) u75 75),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2024 u119 119),(R (R Z7836 u54 54) u118 118),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2999,Z4135⟩⟩,⟨⟨⟨Z288,Z4731,Z288,Z288⟩,⟨Z1466,(R (R Z7331 u11 11) u75 75),Z1466,Z1466⟩,(R u48 Z2247 48),Z3325⟩,⟨⟨Z628,Z6796,Z628,Z628⟩,⟨Z1751,Z7487,Z1751,Z1751⟩,(R u112 Z2388 112),Z3616⟩,⟨⟨Z968,Z6944,Z968,Z968⟩,⟨Z1880,Z7751,Z1880,Z1880⟩,Z2676,Z3852⟩,⟨⟨(R u32 Z1212 32),Z7089,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2065 112),Z3047,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4343,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u25 Z1312 25),Z7145,(R u25 Z1312 25),(R u25 Z1312 25)⟩,Z2134,(R Z3103 u128 128)⟩,⟨⟨Z333,Z5330,Z333,Z333⟩,⟨(R u96 Z1556 96),(R (R Z7375 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2308,Z3417⟩,⟨⟨(R u10 Z689 10),Z6856,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1799,Z7543,Z1799,Z1799⟩,(R u112 Z2473 112),Z3670⟩,⟨⟨Z1017,Z7000,Z1017,Z1017⟩,⟨Z1951,(R (R Z7788 u54 54) u118 118),Z1951,Z1951⟩,(R (R (R Z2887 u118 118) u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4455,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 Z1373 25),(R (R Z7166 u54 54) u118 118),(R u25 Z1373 25),(R u25 Z1373 25)⟩,Z2179,(R Z3156 u117 117)⟩,⟨⟨Z380,Z6722,Z380,Z380⟩,⟨(R u96 Z1606 96),(R (R Z7397 u11 11) u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2335,Z3493⟩,⟨⟨Z766,Z6881,Z766,Z766⟩,⟨Z1832,(R (R Z7600 u54 54) u118 118),Z1832,Z1832⟩,(R u113 Z2552 113),Z3759⟩,⟨⟨Z1039,Z7019,Z1039,Z1039⟩,⟨(R u55 Z1991 55),Z7817,(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R (R Z2971 u50 50) u57 57),Z4047⟩⟩,⟨⟨⟨Z251,Z4663,Z251,Z251⟩,⟨(R u32 Z1432 32),(R (R (R (R Z7315 u11 11) u54 54) u75 75) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2223,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z6772 u11 11) u75 75),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u48 Z2359 48),Z3559⟩,⟨⟨(R Z930 u81 81),(R (R Z6923 u11 11) u75 75),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1860,Z7733,Z1860,Z1860⟩,Z2648,Z3821⟩,⟨⟨Z1138,(R (R (R (R Z7063 u11 11) u54 54) u75 75) u118 118),Z1138,Z1138⟩,⟨(R Z2028 u119 119),(R (R Z7847 u54 54) u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R (R Z3020 u51 51) u57 57),Z4155⟩⟩,⟨⟨⟨Z292,Z4831,Z292,Z292⟩,⟨(R u85 Z1500 85),(R (R Z7356 u11 11) u75 75),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2259 48),Z3333⟩,⟨⟨(R Z640 u9 9),(R (R Z6801 u54 54) u118 118),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1756,Z7495,Z1756,Z1756⟩,(R u48 Z2402 48),Z3633⟩,⟨⟨Z981,Z6952,Z981,Z981⟩,⟨Z1891,Z7758,Z1891,Z1891⟩,Z2680,Z3859⟩,⟨⟨(R u96 Z1232 96),Z7106,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2073 112),Z3051,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4283,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1242 96),(R (R Z7132 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2108 u9 9) u57 57),(R Z3075 u64 64)⟩,⟨⟨(R Z297 u69 69),Z4987,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1515 u89 89),(R (R Z7362 u11 11) u75 75),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2275 112),Z3357⟩,⟨⟨Z657,Z6841,Z657,Z657⟩,⟨Z1761,Z7523,Z1761,Z1761⟩,(R u112 Z2429 112),Z3644⟩,⟨⟨(R Z988 u81 81),Z6962,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1897,Z7770,Z1897,Z1897⟩,(R u55 Z2790 55),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4399,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1348,Z7151,Z1348,Z1348⟩,Z2144,Z3113⟩,⟨⟨(R Z347 u69 69),Z5629,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1572,(R (R Z7381 u11 11) u75 75),Z1572,Z1572⟩,Z2315,Z3437⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6862,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1812,Z7549,Z1812,Z1812⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3704⟩,⟨⟨Z1024,Z7006,Z1024,Z1024⟩,⟨Z1963,Z7797,Z1963,Z1963⟩,(R u113 Z2924 113),Z3983⟩⟩,⟨⟨⟨Z190,Z4503,Z190,Z190⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z7297 u11 11) u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R Z2188 u74 74),(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R Z400 u80 80),(R (R Z6732 u11 11) u75 75),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1643 96),Z7422,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2341,Z3501⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z6892,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨Z1845,Z7610,Z1845,Z1845⟩,(R u113 Z2603 113),Z3765⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7028 u54 54) u118 118),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2004,(R (R Z7824 u54 54) u118 118),Z2004,Z2004⟩,Z2989,Z4107⟩⟩,⟨⟨⟨Z267,Z4691,Z267,Z267⟩,⟨(R u96 Z1450 96),(R (R Z7323 u11 11) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2237 u75 75),Z3317⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),Z6780,(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,⟨Z1712,Z7473,Z1712,Z1712⟩,(R u112 Z2375 112),Z3593⟩,⟨⟨Z936,(R (R Z6929 u11 11) u75 75),Z936,Z936⟩,⟨Z1867,Z7742,Z1867,Z1867⟩,Z2661,Z3828⟩,⟨⟨(R u85 Z1175 85),Z7072,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u48 Z2044 48),Z3033,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1250,Z7137,Z1250,Z1250⟩,Z2116,Z3081⟩,⟨⟨Z308,Z5120,Z308,Z308⟩,⟨(R u32 Z1523 32),(R (R Z7367 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2285 112),Z3376⟩,⟨⟨(R Z666 u69 69),Z6847,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1787 u3 3),Z7528,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u112 Z2433 112),Z3651⟩,⟨⟨Z992,Z6970,Z992,Z992⟩,⟨(R (R Z1922 u69 69) u117 117),Z7776,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u55 Z2807 55),Z3873⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4427,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7156,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u10 Z2156 10),(R Z3130 u57 57)⟩,⟨⟨(R Z352 u69 69),Z5637,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7386 u11 11) u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2327,Z3451⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6867,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1817,(R (R Z7558 u54 54) u118 118),Z1817,Z1817⟩,(R u113 Z2508 113),Z3719⟩,⟨⟨Z1029,Z7010,Z1029,Z1029⟩,⟨(R Z1976 u118 118),(R (R Z7803 u54 54) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u113 Z2936 113),Z4011⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4579,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z7305 u11 11) u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,Z2203,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R Z405 u80 80),Z6741,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1649 96),Z7450,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2345,Z3510⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6896 u54 54) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1852,Z7615,Z1852,Z1852⟩,(R u113 Z2616 113),Z3773⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R Z7054 u11 11) u75 75),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2016,Z7831,Z2016,Z2016⟩,Z2996,Z4123⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4719,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1457 96),(R (R (R (R Z7327 u11 11) u54 54) u75 75) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2241 u75 75),Z3321⟩,⟨⟨Z618,(R (R Z6788 u54 54) u118 118),Z618,Z618⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7481 u54 54) u118 118),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u112 Z2385 112),Z3613⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6939,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z7747,Z1871,Z1871⟩,Z2673,Z3847⟩,⟨⟨(R u85 Z1188 85),(R (R Z7077 u54 54) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 Z2058 112),Z3043,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z7142,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,Z2130,Z3098⟩,⟨⟨(R Z323 u3 3),Z5174,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1547 96),(R (R Z7371 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2302,Z3385⟩,⟨⟨Z671,(R (R Z6851 u54 54) u118 118),Z671,Z671⟩,⟨Z1796,Z7539,Z1796,Z1796⟩,(R u112 Z2437 112),Z3663⟩,⟨⟨Z1014,(R (R Z6996 u54 54) u118 118),Z1014,Z1014⟩,⟨Z1929,Z7781,Z1929,Z1929⟩,Z2840,Z3878⟩⟩,⟨⟨⟨Z160,Z4443,Z160,Z160⟩,⟨(R u25 Z1362 25),Z7162,(R u25 Z1362 25),(R u25 Z1362 25)⟩,Z2168,(R Z3152 u117 117)⟩,⟨⟨Z357,Z5835,Z357,Z357⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7391 u11 11) u54 54) u75 75) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2332,Z3463⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z6875 u54 54) u118 118),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1821,(R (R Z7592 u54 54) u118 118),Z1821,Z1821⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3741⟩,⟨⟨Z1036,Z7015,Z1036,Z1036⟩,⟨Z1988,(R (R Z7809 u54 54) u118 118),Z1988,Z1988⟩,Z2962,Z4035⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4639,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1426 32),(R (R Z7312 u11 11) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2215 u11 11),(R u55 Z3222 55)⟩,⟨⟨(R u10 Z475 10),(R (R Z6769 u11 11) u75 75),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u48 Z2350 48),Z3531⟩,⟨⟨Z925,(R (R Z6917 u11 11) u75 75),Z925,Z925⟩,⟨Z1857,(R (R Z7624 u54 54) u118 118),Z1857,Z1857⟩,Z2645,Z3799⟩,⟨⟨(R u85 Z1127 85),(R (R Z7060 u11 11) u75 75),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2025,Z7840,Z2025,Z2025⟩,Z3005,Z4139⟩⟩,⟨⟨⟨Z289,Z4737,Z289,Z289⟩,⟨(R u25 Z1473 25),(R (R Z7353 u11 11) u75 75),(R u25 Z1473 25),(R u25 Z1473 25)⟩,(R u48 Z2249 48),Z3326⟩,⟨⟨Z634,Z6798,Z634,Z634⟩,⟨Z1752,Z7491,Z1752,Z1752⟩,(R u112 Z2389 112),Z3619⟩,⟨⟨Z969,Z6945,Z969,Z969⟩,⟨Z1881,Z7752,Z1881,Z1881⟩,Z2677,Z3854⟩,⟨⟨(R u32 Z1218 32),(R (R Z7090 u54 54) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2067 112),Z3048,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u25 (R u10 Z1315 10) 25),Z7146,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,Z2135,(R Z3104 u128 128)⟩,⟨⟨Z336,Z5342,Z336,Z336⟩,⟨(R u96 Z1557 96),(R (R Z7376 u11 11) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2310,Z3418⟩,⟨⟨(R Z695 u16 16),Z6857,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1800,Z7544,Z1800,Z1800⟩,(R u112 Z2474 112),Z3697⟩,⟨⟨Z1018,Z7001,Z1018,Z1018⟩,⟨Z1954,(R (R Z7789 u54 54) u118 118),Z1954,Z1954⟩,(R (R (R Z2888 u118 118) u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨Z179,Z4459,Z179,Z179⟩,⟨(R u25 Z1375 25),Z7171,(R u25 Z1375 25),(R u25 Z1375 25)⟩,(R Z2184 u74 74),(R Z3157 u117 117)⟩,⟨⟨Z382,Z6723,Z382,Z382⟩,⟨(R u96 Z1607 96),(R (R Z7406 u54 54) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2336,Z3495⟩,⟨⟨Z770,(R (R Z6885 u11 11) u75 75),Z770,Z770⟩,⟨Z1834,Z7604,Z1834,Z1834⟩,(R u113 Z2556 113),Z3760⟩,⟨⟨Z1040,Z7020,Z1040,Z1040⟩,⟨(R u55 Z1993 55),(R (R Z7818 u54 54) u118 118),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2978,Z4051⟩⟩,⟨⟨⟨Z256,Z4667,Z256,Z256⟩,⟨(R u96 Z1440 96),(R (R Z7317 u11 11) u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2226,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R (R (R Z6774 u11 11) u54 54) u75 75) u118 118),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2360 48),Z3560⟩,⟨⟨(R Z931 u81 81),(R (R Z6924 u11 11) u75 75),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1863,Z7734,Z1863,Z1863⟩,(R (R Z2649 u50 50) u51 51),Z3822⟩,⟨⟨(R Z1147 u118 118),(R (R Z7065 u11 11) u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2029 u119 119),(R (R Z7848 u54 54) u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R (R Z3021 u51 51) u57 57),Z4163⟩⟩,⟨⟨⟨Z293,Z4880,Z293,Z293⟩,⟨(R u85 Z1501 85),(R (R (R (R Z7357 u11 11) u54 54) u75 75) u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2261 48),Z3335⟩,⟨⟨(R Z643 u9 9),Z6808,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1757,(R (R Z7496 u54 54) u118 118),Z1757,Z1757⟩,(R u48 Z2404 48),Z3637⟩,⟨⟨(R Z983 u81 81),(R (R Z6954 u54 54) u118 118),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1892,(R (R Z7760 u54 54) u118 118),Z1892,Z1892⟩,(R u55 (R u49 Z2692 49) 55),Z3860⟩,⟨⟨(R u96 Z1235 96),Z7128,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2074 112),Z3052,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4287,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1244 96),Z7134,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2109 u9 9) u57 57),(R Z3077 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4989,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1519,(R (R Z7363 u11 11) u75 75),Z1519,Z1519⟩,(R u112 Z2279 112),Z3359⟩,⟨⟨Z660,Z6842,Z660,Z660⟩,⟨Z1762,Z7524,Z1762,Z1762⟩,(R u112 Z2430 112),Z3645⟩,⟨⟨Z989,Z6964,Z989,Z989⟩,⟨Z1899,(R (R Z7771 u54 54) u118 118),Z1899,Z1899⟩,(R u55 Z2795 55),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4407,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1351,Z7152,Z1351,Z1351⟩,(R u10 Z2145 10),Z3114⟩,⟨⟨(R Z348 u69 69),Z5630,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1573 32),(R (R Z7382 u11 11) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2316,Z3439⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z6863,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1813,Z7550,Z1813,Z1813⟩,(R u49 Z2500 49),Z3706⟩,⟨⟨Z1025,Z7007,Z1025,Z1025⟩,⟨Z1968,(R (R Z7798 u54 54) u118 118),Z1968,Z1968⟩,(R u113 Z2927 113),Z3987⟩⟩,⟨⟨⟨Z191,Z4511,Z191,Z191⟩,⟨(R Z1408 u89 89),(R (R Z7298 u11 11) u75 75),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2189,Z3190⟩,⟨⟨(R Z401 u80 80),Z6738,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1644 96),Z7444,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2342,Z3503⟩,⟨⟨Z883,Z6893,Z883,Z883⟩,⟨Z1846,Z7611,Z1846,Z1846⟩,(R u113 Z2604 113),Z3767⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7029 u54 54) u118 118),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2007,(R (R Z7825 u54 54) u118 118),Z2007,Z2007⟩,Z2993,Z4111⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4699,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1451 96),(R (R Z7324 u11 11) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2238 u75 75),Z3318⟩,⟨⟨(R (R (R Z613 u74 74) u75 75) u80 80),Z6783,(R (R (R Z613 u74 74) u75 75) u80 80),(R (R (R Z613 u74 74) u75 75) u80 80)⟩,⟨(R Z1734 u2 2),(R (R Z7474 u54 54) u118 118),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u112 Z2376 112),Z3594⟩,⟨⟨Z941,(R (R Z6930 u11 11) u75 75),Z941,Z941⟩,⟨Z1868,(R (R Z7743 u54 54) u118 118),Z1868,Z1868⟩,Z2668,Z3829⟩,⟨⟨(R u85 Z1177 85),Z7073,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u48 Z2047 48),Z3035,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4307,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u25 Z1255 25),Z7138,(R u25 Z1255 25),(R u25 Z1255 25)⟩,Z2119,Z3082⟩,⟨⟨Z309,Z5123,Z309,Z309⟩,⟨(R u32 Z1531 32),(R (R Z7368 u11 11) u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2286 112),Z3378⟩,⟨⟨(R Z668 u69 69),Z6848,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1788 u3 3) u51 51),Z7532,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 Z2434 112),Z3654⟩,⟨⟨Z993,Z6992,Z993,Z993⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7777 u54 54) u118 118),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u55 (R Z2810 u51 51) 55),Z3874⟩⟩,⟨⟨⟨Z141,Z4435,Z141,Z141⟩,⟨(R (R Z1358 u74 74) u89 89),Z7157,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2164,(R Z3131 u57 57)⟩,⟨⟨Z353,Z5770,Z353,Z353⟩,⟨(R u96 Z1600 96),(R (R Z7387 u11 11) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2328,Z3452⟩,⟨⟨Z724,(R (R Z6869 u54 54) u118 118),Z724,Z724⟩,⟨Z1818,(R (R Z7560 u54 54) u118 118),Z1818,Z1818⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨Z1030,(R (R Z7011 u54 54) u118 118),Z1030,Z1030⟩,⟨Z1977,Z7805,Z1977,Z1977⟩,Z2946,Z4019⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4623,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1413,(R (R Z7306 u11 11) u75 75),Z1413,Z1413⟩,Z2210,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u65 Z450 65),Z6742,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1652 96),Z7451,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2346,Z3515⟩,⟨⟨Z920,Z6898,Z920,Z920⟩,⟨Z1853,Z7617,Z1853,Z1853⟩,(R u113 Z2617 113),Z3774⟩,⟨⟨(R u85 Z1122 85),(R (R Z7055 u11 11) u75 75),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2018,(R (R Z7834 u54 54) u118 118),Z2018,Z2018⟩,Z2997,Z4127⟩⟩,⟨⟨⟨Z285,Z4723,Z285,Z285⟩,⟨(R u96 Z1458 96),(R (R Z7329 u11 11) u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2242,Z3322⟩,⟨⟨Z626,Z6790,Z626,Z626⟩,⟨Z1749,(R (R Z7482 u54 54) u118 118),Z1749,Z1749⟩,(R u112 Z2386 112),Z3614⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6940,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1874,Z7748,Z1874,Z1874⟩,Z2674,Z3848⟩,⟨⟨Z1191,Z7087,Z1191,Z1191⟩,(R u112 Z2061 112),Z3044,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z7143,Z1307,Z1307⟩,Z2131,(R Z3099 u128 128)⟩,⟨⟨(R Z326 u3 3),Z5175,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1548 96),(R (R (R (R Z7372 u11 11) u54 54) u75 75) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2304,Z3412⟩,⟨⟨(R u10 Z676 10),Z6853,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1797,Z7540,Z1797,Z1797⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3665⟩,⟨⟨Z1015,Z6998,Z1015,Z1015⟩,⟨Z1931,(R (R Z7782 u54 54) u118 118),Z1931,Z1931⟩,(R (R Z2866 u54 54) u64 64),Z3879⟩⟩,⟨⟨⟨Z161,Z4444,Z161,Z161⟩,⟨(R u25 Z1364 25),(R (R Z7164 u54 54) u118 118),(R u25 Z1364 25),(R u25 Z1364 25)⟩,Z2170,(R Z3153 u117 117)⟩,⟨⟨Z359,Z6713,Z359,Z359⟩,⟨(R u96 Z1604 96),(R (R Z7395 u11 11) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2333,Z3488⟩,⟨⟨Z764,(R (R Z6876 u54 54) u118 118),Z764,Z764⟩,⟨Z1822,Z7597,Z1822,Z1822⟩,(R u113 Z2550 113),Z3756⟩,⟨⟨Z1037,Z7016,Z1037,Z1037⟩,⟨(R u55 Z1989 55),(R (R Z7810 u54 54) u118 118),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2965,Z4039⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4643,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1430 32),(R (R Z7313 u11 11) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2217,(R Z3234 u64 64)⟩,⟨⟨(R u10 Z478 10),(R (R Z6770 u11 11) u75 75),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7456 u54 54) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u48 Z2351 48),Z3553⟩,⟨⟨Z927,(R (R Z6919 u11 11) u75 75),Z927,Z927⟩,⟨Z1858,(R (R Z7625 u54 54) u118 118),Z1858,Z1858⟩,Z2646,Z3800⟩,⟨⟨(R u85 Z1129 85),(R (R Z7061 u11 11) u75 75),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2026 u119 119),Z7842,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3009,Z4143⟩⟩,⟨⟨⟨Z290,Z4785,Z290,Z290⟩,⟨(R u25 Z1485 25),(R (R Z7354 u11 11) u75 75),(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R u48 Z2253 48),Z3327⟩,⟨⟨Z638,Z6799,Z638,Z638⟩,⟨Z1753,Z7493,Z1753,Z1753⟩,(R u112 Z2390 112),Z3620⟩,⟨⟨Z979,Z6946,Z979,Z979⟩,⟨Z1885,(R (R Z7754 u54 54) u118 118),Z1885,Z1885⟩,Z2678,Z3855⟩,⟨⟨(R u32 Z1219 32),Z7100,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2070 112),Z3049,Z4243⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4383,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u25 Z1316 25),(R (R Z7147 u54 54) u118 118),(R u25 Z1316 25),(R u25 Z1316 25)⟩,Z2136,Z3105⟩,⟨⟨Z343,Z5610,Z343,Z343⟩,⟨(R u96 Z1558 96),(R (R Z7377 u11 11) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2312,Z3420⟩,⟨⟨Z705,(R (R Z6858 u54 54) u118 118),Z705,Z705⟩,⟨Z1808,Z7545,Z1808,Z1808⟩,(R u112 Z2477 112),Z3699⟩,⟨⟨Z1019,Z7002,Z1019,Z1019⟩,⟨Z1955,(R (R Z7790 u54 54) u118 118),Z1955,Z1955⟩,(R (R (R Z2890 u118 118) u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨Z186,Z4463,Z186,Z186⟩,⟨(R Z1385 u11 11),Z7172,(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R Z2185 u74 74),Z3158⟩,⟨⟨Z386,Z6724,Z386,Z386⟩,⟨(R u96 Z1608 96),Z7413,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2338,Z3496⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z6886,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1839,Z7605,Z1839,Z1839⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨Z1041,Z7021,Z1041,Z1041⟩,⟨(R u55 Z1994 55),Z7820,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z2984,Z4067⟩⟩,⟨⟨⟨Z261,Z4671,Z261,Z261⟩,⟨(R u96 Z1444 96),(R (R Z7318 u11 11) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2227,(R Z3260 u128 128)⟩,⟨⟨Z565,(R (R Z6776 u11 11) u75 75),Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7463 u54 54) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2361 48),Z3561⟩,⟨⟨(R Z932 u81 81),(R (R Z6925 u11 11) u75 75),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1864,(R (R Z7736 u54 54) u118 118),Z1864,Z1864⟩,(R (R Z2650 u50 50) u51 51),Z3823⟩,⟨⟨Z1148,(R (R Z7066 u11 11) u75 75),Z1148,Z1148⟩,Z2030,(R (R Z3023 u51 51) u57 57),Z4167⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4938,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1506 85),(R (R Z7359 u11 11) u75 75),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2269 112),Z3339⟩,⟨⟨Z651,Z6811,Z651,Z651⟩,⟨Z1758,Z7498,Z1758,Z1758⟩,(R u48 Z2406 48),Z3639⟩,⟨⟨(R Z984 u81 81),Z6956,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1893,(R (R Z7761 u54 54) u118 118),Z1893,Z1893⟩,(R u55 (R u49 Z2693 49) 55),Z3861⟩,⟨⟨(R u96 Z1236 96),Z7129,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2076 112),Z3054,Z4263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28243 ok28243)
