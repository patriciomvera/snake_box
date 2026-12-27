import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s31119 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 756688304778575896) (lf 548875) (lf 548875)) (node (lf 8560118009301034107016) (lf 6715371534432717832222) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99740291233317385788735498) (lf 1107974028549603342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023667) (lf 8560172033800502018062) (lf 2023667) (lf 2023667))) (node (node (lf 95118293049477) (lf 1116988373153112110) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 7600878305864728363048) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 891820483057057825) (lf 16174948497) (lf 16174948497)) (node (lf 2072701) (lf 16509747222) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 9371765723749927010320) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 7896134305132256542774) (lf 16980091037) (lf 16980091037)) (node (lf 14832853147) (lf 7453178234893030866952) (lf 14832853147) (lf 14832853147)) (node (lf 3162395) (lf 891802893958037540) (lf 3162395) (lf 3162395))) (node (node (lf 270353) (lf 9371909843336049639448) (lf 270353) (lf 270353)) (node (lf 1026932878649892996) (lf 88519813898248) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1777873) (lf 738667312487628812) (lf 1777873) (lf 1777873)) (node (lf 3408225) (lf 127556905664586) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 756690503801831452) (lf 11208351879) (lf 11208351879)) (node (lf 1548461) (lf 7896017198347805163550) (lf 1548461) (lf 1548461)) (node (lf 121509793849541) (lf 135250735710230) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905775538391) (lf 135249460641806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43433863667727) (lf 918844280247222339) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 9150512894450206359592) (lf 3825655849) (lf 3825655849)) (node (lf 133055538446482) (lf 1157536168196784198) (lf 133055538446482) (lf 133055538446482)) (node (lf 2105599) (lf 8560036932408750424090) (lf 2105599) (lf 2105599))) (node (node (lf 50031738740763) (lf 7379400274593406222360) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 9371846811632964010042) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7453367386077380771848) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 8560172046994641551398) (lf 3309863) (lf 3309863))) (node (node (lf 810742502202318980) (lf 7895918118056491204636) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393151111) (lf 1157533965012746248) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 108861046964236) (lf 15369543845) (lf 15369543845)) (lf 3408241))) (node (node (node (lf 92918464454789) (lf 783713201077731358) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288703017) (lf 9150422816960100646942) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 88521021751322) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 882795691481792534) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 927837190414786694) (lf 1144050653250650179) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622825) (lf 9150485876150976970798) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 1157562556744679498) (lf 16577667287) (lf 16577667287)) (node (lf 3416479) (lf 9224263834251578359834) (lf 3416479) (lf 3416479))) (node (node (lf 981886983818403986) (lf 6715371531134182948888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105535) (lf 9371927884122838220872) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 5682236762817187397644) (lf 8523604059) (lf 8523604059)) (node (lf 3375425) (lf 135251071254566) (lf 3375425) (lf 3375425))) (node (node (lf 127005875364007) (lf 6715425576528734748700) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135164195684672269221896) (lf 747686058225090572) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 738668406630432782) (lf 136904835899593) (lf 136904835899593)) (lf 3473785))) (node (node (node (lf 5033385995) (lf 819747495654899752) (lf 5033385995) (lf 5033385995)) (node (lf 168229171806260) (lf 9371927861033094037534) (lf 168229171806260) (lf 168229171806260)) (node (lf 5436465169) (lf 1157560355171254308) (lf 5436465169) (lf 5436465169)) (node (lf 68727731871803) (lf 1044942872669356054) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1269907) (lf 6862900443329807499280) (lf 1269907) (lf 1269907)) (node (lf 4094124077) (lf 9150512901047276126260) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 5239505895649074839560) (lf 14564384969) (lf 14564384969)) (node (lf 3457297) (lf 7305658340891777351716) (lf 3457297) (lf 3457297))) (node (node (lf 52228882915351) (lf 7896026202248525037592) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 9372062995410194464846) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1107962482066112524) (lf 17114587295) (lf 17114587295)) (node (lf 3342663) (lf 9076843027138708570180) (lf 3342663) (lf 3342663))) (node (node (lf 92919941079177) (lf 9297996768450533867548) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 88520215674894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16174915757) (lf 6125057700878335901710) (lf 16174915757) (lf 16174915757)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 837753098071392280) (lf 1204359) (lf 1204359)) (node (lf 1425580) (lf 7895963155152276619294) (lf 1425580) (lf 1425580)) (node (lf 14631403723) (lf 141298250317846) (lf 14631403723) (lf 14631403723)) (node (lf 66528305913909) (lf 108861181181966) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907479523460) (lf 1116991671687995444) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7986405415) (lf 9371765736944066543656) (lf 7986405415) (lf 7986405415)) (node (lf 14430150803) (lf 909834887673495620) (lf 14430150803) (lf 14430150803)) (node (lf 1153060609606779068) (lf 6125057707475405668378) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 118759605141657) (lf 8043681215233716191248) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228341791) (lf 9150548930943806783542) (lf 4228341791) (lf 4228341791)) (node (lf 14967070875) (lf 9076491713382424199176) (lf 14967070875) (lf 14967070875)) (node (lf 3293467) (lf 909817292467552292) (lf 3293467) (lf 3293467))) (node (node (lf 1319057) (lf 9372026936926361485336) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 725156514947497992) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 7453232280287582666764) (lf 1712289) (lf 1712289)) (node (lf 3514795) (lf 137452510462026) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 837755297094647836) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 7600878300367170224158) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 747686059164614682) (lf 121509793849485) (lf 121509793849485)) (node (lf 140204444672183) (lf 9224480000436622770190) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961593105864873598986) (lf 963882476215304259) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639541) (lf 9298239969427482083368) (lf 8120639541) (lf 8120639541)) (node (lf 6241820741) (lf 17248600134) (lf 6241820741) (lf 6241820741)) (node (lf 3162371) (lf 7305793443383040573466) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426366930954) (lf 6198817661073102192664) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325151) (lf 9150566947541339553850) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 8560181037701221892104) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 9224254833649393369126) (lf 3391789) (lf 3391789))) (node (node (lf 1026919682631049348) (lf 9297870667660967264284) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035941177416278150) (lf 10805641224) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781959) (lf 111060070252556) (lf 16577781959) (lf 16577781959)) (lf 3506545))) (node (node (node (lf 110512261243017) (lf 900806791725080606) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703057) (lf 7896107270340352737310) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 747687708901818404) (lf 122609439695047) (lf 122609439695047)) (node (lf 136904835801273) (lf 11006148630) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9346855575561) (lf 7379382255796850196496) (lf 9346855575561) (lf 9346855575561)) (node (lf 8254890043) (lf 9150666020136072118318) (lf 8254890043) (lf 8254890043)) (node (lf 16577650887) (lf 127554154299496) (lf 16577650887) (lf 16577650887)) (node (lf 3547567) (lf 9076707896060143026202) (lf 3547567) (lf 3547567))) (node (node (lf 6241624093) (lf 9297915701458217795608) (lf 6241624093) (lf 6241624093)) (node (lf 2105533) (lf 9372062992111659581512) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 7453124193896525578252) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 9224480013630762303526) (lf 3506497) (lf 3506497))) (node (node (lf 1035923583082487942) (lf 8043591149838238384156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 891801246301208588) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789159081) (lf 1044913185855029262) (lf 132506789159081) (lf 132506789159081)) (lf 3277179))) (node (node (node (lf 24740957921293) (lf 954855485616971816) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 7600842277067709333544) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1157532867514368038) (lf 7583965257) (lf 7583965257)) (node (lf 67627146502203) (lf 1126007667169984534) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 5704687645) (lf 8855148803294062952464) (lf 5704687645) (lf 5704687645)) (node (lf 4094009373) (lf 9150548929844295155764) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 630578722407284744) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 747687705881919524) (lf 3277077) (lf 3277077))) (node (node (lf 52228882882575) (lf 7379535382582227583000) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463588810818) (lf 9150666042126304673878) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 761937) (lf 7305604284502109274124) (lf 761937) (lf 761937)) (node (lf 3539273) (lf 1107993268392460356) (lf 3539273) (lf 3539273))) (node (node (lf 101716168335497) (lf 8043708243428550230044) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 1157515273717448718) (lf 1663051) (lf 1663051)) (node (lf 16980222125) (lf 8560027918612425900046) (lf 16980222125) (lf 16980222125)) (lf 756683906732064784)))) (node (node (node (node (lf 13221568645) (lf 954846689523949592) (lf 13221568645) (lf 13221568645)) (node (lf 11068316686594672459788) (lf 6641611579735509680158) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 51132458688581) (lf 108862456250390) (lf 51132458688581) (lf 51132458688581)) (node (lf 1675407238955171892) (lf 111060204470286) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 918828892453707908) (lf 954863182198366262) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669479) (lf 9150422822457658785832) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309248215) (lf 13154656324) (lf 16309248215) (lf 16309248215)) (node (lf 1153061709118619870) (lf 8560027925209495666714) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 17044376608779) (lf 9371873810140984098832) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228243487) (lf 9372026953419035902006) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 7453223270889304653832) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178789) (lf 1044925281288912932) (lf 3178789) (lf 3178789))) (node (node (lf 160532187643941) (lf 6346391615862070296604) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757849154) (lf 88519813021704) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990885) (lf 9076545758776975998988) (lf 1990885) (lf 1990885)) (node (lf 3228003) (lf 135255500439656) (lf 3228003) (lf 3228003)))) (node (node (node (lf 40134926082057) (lf 954848888547205148) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 9371765731446508404766) (lf 11879702671) (lf 11879702671)) (node (lf 14027432077) (lf 1044919782924886042) (lf 14027432077) (lf 14027432077)) (node (lf 140204310323383) (lf 891797393312530454) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 113810124972175) (lf 963883575726948419) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 9372080988917983051816) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 1126008769299300422) (lf 14832804037) (lf 14832804037)) (node (lf 3227907) (lf 882790197145141274) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 7379409281792660979736) (lf 120407060603027) (lf 120407060603027)) (node (lf 499769) (lf 9298239979323086733370) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 909801899304763400) (lf 14832804045) (lf 14832804045)) (node (lf 3162419) (lf 9076689888258703278118) (lf 3162419) (lf 3162419))) (node (node (lf 161631296618535) (lf 7379454319987958022172) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964805) (lf 1107974028146950152) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 1044912087149379596) (lf 1908841) (lf 1908841)) (lf 3342709))) (node (node (node (lf 7379454317793297612932) (lf 963857187447791646) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686383) (lf 7896134291938117009438) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728646) (lf 1157536165915082788) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9445854497302006923448) (lf 882796790993436694) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 82209907429036952849055752) (lf 6198808649475800924176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107355) (lf 7896026217641687826484) (lf 12685107355) (lf 12685107355)) (node (lf 8120901719) (lf 1157562558757945448) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 9224416956638909235226) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413228684) (lf 7600842268271616311320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1450145) (lf 9372081008709192351820) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 9076437672385918910476) (lf 14967070927) (lf 14967070927)) (node (lf 3195205) (lf 891820486144081988) (lf 3195205) (lf 3195205))) (node (node (lf 22542605918217) (lf 9150404801462079504412) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 10805673996) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 6051225688587089690638) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3416479))) (node (node (node (lf 9887652997286160605194) (lf 963864884029186092) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094074917) (lf 7379508369780556333096) (lf 4094074917) (lf 4094074917)) (node (lf 14027448521) (lf 1157552658723962918) (lf 14027448521) (lf 14027448521)) (node (lf 139105067229371) (lf 1044946171204288534) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 30238650343447) (lf 6715398548333900709904) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 9372026952319524274228) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 7453124191697502322696) (lf 16711884953) (lf 16711884953)) (node (lf 3227927) (lf 7453367401470543560740) (lf 3227927) (lf 3227927))) (node (node (lf 999887088878043278) (lf 7896107267041817853976) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 112713432342661) (lf 9298239996915272777818) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827033) (lf 693631316213841932) (lf 1827033) (lf 1827033)) (node (lf 3342667) (lf 9224281872839343685702) (lf 3342667) (lf 3342667))) (node (node (lf 128104984289445) (lf 9150566931048665137180) (lf 128104984289445) (lf 128104984289445)) (node (lf 50032947060747) (lf 891801246435426318) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554572898476) (lf 9224110705267177717774) (lf 138554572898476) (lf 138554572898476)) (lf 918813493921603600)))) (node (node (node (node (lf 882795696314450053) (lf 1116976278525206552) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12684992677) (lf 8043564129339985739806) (lf 12684992677) (lf 12684992677)) (node (lf 12249052440094493409292) (lf 1318934) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528440148023) (lf 1044913186661007374) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 25839664226315) (lf 918836583665786938) (lf 25839664226315) (lf 25839664226315)) (node (lf 135252682408119) (lf 8043681228427855724584) (lf 135252682408119) (lf 135252682408119)) (node (lf 133055538446548) (lf 1107993271278157892) (lf 133055538446548) (lf 133055538446548)) (node (lf 1056895) (lf 9224110711864247484442) (lf 1056895) (lf 1056895))) (node (node (lf 50029725442059) (lf 6198808653873847435288) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325103) (lf 8043681238323460374586) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 7453232278088559411208) (lf 8389369947) (lf 8389369947)) (node (lf 3326245) (lf 135250937036836) (lf 3326245) (lf 3326245))) (node (node (lf 125905692598437) (lf 7379409283991684235292) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 1157516372826439688) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 107761535320076) (lf 15638241477) (lf 15638241477)) (node (lf 3211625) (lf 16778215540) (lf 3211625) (lf 3211625)))) (node (node (node (lf 84122371432583) (lf 1116978477548462108) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105872015) (lf 7822257243650597011486) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 10335035418) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9372063017957968232630) (lf 84670180179990) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 113811198697607) (lf 1080981565829988419) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622761) (lf 7600878309163263246382) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 111061479882826) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 8560181047596826542106) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868947) (lf 7895918115857467949080) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564861) (lf 9371864833728054919240) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 135249057988616) (lf 14832738461) (lf 14832738461)) (node (lf 3326259) (lf 9076707902657212792870) (lf 3326259) (lf 3326259))) (node (node (lf 96218610196615) (lf 8043555121041219354652) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 88520081457164) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 137448349712396) (lf 66527500509225) (lf 66527500509225)) (lf 3375481))) (node (node (node (lf 1812045835) (lf 1134993975838007326) (lf 1812045835) (lf 1812045835)) (node (lf 11879653521) (lf 8043744273325080887326) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378695822) (lf 17248321572) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827377979483) (lf 91267250044950) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6493974569610265067656) (lf 8043483056850111528976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16845856923) (lf 7896107282434980642868) (lf 16845856923) (lf 16845856923)) (node (lf 8120901705) (lf 17248993398) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 1107970178648277018) (lf 3244303) (lf 3244303))) (node (node (lf 990895282853224588) (lf 7822230218754297856024) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 565315) (lf 9298122896727891165262) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 882782497342144524) (lf 17114587351) (lf 17114587351)) (node (lf 3342661) (lf 909834884653596740) (lf 3342661) (lf 3342661))) (node (node (lf 89464347826477860678582280) (lf 7822257242551085383708) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 1107974028415385612) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266891) (lf 8559982882616152113166) (lf 8255266891) (lf 8255266891)) (lf 3539325))) (node (node (node (lf 95117487743109) (lf 918829986596020270) (lf 95117487743109) (lf 95117487743109)) (node (lf 12617973941) (lf 8043591156435308150824) (lf 12617973941) (lf 12617973941)) (node (lf 16174948557) (lf 141298385190950) (lf 16174948557) (lf 16174948557)) (node (lf 1144052860663513274) (lf 1126010965704917014) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1252030385236410391) (lf 7379508356586416799760) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685058205) (lf 9297996782744185028662) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 1044909887320145928) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408153) (lf 9076680879959936892964) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 8043735262827291246616) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 9298276037806919712880) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810649) (lf 7305649320498383061004) (lf 1810649) (lf 1810649)) (node (lf 3424599) (lf 135253218738246) (lf 3424599) (lf 3424599))) (node (node (lf 8560118009301034123428) (lf 9372026939125384740892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99740291233317385855918146) (lf 10805690382) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161131920359472) (lf 9076545759876487626766) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 1116971880478695440))))) (node (node (node (node (node (lf 17314627594) (lf 783709902542848024) (lf 17314627594) (lf 17314627594)) (node (lf 12550791341) (lf 6862945487022662680606) (lf 12550791341) (lf 12550791341)) (node (lf 120410416455883) (lf 1125988427059118094) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056435) (lf 107761669537806) (lf 2056435) (lf 2056435))) (node (node (lf 112710479093893) (lf 1144009971319988270) (lf 112710479093893) (lf 112710479093893)) (node (lf 7986421815) (lf 7896026211044618059816) (lf 7986421815) (lf 7986421815)) (node (lf 8855378520966094717072) (lf 891820489163980868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727732084797) (lf 16778215446) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910025) (lf 7896044212248988041232) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 9150512902146787754038) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 8559982879317617229832) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 9076689887159191650340) (lf 3195163) (lf 3195163))) (node (node (lf 1319071) (lf 8855419023669752184856) (lf 1319071) (lf 1319071)) (node (lf 1026937276696404100) (lf 88520082333708) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105561) (lf 9076536751577721241612) (lf 2105561) (lf 2105561)) (node (lf 3440993) (lf 1044946172009840714) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 783712101566103580) (lf 13355835527) (lf 13355835527)) (node (lf 1417357) (lf 8043591150937750011934) (lf 1417357) (lf 1417357)) (node (lf 13758980293) (lf 141303753916438) (lf 13758980293) (lf 13758980293)) (node (lf 136905775538359) (lf 137448483930126) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9961448981879765196810) (lf 963880277192015939) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825655833) (lf 9371909852132142661672) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 1044943976006484038) (lf 1744981) (lf 1744981)) (node (lf 2105597) (lf 91269800181786) (lf 2105597) (lf 2105597))) (node (node (lf 50031738707979) (lf 7526974227183351070744) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325175) (lf 8043699252721969889338) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 8560172030501967134728) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 107763280150566) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631073957) (lf 8043492070646436053020) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127007486173319) (lf 909815644542287880) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577798375) (lf 891789699818504204) (lf 16577798375) (lf 16577798375)) (lf 3441009))) (node (node (node (lf 110512261111941) (lf 810734798842003486) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288702993) (lf 9297996769550045495326) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 141297579884570) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445145505848) (lf 891802890870751254) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 927837191354318991) (lf 5829855753602429288464) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 8855364992568851546158) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 15570575464) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 8560199061995336056858) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621714) (lf 7379454317788934766616) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548473) (lf 9298239987019668127816) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 6051171644292049518604) (lf 6376087583) (lf 6376087583)) (node (lf 3408193) (lf 137450094542886) (lf 3408193) (lf 3408193))) (node (node (lf 127005338427527) (lf 6862999529118679597084) (lf 127005338427527) (lf 127005338427527)) (node (lf 99135754527527676485877768) (lf 1157516373094875148) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 747675606019391502) (lf 128108474212521) (lf 128108474212521)) (lf 3506553))) (node (node (node (lf 1155085) (lf 900812289283219496) (lf 1155085) (lf 1155085)) (node (lf 20535754804) (lf 9372026940224896368670) (lf 20535754804) (lf 20535754804)) (node (lf 5436448841) (lf 1125990077601628196) (lf 5436448841) (lf 5436448841)) (node (lf 69827243630683) (lf 13153894422) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 3557007385) (lf 7379409277394614468624) (lf 3557007385) (lf 3557007385)) (node (lf 4094124061) (lf 8043735278220454035508) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 6124949611188743929864) (lf 16711885015) (lf 16711885015)) (node (lf 3490065) (lf 7453232293481722200100) (lf 3490065) (lf 3490065))) (node (node (lf 34636696870927) (lf 8043600154838469885976) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953868503918762827842) (lf 9372081009808703979598) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 778333) (lf 6051225687487578062860) (lf 778333) (lf 778333)) (node (lf 3424585) (lf 13154287684) (lf 3424585) (lf 3424585))) (node (node (lf 128104447402149) (lf 9371783744745506291740) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 141296773808142) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980418765) (lf 7231862345302922264590) (lf 16980418765) (lf 16980418765)) (lf 684626312694005776)))) (node (node (node (node (lf 9798992004) (lf 900803493190197272) (lf 9798992004) (lf 9798992004)) (node (lf 1523884) (lf 8043537107742221467678) (lf 1523884) (lf 1523884)) (node (lf 14631420107) (lf 91270269943830) (lf 14631420107) (lf 14631420107)) (node (lf 68727329169461) (lf 891790799330131982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918820095555379332) (lf 900819985864613942) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7986405399) (lf 7379535391378320605224) (lf 7986405399) (lf 7986405399)) (node (lf 16309248213) (lf 1157536168062566468) (lf 16309248213) (lf 16309248213)) (node (lf 69827243728959) (lf 7231862351899992031258) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 972878685320454280) (lf 9150485859658302554128) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 9298122883533751631926) (lf 8523341883) (lf 8523341883)) (node (lf 16846119115) (lf 9224065665972369047560) (lf 16846119115) (lf 16846119115)) (node (lf 3391773) (lf 9076707901557701165092) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 9298275989428408090648) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419458) (lf 1157502079175065608) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9445732885817342951584) (lf 8560036924712169029644) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539297) (lf 1107996566927343690) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 900805692213452828) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 7896026205547059920926) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 882794047985975322) (lf 13758980237) (lf 13758980237)) (node (lf 136905775308983) (lf 738675003700232214) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 87420906365063) (lf 981896874993221699) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825541145) (lf 9372026945722454507560) (lf 3825541145) (lf 3825541145)) (node (lf 7852499029) (lf 108862456627270) (lf 7852499029) (lf 7852499029)) (node (lf 3187075) (lf 7453367395972985421850) (lf 3187075) (lf 3187075))) (node (node (lf 10404369013426501148682) (lf 6641539518842936737816) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516157) (lf 9298140900131284402234) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 108860778528776) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 7453376409769309945894) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 17248092168) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 909804098328018956) (lf 16577781927) (lf 16577781927)) (lf 3539313))) (node (node (node (lf 6198790635083801870468) (lf 918821190502998046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702701) (lf 8043681222930297585694) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 882795697723179044) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315186392) (lf 90167738400790) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 82208726765350394861289480) (lf 7526956208386795044880) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 67624193450011) (lf 9372026949020989390894) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068487) (lf 141302814376040) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 127553684439066) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 7527046284777389129752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9372081006510169096264) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 8559928838321111941132) (lf 6375989279) (lf 6375989279)) (node (lf 3522881) (lf 7453376426261984362564) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981128999046) (lf 7379517370382741323804) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 909815644810723340) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 9529638926) (lf 136904835670185) (lf 136904835670185)) (lf 3309947))) (node (node (node (lf 42333143965709) (lf 963862685005930536) (lf 42333143965709) (lf 42333143965709)) (node (lf 434213) (lf 8855220874082240544808) (lf 434213) (lf 434213)) (node (lf 5436416017) (lf 891803996489564198) (lf 5436416017) (lf 5436416017)) (node (lf 13946306041455445884986) (lf 909835981346619414) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 151736094523416) (lf 6641584550441164013584) (lf 151736094523416) (lf 151736094523416)) (node (lf 8389107757) (lf 8855419039062914973748) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 9076428662987640897544) (lf 14564368537) (lf 14564368537)) (node (lf 3293461) (lf 9076545771971115532324) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550798350) (lf 8043618169236979400728) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857246274) (lf 9372026971011221946454) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1056849) (lf 7453178237092054122508) (lf 1056849) (lf 1056849)) (node (lf 3195211) (lf 111063962566726) (lf 3195211) (lf 3195211))) (node (node (lf 128105521160359) (lf 8043735265026314502172) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081294923) (lf 747686058359308302) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573095116) (lf 90169483231246) (lf 138554573095116) (lf 138554573095116)) (lf 783705504496336912)))) (node (node (node (node (lf 11074117765) (lf 963853888912908312) (lf 11074117765) (lf 11074117765)) (node (lf 1351112876781576204) (lf 6715398556030482104350) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 42336231399437) (lf 111061479538710) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 909805197839646734) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582788) (lf 963870381587324982) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135802505322663) (lf 9297996775047603634216) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698602643) (lf 17248583748) (lf 14698602643) (lf 14698602643)) (node (lf 1153061709118423230) (lf 90170288537626) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 9298276005921082507318) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 90169080578056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195173) (lf 9076843009546522525732) (lf 3195173) (lf 3195173))) (node (node (lf 160532187676709) (lf 6641539521041959993372) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393167559) (lf 725164211529007112) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 7305793435686459179020) (lf 1990887) (lf 1990887)) (node (lf 3260771) (lf 137454523727976) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1188989885655154697) (lf 963856087936163868) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12819226791) (lf 7379535385880762466334) (lf 12819226791) (lf 12819226791)) (node (lf 14832738501) (lf 1044923634571608090) (lf 14832738501) (lf 14832738501)) (node (lf 140204310192311) (lf 909811792090447894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 113811198713999) (lf 963886874261880899) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 9150404810258172526636) (lf 12416639145) (lf 12416639145)) (node (lf 120960776315076) (lf 1157552661139882058) (lf 120960776315076) (lf 120960776315076)) (node (lf 3252619) (lf 9076680874462378754074) (lf 3252619) (lf 3252619))) (node (node (lf 120409073885339) (lf 7526983234382605828120) (lf 120409073885339) (lf 120409073885339)) (node (lf 499761) (lf 9298276008120105762874) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 9076707886164538376200) (lf 16980353237) (lf 16980353237)) (node (lf 3195187) (lf 8560199068592405823526) (lf 3195187) (lf 3195187))) (node (node (lf 161631833489447) (lf 8043537106642709839900) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259987013) (lf 1125988426656464904) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9076842996352382992396) (lf 66528037642313) (lf 66528037642313)) (lf 3211639))) (node (node (node (lf 7379454317793767399558) (lf 981871586225709086) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686313) (lf 8855364983772758523934) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 1044925284308811812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058409375531192) (lf 891803990382395414) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 79724190736521) (lf 6715317483540607893520) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873339) (lf 9371765743541136310324) (lf 16845873339) (lf 16845873339)) (node (lf 5973401625) (lf 1319028) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 10335715354) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 6715425574329711493144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105521) (lf 8043744299713359953998) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 693631310174011404) (lf 17114587355) (lf 17114587355)) (node (lf 3227973) (lf 9224263857341322543172) (lf 3227973) (lf 3227973))) (node (node (lf 57727112241189) (lf 9371765730346996776988) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 17248124940) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150634525732254580904) (lf 7231817309306648477710) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441021))) (node (node (node (lf 9887797112474236461066) (lf 810743594935025710) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7852171301) (lf 7527082322370501181480) (lf 7852171301) (lf 7852171301)) (node (lf 16174948559) (lf 11141390374) (lf 16174948559) (lf 16174948559)) (node (lf 139105067032763) (lf 13556596758) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47830836387863) (lf 7379481334988652527632) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 9298276004821570879540) (lf 12685107357) (lf 12685107357)) (node (lf 9150562459341049888920) (lf 8559928836122088685576) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3277079) (lf 8560172045895129923620) (lf 3277079) (lf 3277079))) (node (node (lf 999903581619609754) (lf 8043681219631762702360) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111478853765) (lf 9298276025712291807322) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 9076491715581447454732) (lf 1827025) (lf 1827025)) (node (lf 3391821) (lf 127556637229126) (lf 3391821) (lf 3391821))) (node (node (lf 101716168319113) (lf 9298140883638609985564) (lf 101716168319113) (lf 101716168319113)) (node (lf 58829040082955) (lf 909815644944941070) (lf 58829040082955) (lf 58829040082955)) (node (lf 138553767592108) (lf 7305658328797149446158) (lf 138553767592108) (lf 138553767592108)) (lf 927820693310562320)))) (node (node (node (node (lf 9597689991) (lf 1134990677303123992) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 6715425577628246376478) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 2105366) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826975031351) (lf 9076842997451894620174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25840603766799) (lf 963872580610580538) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252279746726) (lf 9371846801737359360040) (lf 135252279746726) (lf 135252279746726)) (node (lf 119861130461330) (lf 1157560357318737988) (lf 119861130461330) (lf 119861130461330)) (node (lf 1056893) (lf 7231871359099246788634) (lf 1056893) (lf 1056893))) (node (node (lf 50031738724379) (lf 6641530511643681980440) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 8855337977568157040698) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 91268592222216) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 137449960325156) (lf 3162407) (lf 3162407))) (node (node (lf 99517145063557) (lf 7526983236581629083676) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 882794046778015752) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 882782500563746828) (lf 15638241445) (lf 15638241445)) (node (lf 3342697) (lf 137455463252086) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92918464454791) (lf 1134992876326379548) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780697969049742) (lf 7896044219945569435678) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 10805788698) (lf 1695823) (lf 1695823)) (node (lf 9150697582724241866934) (lf 1107970178647539734) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113811198828687) (lf 1117010363385823299) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 7896026214343152943150) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856315822150) (lf 141300801110090) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3318163) (lf 108861986488346) (lf 3318163) (lf 3318163))) (node (node (lf 837756402579759250) (lf 8043492068447412797464) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 8855365006862502707272) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 137448081276936) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 127554489745446) (lf 3359035) (lf 3359035))) (node (node (lf 127005338443943) (lf 9297933718055750565916) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745221) (lf 725164211797442572) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598065704) (lf 1107962482066882572) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408249))) (node (node (node (lf 5033271307) (lf 1144001175226966046) (lf 5033271307) (lf 5033271307)) (node (lf 16174686377) (lf 8855419026968287068190) (lf 16174686377) (lf 16174686377)) (node (lf 999912930287337614) (lf 90170758955044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69827377979451) (lf 1125991174495322134) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 6198817656675055681552) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 9150485879449511854132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 16778535034) (lf 5973286937) (lf 5973286937)) (node (lf 3375377) (lf 1125984577426194458) (lf 3375377) (lf 3375377))) (node (node (lf 1302559) (lf 7896017195049270280216) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9371909873022863589454) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 891789696731103244) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 9076707919149887209540) (lf 3162439) (lf 3162439))) (node (node (lf 89464347826477860678565896) (lf 8043618171436002656284) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 1157560353560641548) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980517093) (lf 84671925010446) (lf 16980517093) (lf 16980517093)) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 927837185984978990) (lf 95118293082253) (lf 95118293082253)) (node (lf 12349513892) (lf 8855247895680004816936) (lf 12349513892) (lf 12349513892)) (node (lf 14027432081) (lf 1107976778603741222) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663316666) (lf 15570108438) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1252047977422454807) (lf 7379517363785671557136) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091061) (lf 7896107283534492270646) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185290) (lf 9126985736) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3424537) (lf 7453376408669798318116) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 8855401009271242670104) (lf 270367) (lf 270367)) (node (lf 125908377182341) (lf 9372063014101892137072) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810641) (lf 7453223273088327909388) (lf 1810641) (lf 1810641)) (node (lf 3490139) (lf 137452242026566) (lf 3490139) (lf 3490139))) (node (node (lf 8560081976655523119240) (lf 9298275991627431346204) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99739700883462732043010058) (lf 17248141326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16174948529) (lf 9224119712466432475150) (lf 16174948529) (lf 16174948529)) (lf 1143993478645571600))))) (node (node (node (node (node (lf 1106053) (lf 810731500307120152) (lf 1106053) (lf 1106053)) (node (lf 12483674284) (lf 7379454321087469649950) (lf 12483674284) (lf 12483674284)) (node (lf 119860593524939) (lf 88521021014038) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727597867093) (lf 9224254820455253835790) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552835717) (lf 819754092724666420) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986470967) (lf 8855256902879259574312) (lf 7986470967) (lf 7986470967)) (node (lf 14698602709) (lf 891820487016497220) (lf 14698602709) (lf 14698602709)) (node (lf 14020102025499227422780) (lf 135247850012694) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054252200188107210760) (lf 7600959357463881646096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 9371900852629469298742) (lf 4228341815) (lf 4228341815)) (node (lf 14967070923) (lf 84671522357256) (lf 14967070923) (lf 14967070923)) (node (lf 3244315) (lf 8560199067492894195748) (lf 3244315) (lf 3244315))) (node (node (lf 1319069) (lf 9150566928849641881624) (lf 1319069) (lf 1319069)) (node (lf 1026937276964839556) (lf 141302814277665) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1777825) (lf 7231871351402665394188) (lf 1777825) (lf 1777825)) (node (lf 3473761) (lf 13556940874) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 810733699330375708) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 6863008537417445982238) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 137449758998550) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204444672231) (lf 1107963581578510350) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9961593097067841052682) (lf 1080973869248479299) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639543) (lf 9298140890235679752232) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610181) (lf 1157552660871446598) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105593) (lf 747682208323780634) (lf 2105593) (lf 2105593))) (node (node (lf 10404224882845128286218) (lf 7895909108658213191704) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819226783) (lf 7896134307331279798330) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 107761266884616) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 882796794214907942) (lf 3424553) (lf 3424553))) (node (node (lf 1026915284316102788) (lf 8855148809891132719132) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035945575865450695) (lf 1044923633363648520) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257863) (lf 9076689873965052117004) (lf 15638257863) (lf 15638257863)) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 819741998096760862) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670225) (lf 9371783745845017919518) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 1107974029354909722) (lf 114912858300559) (lf 114912858300559)) (node (lf 113643749955257345633878072) (lf 909817289648668694) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 927837191354310790) (lf 6198790635077291409424) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9150418326558640242840) (lf 9150512897748741242926) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967038151) (lf 15570313320) (lf 14967038151) (lf 14967038151)) (node (lf 3482023) (lf 111061009776666) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 7895963151853741735960) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9372026963314640552008) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 6124958620587021942796) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 1107976775718043686) (lf 3440961) (lf 3440961))) (node (node (lf 819750800968704134) (lf 7379508363183486566428) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485861384) (lf 882794047046451212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 882783596853772302) (lf 136905372803273) (lf 136905372803273)) (lf 3187075))) (node (node (node (lf 15944059559947) (lf 918826688061136936) (lf 15944059559947) (lf 15944059559947)) (node (lf 20535787572) (lf 9372080983420424912926) (lf 20535787572) (lf 20535787572)) (node (lf 7583965261) (lf 1157562554194542628) (lf 7583965261) (lf 7583965261)) (node (lf 69827243630651) (lf 107759924707350) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 5704491033) (lf 7895918111459421437968) (lf 5704491033) (lf 5704491033)) (node (lf 8389107771) (lf 8855392017465150701620) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 7305541231908302716936) (lf 14564384921) (lf 14564384921)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833))) (node (node (lf 52228882915343) (lf 9150404799263056248856) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953868503918762827842) (lf 9372026969911710318676) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 778329) (lf 6125012663782550487052) (lf 778329) (lf 778329)) (node (lf 3457353) (lf 135253084520516) (lf 3457353) (lf 3457353))) (node (node (lf 97318121824393) (lf 8043681221830785957916) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 725164211931660302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980418733) (lf 7305649321597894688782) (lf 16980418733) (lf 16980418733)) (lf 702640711203520528)))) (node (node (node (node (lf 9463472261) (lf 918817891968114712) (lf 9463472261) (lf 9463472261)) (node (lf 1523886) (lf 6862963501421172195358) (lf 1523886) (lf 1523886)) (node (lf 1679437) (lf 141298384551958) (lf 1679437) (lf 1679437)) (node (lf 1675407239156768820) (lf 9076689875064563744782) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 918828891648401540) (lf 918834384642531382) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307581975) (lf 8043618178033072422952) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586259) (lf 1044942876494856260) (lf 14698586259) (lf 14698586259)) (node (lf 115457138711704186634616894) (lf 7305649328194964455450) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878685320454280) (lf 8855364976076177129488) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 9298140897932261146678) (lf 4228309039) (lf 4228309039)) (node (lf 14698504347) (lf 6125057697579801018376) (lf 14698504347) (lf 14698504347)) (node (lf 3359007) (lf 9224281854147646013476) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 9372080980121890029592) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468216364308684866) (lf 725157614459142152) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 23757406274) (lf 91268860657676) (lf 23757406274) (lf 23757406274)) (node (lf 3162467) (lf 9224480033421971603530) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40133852274697) (lf 918820090991370268) (lf 40133852274697) (lf 40133852274697)) (node (lf 1360121175547961358) (lf 8043600158137004769310) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027432133) (lf 891801247240732698) (lf 14027432133) (lf 14027432133)) (node (lf 140204310421719) (lf 747682203089190934) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 113809185431687) (lf 1135019264605519939) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639529) (lf 9298275998224501112872) (lf 8120639529) (lf 8120639529)) (node (lf 7852433477) (lf 141300532674630) (lf 7852433477) (lf 7852433477)) (node (lf 3195139) (lf 8560172040397571784730) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 6715326495137909162008) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 9371927876426256826426) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 8560199052099731406856) (lf 16980353243) (lf 16980353243)) (node (lf 3522861) (lf 108862791794726) (lf 3522861) (lf 3522861))) (node (node (lf 30239724216359) (lf 6641584557038233780252) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442438) (lf 88519813791752) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15503777959) (lf 9076707888363561631756) (lf 15503777959) (lf 15503777959)) (lf 3178869))) (node (node (node (lf 7379382255801213173892) (lf 927828389891956766) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702697) (lf 9150485867354883948574) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 891802896977936420) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153058410315186360) (lf 1107975676205760534) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 82209907429036952849072140) (lf 7895891089861657165840) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873627) (lf 9372080992216517935150) (lf 8254873627) (lf 8254873627)) (node (lf 1108007568621101254) (lf 1108013062487457896) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3178761) (lf 1044919783730774042) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 7379481339386699038744) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 9372026965513663807564) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 78074720927756) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652230) (lf 7896026204447548293148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 1044923633632083980) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 78073110380558) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375485))) (node (node (node (lf 42334217707533) (lf 1080956277062393896) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852171301) (lf 9150368779262130241576) (lf 7852171301) (lf 7852171301)) (node (lf 7583965201) (lf 909818394999078950) (lf 7583965201) (lf 7583965201)) (node (lf 13946297033705294348346) (lf 13288128534) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 151738242203672) (lf 6715371526736136437776) (lf 151738242203672) (lf 151738242203672)) (node (lf 8389107741) (lf 9150566944242804670516) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 9224002615577585745928) (lf 16711885001) (lf 16711885001)) (node (lf 3326229) (lf 9224119724561060380708) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614550765582) (lf 7527172385566955733016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 9372062999808240975958) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 8559982881516640485388) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244363) (lf 909835984165224518) (lf 3244363) (lf 3244363))) (node (node (lf 128104447402121) (lf 8043744272225569259548) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829174317131) (lf 882794047180668942) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573095084) (lf 738668411999256590) (lf 138554573095084) (lf 138554573095084)) (lf 837748700024881168)))) (node (node (node (node (lf 13221601413) (lf 981868287690825752) (lf 13221601413) (lf 13221601413)) (node (lf 11879686309) (lf 6862972508620426952734) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493458500) (lf 127554154201110) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69827109511255) (lf 9076707889463073259534) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1171471) (lf 1116992771199623222) (lf 1171471) (lf 1171471)) (node (lf 104465954168998) (lf 9371783751342576058408) (lf 104465954168998) (lf 104465954168998)) (node (lf 16309215379) (lf 107762944999492) (lf 16309215379) (lf 16309215379)) (node (lf 1153061708849987774) (lf 738675009069023258) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 50029859676187) (lf 9372080975723843518480) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 9372062982216054931510) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 738665113464373256) (lf 6241869909) (lf 6241869909)) (node (lf 3260709) (lf 9224416962136467374116) (lf 3260709) (lf 3260709))) (node (node (lf 99517413531813) (lf 6715326497336932417564) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 738678858701897736) (lf 127007486189767) (lf 127007486189767)) (node (lf 16242229476) (lf 7453367388276404027404) (lf 16242229476) (lf 16242229476)) (node (lf 3309923) (lf 1108013059601760360) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188989886728896521) (lf 981870486714081308) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11745419407) (lf 7527109338470707314718) (lf 11745419407) (lf 11745419407)) (node (lf 13758931085) (lf 1044919784603189274) (lf 13758931085) (lf 13758931085)) (node (lf 9372063017957968363734) (lf 1044919782924828694) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 96217938911367) (lf 1144030862041055299) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639129) (lf 9372026947921477763116) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 13557309514) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 9224254827052323602458) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 7600770210677578252312) (lf 120407194820755) (lf 120407194820755)) (node (lf 466993) (lf 9372062984415078187066) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 127552476479496) (lf 14832803997) (lf 14832803997)) (node (lf 3277107) (lf 111061815083046) (lf 3277107) (lf 3277107))) (node (node (lf 161631833538599) (lf 9297915703657241051164) (lf 161631833538599) (lf 161631833538599)) (node (lf 40136939708425) (lf 725157614727577612) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 9396191244) (lf 66528037642281) (lf 66528037642281)) (lf 3252619))) (node (node (node (lf 7379454317793767399556) (lf 1080950779504255006) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686289) (lf 9150512888952648220702) (lf 11879686289) (lf 11879686289)) (node (lf 936862535504150670) (lf 1157552658589745188) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056315) (lf 909818389160312854) (lf 2056315) (lf 2056315))) (node (node (lf 97316511015049) (lf 6862891436130552741904) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819325083) (lf 7822257255745224917044) (lf 12819325083) (lf 12819325083)) (node (lf 5973385289) (lf 2105460) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 135250265948186) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853224602) (lf 7379508360984463310872) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105505) (lf 8855401038958056620110) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 738667307118805004) (lf 14967070879) (lf 14967070879)) (node (lf 3260741) (lf 8560199085085080240196) (lf 3260741) (lf 3260741))) (node (node (lf 57727112241161) (lf 7379535384781250838556) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 88520082227212) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 7305604285601620901902) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473789))) (node (node (node (lf 9887797121270329483274) (lf 819750794189783086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103366442524836) (lf 7600869298665473605672) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448465) (lf 17248337958) (lf 14027448465) (lf 14027448465)) (node (lf 140204578660539) (lf 111058459639830) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47832447000599) (lf 7600842263873569800208) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 9372080995515052818484) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 78074452492296) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 107763145932836) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104910) (lf 7896125281440327368728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907571875973) (lf 9372063002007264231514) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105567) (lf 6125057699778824273932) (lf 2105567) (lf 2105567)) (node (lf 3457357) (lf 1044943972986585158) (lf 3457357) (lf 3457357))) (node (node (lf 128104447385737) (lf 9371927859933582409756) (lf 128104447385737) (lf 128104447385737)) (node (lf 58829979639883) (lf 1044923633766301710) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200477232) (lf 7453232281387094294542) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 954842291477438480)))) (node (node (node (node (lf 11208302727) (lf 1143997876692082712) (lf 11208302727) (lf 11208302727)) (node (lf 1417381) (lf 7379508364282998194206) (lf 1417381) (lf 1417381)) (node (lf 14027432139) (lf 10805477398) (lf 14027432139) (lf 14027432139)) (node (lf 1684412239320891446) (lf 9224416950041839468558) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 43432789811215) (lf 1116994970222878778) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287311014) (lf 7896134297435675148328) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 133055269994642) (lf 1126007669787672644) (lf 133055269994642) (lf 133055269994642)) (node (lf 1056889) (lf 7305658335394219212826) (lf 1056889) (lf 1056889))) (node (node (lf 32437673615371) (lf 6715317487938654404632) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325179) (lf 9150485882748046737466) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 747672312719130632) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 7305793449980110340134) (lf 3211559) (lf 3211559))) (node (node (lf 125906229469349) (lf 7600770212876601507868) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 1157532865501102088) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876165) (lf 9224254819355742208012) (lf 1876165) (lf 1876165)) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 1144000075715338268) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719377) (lf 8043618172535514284062) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139655) (lf 10335821850) (lf 44535523139655) (lf 44535523139655)) (node (lf 9372063017957162926262) (lf 1125984577425457174) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 783713206245908614) (lf 1144031961552699459) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16711622837) (lf 7600959373956556062766) (lf 16711622837) (lf 16711622837)) (node (lf 12617996333166656798742) (lf 1107996569813041226) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3326211) (lf 891797396399898650) (lf 3326211) (lf 3326211))) (node (node (lf 981871590655615122) (lf 6346436649659320827928) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564849) (lf 9150512912042392404040) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1107960283043627016) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 1044926380800540710) (lf 3522875) (lf 3522875))) (node (node (lf 127005875314855) (lf 7379481341585722294300) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 738678858970333196) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 1125976880844800012) (lf 132506789404841) (lf 132506789404841)) (lf 3424633))) (node (node (node (lf 1812062219) (lf 783718698635870248) (lf 1812062219) (lf 1812062219)) (node (lf 16174686353) (lf 9150566932148176764958) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 141298250973220) (lf 1712209) (lf 1712209)) (node (lf 68727732002907) (lf 891820483057057814) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 7674638256168252850312) (lf 6641539514444890226704) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548349) (lf 9371864822732938641460) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 17249026170) (lf 8120901657) (lf 8120901657)) (node (lf 3408145) (lf 9224480007033692536858) (lf 3408145) (lf 3408145))) (node (node (lf 17044242358287) (lf 7379517368183718068248) (lf 17044242358287) (lf 17044242358287)) (node (lf 614467) (lf 9150666037728258162766) (lf 614467) (lf 614467)) (node (lf 17114587343) (lf 1044912086343401484) (lf 17114587343) (lf 17114587343)) (node (lf 3211591) (lf 127556503011396) (lf 3211591) (lf 3211591))) (node (node (lf 97318121824421) (lf 8855274910680699322396) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 1125988426924900364) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980517069) (lf 693632415725469710) (lf 16980517069) (lf 16980517069)) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 963865983540813870) (lf 112710479126669) (lf 112710479126669)) (node (lf 12617949348) (lf 9297969753449839362088) (lf 12617949348) (lf 12617949348)) (node (lf 16174948553) (lf 1157560355305472038) (lf 16174948553) (lf 16174948553)) (node (lf 1135045111048782010) (lf 127551134302230) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1252047979033067543) (lf 7896026197850478526480) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12684992669) (lf 8855337975369133785142) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 6125012661583527231496) (lf 14832853195) (lf 14832853195)) (node (lf 3473689) (lf 8560181053094384680996) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 9150548914451132366872) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 9372081028500401651824) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105565) (lf 8560027917512914272268) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 1107994367904088134) (lf 3318163) (lf 3318163))) (node (node (lf 8560118005452542083208) (lf 9372080982320913285148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99740291179273090748661770) (lf 88520216444942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153054011328954544) (lf 7305793436785970806798) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 702645109250031640))))) (node (node (node (node (node (lf 1204357) (lf 819738699561877528) (lf 1204357) (lf 1204357)) (node (lf 12483674284) (lf 7600815249972386922526) (lf 12483674284) (lf 12483674284)) (node (lf 13826097355) (lf 90170758299670) (lf 13826097355) (lf 13826097355)) (node (lf 68727597867061) (lf 7453376396575170412558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552966797) (lf 954862082686738484) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691307031) (lf 9150404808059149271080) (lf 3691307031) (lf 3691307031)) (node (lf 16309215445) (lf 1157533969039278148) (lf 16309215445) (lf 16309215445)) (node (lf 14020102025498824769596) (lf 137447141703702) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118757994471560) (lf 7822320286348798918672) (lf 118757994471560) (lf 118757994471560)) (node (lf 4228341807) (lf 8855401025763917086774) (lf 4228341807) (lf 4228341807)) (node (lf 16846151899) (lf 693629117190586376) (lf 16846151899) (lf 16846151899)) (node (lf 3277083) (lf 111061680865316) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 9298239960631389061144) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 137449759055994) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 7305658327697637818380) (lf 2105553) (lf 2105553)) (node (lf 3490145) (lf 135253487173706) (lf 3490145) (lf 3490145)))) (node (node (node (lf 891803995215036551) (lf 819740898585133084) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879686285) (lf 7379517371482252951582) (lf 11879686285) (lf 11879686285)) (node (lf 14832738507) (lf 738678859909857306) (lf 14832738507) (lf 14832738507)) (node (lf 140204444672215) (lf 1125977980356427790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9961593105863934074890) (lf 1117002666804314179) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825639449) (lf 9371927866530652176424) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045637) (lf 13288874054) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105585) (lf 9076545766473557393434) (lf 2105585) (lf 2105585))) (node (node (lf 10404368998033204142090) (lf 8043483061248158040088) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325167) (lf 8855419042361449857082) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 7453376393276635529224) (lf 8389369885) (lf 8389369885)) (node (lf 3522857) (lf 9076680881059448520742) (lf 3522857) (lf 3522857))) (node (node (lf 1026919682362613892) (lf 9150296715071022415900) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 963883583378350214) (lf 1157552656710696968) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638257831) (lf 8560199054298754662412) (lf 15638257831) (lf 15638257831)) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 837756396606275614) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703081) (lf 7600959365160463040542) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1157560354500165658) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775456473) (lf 1044925280483049494) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 6641512492847125954576) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9371873826633658515502) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 17248878696) (lf 16577716439) (lf 16577716439)) (node (lf 3514795) (lf 909811794909413402) (lf 3514795) (lf 3514795))) (node (node (lf 1946378253) (lf 8043537104443686584344) (lf 1946378253) (lf 1946378253)) (node (lf 1548449) (lf 9298276015816687157320) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 7305550241306580729868) (lf 8523604055) (lf 8523604055)) (node (lf 3473729) (lf 1125991174495961126) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981531660455) (lf 7822230220953321111580) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 1157532865769537548) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 909805195020648462) (lf 136905372803241) (lf 136905372803241)) (lf 3219847))) (node (node (node (lf 42333143932939) (lf 927833887450095656) (lf 42333143932939) (lf 42333143932939)) (node (lf 20535787574) (lf 7379481348182792060968) (lf 20535787574) (lf 20535787574)) (node (lf 5436448785) (lf 882796797234806822) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 1107993268392067094) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 5704687641) (lf 8043492064049366286352) (lf 5704687641) (lf 5704687641)) (node (lf 8389107765) (lf 9150539922645040398388) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 76974940848136) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 91270471270436) (lf 3178773) (lf 3178773))) (node (node (lf 34636696838159) (lf 9371765728147973521432) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459208065542299714) (lf 9372081013107238862932) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 778321) (lf 7231817308207136849932) (lf 778321) (lf 778321)) (node (lf 3490121) (lf 137452107808836) (lf 3490121) (lf 3490121))) (node (node (lf 128104984289447) (lf 8043699236229295472668) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 738678859104550926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369609389) (lf 7453223274187839537166) (lf 15369609389) (lf 15369609389)) (lf 711647910458277904)))) (node (node (node (node (lf 11074084997) (lf 927825091357073432) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8043555122140730982430) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 107762944606230) (lf 44535388921925) (lf 44535388921925)) (node (lf 1675405039931916340) (lf 8560199055398266290190) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 918828892453732493) (lf 927841584031490102) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633159703) (lf 8855274917277769089064) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309198995) (lf 1157552660737228868) (lf 16309198995) (lf 16309198995)) (node (lf 14093889002893577273406) (lf 7453223280784909303834) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1269787) (lf 9150512881256066826256) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9150666024534118629430) (lf 4228309023) (lf 4228309023)) (node (lf 16846119067) (lf 7231862342004387381256) (lf 16846119067) (lf 16846119067)) (node (lf 3490079) (lf 127554355527716) (lf 3490079) (lf 3490079))) (node (node (lf 160531650773029) (lf 6198817663272125448220) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762355195970) (lf 1157503178686709768) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1892581) (lf 747674511742386188) (lf 1892581) (lf 1892581)) (node (lf 3195235) (lf 15570206824) (lf 3195235) (lf 3195235)))) (node (node (node (lf 40134926016521) (lf 927827290380328988) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702695) (lf 9150404802561591132190) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 909815645750247450) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204310323415) (lf 882790193923571734) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96217938927759) (lf 1144026463994478659) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639513) (lf 9372062974519473537064) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 1107994370789785670) (lf 14564368581) (lf 14564368581)) (node (lf 3219847) (lf 107762474844186) (lf 3219847) (lf 3219847))) (node (node (lf 102814874558611) (lf 6862900447727854010392) (lf 102814874558611) (lf 102814874558611)) (node (lf 516145) (lf 9150666026733141884986) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 111059801817096) (lf 14832853149) (lf 14832853149)) (node (lf 3359023) (lf 891803993469665318) (lf 3359023) (lf 3359023))) (node (node (lf 1324087980348211239) (lf 6862945485923151052828) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 141296371925000) (lf 1646665) (lf 1646665)) (node (lf 1108013067185733798) (lf 127552744914956) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3277173))) (node (node (node (lf 7379454313395251101828) (lf 954849988058832926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702673) (lf 8043699237328807100446) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 909817295487451172) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153058410315055288) (lf 1125990074983677974) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849072136) (lf 5829873768000938803216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11585104751533025091610) (lf 7600878312461798129716) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777753) (lf 1126027460996972648) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 9076843004048964386842) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 7527055291976643887128) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 9372062994310682837068) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 639588120685297676) (lf 14967070935) (lf 14967070935)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821))) (node (node (lf 1384489) (lf 8043600157037493141532) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 1157552656979132428) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063144) (lf 1125977980355657742) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 1116985074618228776) (lf 42334217805837) (lf 42334217805837)) (node (lf 958517) (lf 6715425583125804515368) (lf 958517) (lf 958517)) (node (lf 14027448525) (lf 1044926383820439590) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140467) (lf 108859436351510) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 151738242203676) (lf 7600815242275805528080) (lf 151738242203676) (lf 151738242203676)) (node (lf 12685107381) (lf 9298239976024551850036) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 6051171642093026263048) (lf 14564270233) (lf 14564270233)) (node (lf 3211543) (lf 7305793448880598712356) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802187406) (lf 7822320290746845429784) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907840344261) (lf 9372081014206750490710) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827037) (lf 84671790792716) (lf 1827037) (lf 1827037)) (node (lf 3293515) (lf 9076707920249398837318) (lf 3293515) (lf 3293515))) (node (node (lf 97318121808009) (lf 8855419025868775440412) (lf 97318121808009) (lf 97318121808009)) (node (lf 43435877294091) (lf 1157532865903755278) (lf 43435877294091) (lf 43435877294091)) (node (lf 131956697825452) (lf 9076536752677232869390) (lf 131956697825452) (lf 131956697825452)) (lf 900799095143686160)))) (node (node (node (node (lf 13221798021) (lf 1080947480969371672) (lf 13221798021) (lf 13221798021)) (node (lf 1450157) (lf 7379481342685233922078) (lf 1450157) (lf 1450157)) (node (lf 12249052440094493458444) (lf 141302814277654) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69827109511223) (lf 127552879132686) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17043571204107) (lf 1144014369366499382) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107989974287311014) (lf 7600959370658021179432) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16309248147) (lf 141300398456900) (lf 16309248147) (lf 16309248147)) (node (lf 2105473) (lf 9076536759274302636058) (lf 2105473) (lf 2105473))) (node (node (lf 32437539397643) (lf 5829873772398985314328) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819325111) (lf 9372080996614564446262) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 7231871349203642138632) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 11006804004) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552453) (lf 6862900449926877265948) (lf 95119098552453) (lf 95119098552453)) (node (lf 113812943986823) (lf 747686057956655112) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908965) (lf 8560172032700990390284) (lf 1908965) (lf 1908965)) (node (lf 3342691) (lf 16509747316) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188989886728962057) (lf 1080949679992627228) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819226767) (lf 7600896314765679738910) (lf 12819226767) (lf 12819226767)) (node (lf 14832738445) (lf 1157552657918656538) (lf 14832738445) (lf 14832738445)) (node (lf 9372063017957968363702) (lf 10334978070) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 113810124955783) (lf 981902372551442499) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622839) (lf 9372080991117006307372) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 17248632906) (lf 65427317907527) (lf 65427317907527)) (node (lf 3285391) (lf 7453376403172240179226) (lf 3285391) (lf 3285391))) (node (node (lf 120409073901723) (lf 7822131139562495524888) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 9372080998813587701818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 1044909888126124040) (lf 16980353229) (lf 16980353229)) (node (lf 3309875) (lf 909818391979180070) (lf 3309875) (lf 3309875))) (node (node (lf 100617059377319) (lf 6862963500321660567580) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 1157503178955145228) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 135249326424076) (lf 62129453998121) (lf 62129453998121)) (lf 3277175))) (node (node (node (lf 1006739467) (lf 1116979577060089886) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 9371873817837565493278) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728590) (lf 11007172644) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827377979499) (lf 11140382742) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 97316510998665) (lf 7379400270195359711248) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845889723) (lf 8043618184630142189620) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 16510099574) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 137449289236506) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615939724) (lf 7600869289869380583448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 9150548944137946316878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 747674506507763724) (lf 14967038159) (lf 14967038159)) (node (lf 3293509) (lf 111063828348996) (lf 3293509) (lf 3293509))) (node (node (lf 57727112224777) (lf 7527109337371195686940) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 141296640360460) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 7453178238191565750286) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506557))) (node (node (node (lf 9887797121271134789642) (lf 900815587818102830) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 103366442524836) (lf 7822230227550390878248) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027432137) (lf 91270270582822) (lf 14027432137) (lf 14027432137)) (node (lf 1144052860663513306) (lf 1107996566926999574) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 47832447049751) (lf 6715425569931664982032) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 8043618185729653817398) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 909801896485765128) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375385) (lf 882795694703280164) (lf 3375385) (lf 3375385))) (node (node (lf 999903581619609742) (lf 7896134288639582126104) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125908377247941) (lf 9372081016405773746266) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 7231862344203410636812) (lf 1826977) (lf 1826977)) (node (lf 3359063) (lf 13288505414) (lf 3359063) (lf 3359063))) (node (node (lf 6789194545579406164104) (lf 9298239962830412316700) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 58829174300683) (lf 1157552657113350158) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161131920359472) (lf 91268994875406) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 963849490866397200)))) (node (node (node (node (lf 13355786375) (lf 711654507528044572) (lf 13355786375) (lf 13355786375)) (node (lf 12684992653) (lf 7600869293167915466782) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 17247928342) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204444672243) (lf 9530408974) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 43433863553039) (lf 1144016568389754938) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252682399910) (lf 8855364989270316662824) (lf 135252682399910) (lf 135252682399910)) (node (lf 133055538430098) (lf 909835987185123398) (lf 133055538430098) (lf 133055538430098)) (node (lf 1056881) (lf 7453232287984164061210) (lf 1056881) (lf 1056881))) (node (node (lf 50029859659787) (lf 6862891440528599253016) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819292335) (lf 9298059835337991585850) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 7305793433487435923464) (lf 8389369941) (lf 8389369941)) (node (lf 3260711) (lf 7453367402570055188518) (lf 3260711) (lf 3260711))) (node (node (lf 125906229502117) (lf 7822131141761518780444) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 891801246032773128) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876133) (lf 7453376395475658784780) (lf 1876133) (lf 1876133)) (lf 3375473))) (node (node (node (lf 110512261111943) (lf 756691603313459230) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703087) (lf 8855274911780210950174) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534087) (lf 17248239642) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372058511608756486326) (lf 747687700647411734) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 927828394321764486) (lf 1117024657037197379) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416524441) (lf 8855337970971087274030) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 1157560357721391178) (lf 14564384967) (lf 14564384967)) (node (lf 3350935) (lf 9076689881661633511450) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952629915) (lf 6641584554839210524696) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 9298140907827865796680) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 639588114377064460) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 11141021734) (lf 3350935) (lf 3350935))) (node (node (lf 127004935774343) (lf 8043564128240474112028) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877828) (lf 1157515273583230988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 693632409685639182) (lf 128108608430249) (lf 128108608430249)) (lf 3449251))) (node (node (node (lf 5033287691) (lf 810740296400142376) (lf 5033287691) (lf 5033287691)) (node (lf 3959873589) (lf 9298140884738121613342) (lf 3959873589) (lf 3959873589)) (node (lf 7583965263) (lf 1107975679092113444) (lf 7583965263) (lf 7583965263)) (node (lf 68727732002875) (lf 909834881834975254) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 7674638256168252833928) (lf 6715326490739862650896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 7822347327737772490804) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 137449758998644) (lf 14564384981) (lf 14564384981)) (node (lf 3440913) (lf 7231871364596804927524) (lf 3440913) (lf 3440913))) (node (node (lf 34636696870935) (lf 7600878297068635340824) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 9372026966613175435342) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 76973598752780) (lf 14966972575) (lf 14966972575)) (node (lf 3293511) (lf 1044942873474957380) (lf 3293511) (lf 3293511))) (node (node (lf 101716168335525) (lf 9150422815860589019164) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 1157562552583929868) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980517037) (lf 9076491716680959082510) (lf 16980517037) (lf 16980517037)) (lf 3506559))) (node (node (node (lf 112711552868493) (lf 1080959575597277230) (lf 112711552868493) (lf 112711552868493)) (node (lf 103366442524836) (lf 7379517376979811090472) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027399313) (lf 1125991177113255974) (lf 14027399313) (lf 14027399313)) (node (lf 1144052310303523002) (lf 950294) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1252047979033116695) (lf 9150404794865009737744) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091053) (lf 9150485880549023481910) (lf 16980091053) (lf 16980091053)) (node (lf 16846135515) (lf 7305604282303086018568) (lf 16846135515) (lf 16846135515)) (node (lf 3490073) (lf 108862657576996) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 9298122867041077215256) (lf 270361) (lf 270361)) (node (lf 954875284611965060) (lf 9372081032898448162936) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810593) (lf 90169349013516) (lf 1810593) (lf 1810593)) (node (lf 3375457) (lf 1126008766682005574) (lf 3375457) (lf 3375457))) (node (node (lf 8560118009301034123400) (lf 6641584558137745408030) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99740291233316286277107722) (lf 141296774578190) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846348531) (lf 7453367389375915655182) (lf 16846348531) (lf 16846348531)) (lf 711652308504789016))))))
set_option maxRecDepth 524288 in
private def p31119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173a815c2870d811b2636486e49f4700ac5d34c9b8b0e160c1a9834f007e40aa630c58706aa0d4c02380de969f1d3c1b54b4d8f1a163259cc05b0b1a3e8c1fe4add95ba09a435186a70be2083c35088af0d4a2d3c5a88b4d0b0e160c83f860521023f4c2c785910b2e167483886410b662ce41f08fb9193641cc630507198aa41c464750818d461a9c10e85f0a0ff2b7435186a70be21a8445786a5169e2d3483f819f0bd52b7635186a70be21a8445786a5169e2d445a68add0c0e087483fc6a30d4e17c41078c5d1fa6165c2ce8ccb192e16cc2da836720fb41bc0c7507b844617c283cc6c50f492e861a7834904fd175e35386a5199631740fa85d58bae163c2ea4b9d97422e741d98ba6a0ef19141e287c10f4e1d92836c0130015408e01d800a8f471d8c3df87a2962b0d4c1a781f903fe2c460078fb0960b0f141af84b295a71b243934a8983ea06924e9c36d0965259e7dd875a9203160c2be84b28d831a843528b150d462c5c2c1857d20461b042ce8597199618142598b048d0f092423685f885cf0b9c34347bb8f761f3e3e887ce8d831a9c35185eb0bda408c35086a5162a2c4458b86970afa0d541a4906d15120ab41238ad312ce19143dd87bd0d821b0c3e787a30bf215a4236868712020bb403f89d292cf1a843528b1509ba41844b34ad38d461a843528b15162e0d3c1a4860715a63fec13f50758b0e0d541a9807f01bd41c6838836aa0e70d8c838c7590e32064a837c7170eaf1df43ab506d8d421a9c35185ed069e0d24836906b15a541b635086a5162a1a8c58b860719a9408e35086a5162a1a8c3538b110b6a2a241a7906f0bda408c7fd86a10d4a2c54351906d162d41be35086a5162a1a8c58b834f0692167c13b906d95a6181c1358c5ca0d7065413a5069a02a1eea833c3670e9f16343a790658f8a1e32831c59f0bd941862c18355069e042282fc57d06aa0d240ac49d382b2274a82ec34906821c0416d50098c06402282dc35d00be0ff282cc71b0d9b1f1436650098d461a8433b850f0e011c8e3919009071d415e1438734a0ab0384005505384e6064a828c6a10aba162a827c5c70ca54136129819503ed26ee82682e505c226ea826c9b705d62782825c69d09a214f42b6504188ee4102824c57508b1411e1a0857502e904be097800aa08b06140aa50438ada1a343ed877e85f30be40c2813102a941061b683e2a06f11c42a8903d206e162c20184e707092f1e5e28bc706ad40fe2ff8298a07b14a42958384a077100c22947438e860cda81bc471206e162a81cc49b093a180c2894a17a072027c04e8a16a073291c04d8abca05b40b419b50378792114a31ec397001518e631c85930c7940d6364878aa06706dc14a470b8ada1c2c3e88780a0631f443944787830a14e404381568d8f1b1c3c3856ca05f15c4229502d8e821f6e3ee87da8ddf1f1c377502b83fe00941f247058f6a1c12814c5990705172e2e58652a04f094c17b8195177f2efc5de835698cb318c6328356a04b17fc2ca5023832a0bdc13b50218b2e16520b7c18302dd407e1b683e6a03b060c0c38928a037061c085501983060c6c0b750178f6a1b6239dc7dd0e7540563e8870a9fdb0cdc3d287a70e8d2a461e583a4951f086c04447778fba1dda3c7c78f0b191bce3ce86f2826b15d41aa8341026a05ca334c58706aa0d4c03f80da8cbb1a8c350865d0cbe19943348b7695171a9c3528a91151616cc54746638c023fb232ec6a30d42198c596865d166d198e33186571655404e3be875ea023006c05f500f9fae1c6a806c6b10e09402e0ad812a8d7f1afc39150098d7e1d827f5c15d025602a438186d78f8e1b5a39acfeb03691ade39a86b70d6b1ad400150078022002a357c6af0eb92c3e35386a50b6e16e4587476d8f6a1db2380c6a30d421c043018676a00b0dac355c74f0d561aa63548002a0071d3c3e287308e331afc38c50018d4e1a8c7fa4fff802a10941c24ffd869e0d2413c4ffb8d4e1a8c7fd4fb380063ecc0c946e78f8a1b9a094c059028e04a27fdc21d0bd93fe61e585cc8e3b163438e87c70f1d3fd621185ea8e0306ac35186a10c0619e416387010b2a3fb47fa8ff785123f727facfeb0b3e165c62c8cc71fe7074c0d94ff185123f362c68fcd04cd3fbe00a800a9fdb1a94350834f06820a5431b47018d461a8430186790a161c027f5c71d0d5f1abc39982669fd3051c0774fe784c206d47f2cfa10e653f8e1318fe18e663f7e357871d03653f761438c229fb70a2413347938f2616327ecc7311faf1f143884fd584da0992380c58f058e13d435386a3187e32dc0308fd5081a17b4107822317a6051c09480770e021b4e3e286d29f473e8c3b64fd58b1e3f4e35386a30bd53f461378fcf8b1a09947e6c7931f971e7439a46b18f6a1ac27e4c03d01b93f1e2d18cd896c318645b04fc59f4a10023b7c77d0edd3f0e011800a9f8331740e98cca8d670ffc3b686b31f7f1ac40014fa59f4a1db27decfa70ed53eee3e2874e9f731a9435084c90c693ede0da8fab9f561c7235dc58d0f2a1ae635d86b900053ed60018fb38e221f143544fb18036002a7d7c3911f5b1d747d5c6af0d5b1ab40014fa98b1a0e443c78fa78f8e1d727d2c6b30f231e442c64fa38f6a1e427d0c7c70e393e7e1d98c9299430d6c1ae8ca09f3b0d4c1a781b703f1) (ReplayFast.packedGroup 6 0x1f043df87a70f061d942b683c509560d7c5c7c4b316cd2b7635186a10aea0d04085801d003e161c1a9803b122a2b3622c8fc882171a8c350803d16960d542c385830aea0d4c1a7834101ba245456e8025021605dc4c68a65005a2e3c04d823b15992b7605586a30d421a945bf803d169616cc2c38575173a2fdc6528add1966114c2208b62973b1a84351858706a60d5406e8915007a1a9c35285750682175422c8fdd1f452b7635086a30b0e0d4c1aa80dd122a02ac3528b7f007a2d2c2d9800517ee2e9c56e8b9d019216841c08425179d00f601e8c469f9308ec7d1c6a30d422d8c84b8acc988f1a8c3508b63188e24541aa8575068205dc532809d17f532b63d48c9b8f121b8a623c3550b0e0d4c7e4403d8b0e15d41cb845880771a9c35283550b0e0d4c06e803d00761752611c17702d229925f1c3550b0e0d4c06f801b01b52df62668b6e96f71a9435085a30c6926ae35186a1069e0d044d54b6b801a41525b2cfa315612d7e006800a968b0ab41578ab100922632596c4690b66136483b49ab853226aa58bc50d081126ae4d58b1695e3168c2ca45bf8b7e165256ec0ab0d461a842c3858306a60d3c10083e515622b2e8418b4a956b1a9c35185f0955700441e6838093571a8c350908513562dba54ac3ad074e16941f349f58d4e1a942d285ce93c70f3402849ab81ea308a05cc0b913ea278c09089aa817302e452281151659298e2d6823a93f3112c20549898d461a8433d49138b6a0ab43dccfed0bf11ca61e6804e8df702ac35286a1166a16d454a40b98236044c53040ab8d4e1a842be8355069202ac05c815913f11b760e286cb869e0d0414a85ab05311b1624684088d8716841c140b98d421a9c05c8ffd15e102e635086a701c641844c440ab8d421a9c7fe8af1017202ac830898901c627e42b3d0550afa0d541a481548a9730dc3208c468623132414c430f866e04143a2830d8f7e1bea108d087195904b62be8355069204b40aa40b98d421a9c83089890b0615f41a7834900260054259827f16ca039c57840b78b321732055cc1b0d421a9c05b9061131202e40558a6300420d3c1a0909e81731a8435286a716f6161c2ba835506a60d3c1a080dd003a00f401d817715361754531909f182d02de35086a706a60d044898aab016e00a400d801f003a00fc5a2846b017216c4108823b1595084635086a70aea0d041aa817714c61a945bd906113120abc26e817f00c61a5c11e809b01a22f8c36f90990d86184c3de864281731a843538913155602dc01f8b4508d600740148353069e07e40c586a10d4e41844c4817f00c61a8c5be821b156a0bac121821101a21ca43e886dc816f1a84353891320c2262405b8b45005a2eaa05bcaab0d421a9c48986a516f641844c482af09ba05fc3518b7d0d2e15f41aa834f0692326c2d89049012a008405b8b5f08c20c3456580b514c6152c05c832f04862ad48268af10c0e038c32289f90f720554365810f211d02e635086a50d4e2dec8308989055e13740bf80630d2e0d3c1a080cd0dbe1b14361830f01710c3635086a50d4e2dec8308989055e13740bf80630d2e0d3c1a0823d019a1b7c36286c3061a02e63de86c10c86184c14e40b7a092008404a8aab193616c435086a720c226244898b6b0d4a2dec15784dd02fe018c3518b7d0d2e160c05b80b914c62b2c188823d0d8a0334065856708ce040c56e816d20821c345b286cb0c0a1ee432246c58d421a943538b7b055e13740bf86a316fa1a5c1a786df0dc21b0c36287bd0e8e191419b860705d62bc48268ab4a0931a8435390611312244c5558b6b0b0e412455586a10d4e244c5af90891596425e04f8bfaa1130d4c1a08fdd837208ea5b5c009000a1a9c35086a50aea0d541a9834f0682008c012817703fe07dc53185a50b36425c2e68b6b0c7a03cc5af809d17c52aae35086a7122600240029061131205fc0318aab0056091484e8fdd21421b0c36f80d10196118404a8b5f0c7a4222850c24500561a8435286a716f60abc26e817f0d2e161c2c186fb0e4a1ef408290a107ca16c40ec86430356184c84c50a18012001435386a10aea0d541a0863d00462d7c5c78177013a298a84ec6a10d4e244c555824520c2262401586a516f60abc26e817f00c615d41aa834f0682006c00f801d02ee298c84e80d10dbe1b0c37d8105213f03c414a86c0a13b1a8435385870aea118422c8b5ea1371bec3df86dea1331a9c35085830aea0d3c1a084cd053a2dac07a86c0a12f1a9c350858706aa0d4c1d0801f07362d7c06e8b45122600b404e8b8ea1131a84353858706a60d5406e89130b0615d4230846b08ce2d7c5a28add08a610941f1470b82fa04542a1870b02951bfe3e187890dfd421e5d783b5192d420e2db9086991f008400542e78c0e0b9a643c2a90c892e768418b9d190e0edc647502b98f20d3c1a08c1f052a40aa54dc6a70d422a6c2d9908895371a9c3508a9b16893e8e2da8fa2a12b42343bf50938ada1bec3df8782a1231b14370508f8e1a05aa846c7dd0e19422e39987b38f8e1eca841cb9d077a420a844c5b915552a6e2da8a9aa10f00bc5d350858d4a1a8c3508b7f0c322dba841c3b519493f7635386a50baa1a845bd898915562d142dc8031174d31f67ee8c7ca1030f7c1c0507f86d641be8378190a0e31a9c35285a703da)) (q (ReplayFast.packedGroup 6 0xe401185d7002e168400580e101561a8c35086a516fe2d2c2d9803900460d3c1a483410e4e417416d8c710b5a08d42ca903f03991c9e61b80390d461a8459b82cd19a21c0463884ab846a083201ec03900460f3401e80170016038435186a106aa160c2be834f069204340aa84aa80f701ec4c642ad99961a8c350834f069209e4085c26f15e900f635186a10d4a2dfc0558353069e080455885b50bad00e635186a10d4a2dfc0558353069e00f401c82ad02161b845fb85b30b6a2d2c55883cd04011b8635386a50b4a02de1e580b68c8b16a4322410b855a2ffc01c810a855b00e401e82ad0dc20f541e584d78d461a841aa85830afa0d3c1a4827f021a12cc26b8af48dc30ab401c803d0d461a843528b7f0156160c2be8353069e0d2413f85d715ea16d45588201079a012425984d7931a039c5b342ad80721a8c35086a516fe02ac5a585b3055a135c2ebcccb18aa1a8c350834f06922b7226bc0ab0d461a845a584690d4a2dfc26c803d070e16cc1e187670f121f0c01c86a70d2e0d3c1a485a50b9a166413f810b190e2bd2156c6a30d422d2c1aa858706a600a406e891501920ab2049c59f1ff500e60c5803d0d461a843528b7f01560d542c38353069e0d2401c891501ba036c0078093169616cc2eb87270b420e0403f84a984f206a2049c6a30d421a945bf80ab079a0f540238727156216d46654039807a1a8c35086a516fe02ac1aa85830afa0d2404984a902b227f401c83cd07aa12cc3938b6719962f5c07485b500d22bd45588195156d00e61aa8093001e031c01c8583069e042402644a9805202ac2368249030200f41c386a30d421a945bf806301a21b94370874d0f4e1e2c3b486fd09522d2c2d984d9078512a6014803d0d461a843528b7f01561a5c1aa85830afa15d41a083cd07aa12cc5b384d70e4e2ffc6658c970b6a12a4558856d009226341578c2302091c9e35186a10d4a2dfc2c1857d09662d9c0a4c34f06921b8a049c1490026024a371c60902d119163008fb881271a8c3508063055a2d2c1aa834f0b0604344c680c7007a00e43528b7f015615f42b389fd01ca2d9c25983cb01262d92156c6a10d460d541a78583021a26343528b7f015600b41568765175d052635086a306aa0d3c2c1810d131a062c01e80ab0afa0d240ac89fd01ca038c5b38af5096616840a4806900d62adc5a8819506da2ac44fa8aca82930d7c35186a10d4a2dfc055834f06822e2c156802b16962ac41b69027156900f635186a106aa160c2be834f069200f40a4810d02b212ae4c689fd01c605a613c8af482cf109404541498d461a840a489fd00c6161c1a98355007a037448a86a516fe02ac2c1834f021a26340b3816906be0ab45a584ab0056024c55844ab807a2eaa156c4dd08da09240c085b3005a03441e282118dca1d343b441698d421a8c1aa834f0b0604344c6857d1599059e35186a10b0e160c00a801307c6042c1088b4a829300e435186a10292002c041808116fa2ada0a4c3550afa0d240708154807b00e435186a10d4a2dfc05583550b0e160c2be8349005200f42d885b30b6a2d2c55887bd07c201240238043131a24540bf82af09ba11b415680d10dc61b9437087890e9a1e9c3a4878b0dfa04140a4809320aa0552049c6a30d420d3c1a489fd01ca038c5b38af506da09fc0ca809282931a8c350857506820d540bb8a650d2e15f41a48bb702b2059c0b489fd066e05242b642ad8d421a8c05586a516fe00f42d98b4b0b6a2ac40238915055a078425542ad80c602ac35086a30d4a2dfc01e85b3169616d45588049131a1a8c35083550afa0d3c1a4815904fe01ee4fe80e315e900f635186a10d4a2dfc01e8b45007a1ef415683df16c61a84351807b122a00a459687ab0e9a1c9c3d287a70f821a945bf869712022ac402481f5131a13740858644965b02ac34b85f6920307640d584aa80f700f415683df0d461a841aa858706a6036c022898d165a24045b38b7d156e01ec07289fc96fb1a8c353820f0be12cb635186a10b0615f403e8b2c96c71a8c35080ab06aa161c2c1857d06a611b4232891516a2036c022807d131a2cb64fe8acd81ca2e3a156c03d0f7a02ac35186a10d2e0d542c385830aea0d4c1f082ad0bee11b422f8465122a2d8c5a880db084a114a156c03d19961ef401486a30d421a945bf834f06921e943d587a70e9a1c9c566898d00922ac415681db03162b7613f827315e92b3637e87c1170a329435186a10d4a2dfc34b85830aea0abc26e8643020a184c25c8b7c8f7b02ac35186a1048e0924558804712291d9635186a10b0615f41af84ad171d12ae2c3857506a60d04566410b8d461a843528b7f0b0615f41a7834904fe12cc57a860916cd00f635186a1169600a41aa8575068205dc5329061131a042c6658bf7007a305a085c6a10d4641844c68b4b00521a9c35285d503ea042c35186a10d4a2dfc15780ab0d2e160c2be834f069209fc57a8273165a0d7c0738b8e82171a843519061131a15d41a0835502ee29945a580290bae30245f4803d82d212aa01cc6a30d421a945bf80ab06aa161c2ba8341007a2d2c2d9810b0052007c0bb8a6515ba332c5fb8c1702d212ac4c68039122a027422c8b62895705ec35186a10d4a2dfc26c80ab0b6611a434b85830afa15d415780f316de133430986430f7a) (ReplayFast.packedGroup 6 0x2b1e286840a958b2ae435286a1158e185c5624aa1841a2b2c63a861306820d3c14b86a50d4e17541d785a5058e4174654835b05122a8425a8b0b071d2a8636080e10aea161c03c809508b21a945508135160218545814acb841a2c6c63a861306820d3c14b859320ba2b2c66380e1093a0a24531839d15fe002a58dc6130b5d2c4e2c986a30d422c3e2858676961b142c16d4b0b8eba1f1c3998fda8f6f1e743db47c98f3a1f22561c58f20012ac635386a514d22b142da8ac2953b0d542ba834102ed06f62d585a70d4e1a943508b5516b62d5c66c8cc70c2e16d458081bd15392a8e5588b5a94db161c2c1837107c11da6352876894d715d42c38079012a11642d18cc714c606b44d58135013e0284203840b0cd204dc46d49ab8d4e1a944d54a67a0ba31d24fec6a70d4a27f209ac13519511da65358aa314da16cc5334135888232da03ccbfb026a008411a80790d42164c351867905b219dc1aa85750682142c3b4817301891dee1ad838c80f304d41a4834117f608d43bd8209041a0b6c010800b0b5616b42c18575099a2a8403c477b826a0d241a08235041a038416d47118326117e2c690650e2104d62c986a30d421dec22f85a90b4a164c09a8bfb00462c540058acb093a2bfc553c341069e0a5c5534aff8b0615f41b984b2959716a41a0834f052e16941cc8aa794ca2b2a055c6a50d4202ac5ba85b5154d04d622f858f06aa160c1a783490682001c0048bfb15fe04d4583844b080e02fc20680e109260b6c08483a704160ebc13c820f00fe41d463089e3034e324c1ac8c9319aa3164256826f20e52c1e2be857501c2144a3dec7bd00722c1a57fc5a915fd2c1e35186c10f7a196c5864aff86820d3c14b834919ba31d466c828901c20b6c61f82cd0f792bf635386a301562dc432d8b2688bf117c35085930d461dee33c82d90e0231d227dc4fb0d1a1dec3c487de95f3005c0d24af7840617b203cc58f0d4e1a8c1aa85870afa15d41a98451018201e406f8011087217aa57ac6a30d422d645ad865916a52b763e28711031d2b2661f812917a51f0e06380be88bf2fec22f85a31592038458a87c30d962b345654a6b8d4e1a945354acd98ea0a1c60d4acb94c6331a564c34906820b6c106822b19ba31d461f8c1b059a415a22fc45f17f52b0616d8abd957a083222fcca90b0615d422f822b099a2afe1a0834f052e299436086a319ba31d44898b0b0cb61cd255ec22b19ba31d466c8c3f05120b3439a445f86820d3c14b85930b0e160c2ba83530692082410682db01c213345328aa10942114409b8133018603145f1801b043607dc22f8abb9952244e66c84b91835117e36086a70d4a1a8c34b8b0b16022aec5848b0714562734541845f062608fc0bd82ed12252ade32d8b12956b08ac39a4ab196022abe30b8b5695531a9c3528b690c2e2c1a532ca65181a0a2c63e4a9b931a1a9c35289010cb62a2c59785b91635240635386a50d4624024c6c6a50d4202ac54d898d0b6e2d22551c5b50b6e2b02535cac914d616e455f4aa18b2614342504a9f8d4a1a840558b6d0b6a2a8a54bc4030bd52a1e25a8fa8950b0d6c7d74a638d4e1a945318b0f15fa16d457f4a65851231f2531c6a70d4a2a1454385b314fd1c7638e81b293fb2c1c54185b5161126ae54f8aa10b662a5a4c6c6a50d422a6c55749158d4e1a945628ac30b662af23cbc7970b1924065bc8aa90b722d0a3e1c5870b060f841f287c18036401a3dec6a30d822bdc32c8af88073199c33080388f4b00541c047698b0e15d42d684508ecb30fc27c8cdc8db3285c48246b182ba02a400186b10db101562be858309660d3c1a4827f0d4a32cc65f8c8b18a232ec13984ad0c822b9a029c055000a014a393c2fd02b1091e34f82470b6e17e2391c25501b50976240825d01b91c36237903a8dcb11dc295858a8dc711fc06d45d78a661a222b3c6a3057a193a0acc18502b1135e1768684878317fc57842ad8022166484041698b3a0e020aac59d07090526270855708e2162a096c34b0676298a086c56d212a05b203dc4d506c20f0201ec003201a049201cc6a10d4605240b48039012a1a8c35080ab06aa15f41a4803d0052006c069800b122a01ec0c0824908da033c4fe86db02aa04bc09681310fba043c59b8a6516ee1c34184854302d500f61a783490d421a8c2c1803d0afa12cc5b386a516fe1b8c35086a306aa0d3c2c1810d131a2ebc0818c1e82d300f4006801309ad052682f807b13f9042e2ff867880f700f435186a10b0615f41a7834909662d9c0748168807b00f435186a106aa160c2be834f0692004400a801702b209fc086807a807b00e435186a1069e0d2401e800b004209e4085902a80931c8c0d9403d801200f435186a106aa160c1a7804907be04344c6814916ce03942b389fc8293123c2448b7b1355012601e85990d461a8435386a506aa160c1a783830b9a168c24489ab0212263201ec6a30d421a945bf80ab0b0e160c1a78349007a0ab45b381490b6616d45a58ab107ca01244c680e702d1052635086a3055a2d9c3528b7f0292332a156c2ad007a00e404a86a30d421a945bf80ab0b0e160c2d985b516962ac41f2836d06e600fc02380290f7a2d44005891508ca060406786e50e9a1e2c244848d16de2ddc28b904a807b02ac35186a10d4a2dfc01e8b4b0b66))) (q (q (ReplayFast.packedGroup 6 0x62406f40d98312036206ec18901b9036e0c480da82a706140a94151830a05420abc18502ad05de0c1817682e7060c0b945fd8d4e17f2083c187020d04260c381088ca71a9432946638d421a52328c6a50ca1193e352864e8c9b1a94326464b8d4a192a0b8c18302e105d60c181748bef1a8434945cf8d421a4222dc6a30d1109760c4825c85f314bc17c445585fa1e1a0ecc1d9066e1d143df8724871b0cdc2b690350e9508fe2c68add0f19070e3a08336837b0cdc3a6874a826b034c046407988b615cc22a4049809201e4300803b2041012602490090d421a8c30186770a1631d401d85750b060d3c1a084cd05321abc0de404980f2012411f85750b0e04d422c81c3080d08fe1a78341053215d409a8583099a06f62ba858708b208fa09ac75f009332a409a8349068201242868ac0809331d45328cdd06820d3c14b835b00f200ec35386a506921ef416d80e1037a17342e783af039e244c0244355802e12a2116c35b009104d61ad822d17f604d466e838d150e161c2ba845106820d3c1168297047f2fec09a86cb19b108b62c3857508a201e42d88583099a32dc66c8cdd06820d3c14b8c751fee1b0434580950d2e1b2c55f8913087a2aa411f85f7045a1e7c3ee872e838700ec35386a50b0e160c2cb84230b9a41c41f1407980f232a2085c2c7041e082a03cc1c30d4a1a8401d86010c6a12d435183550b0e15d41a08079021619dc33182c705b213d4285817308a218dc1ad8c1b187e32dc0308bfb026a05741c8812b0eba1f1c3814637846a00840624079838600ec33186010b2a1a943508635096a18dc14085870aea331c66e8079095611645fd86690416179c203466986b632dc1c6813500be3f3446d8039080101e666e835b06920d0416382db1f9a03841c6850d00f1070e35186a1038619a43018b0e8cd319a466e41c3838631d42c3857508a21a941a78349198e33643af8bfb026a024c62c8cd504ee19043b446cb8d961a943508aa291d3167480047018446082a334c5830aea13340e18c750e0219541a4834111d20b6c1068235041615d42c38459080e19a41aa817517f630fc166891314762c9404e890291d3161c2ba8ac70ebe1162380ccb7071a161c2ba845106b61d7c5fd813500be2a1c489870091b70d6c7d2476984da2b82380c35b15ea0e4427a87008ebf00ec1a7834105321aba380cfbd08011b76042800a8d5f08d401081cc8cbb0b64106407986b616442058409093e10ec206837709460e4403c8c928c7316dc545438d8bb232da1b1c6a70d462a5c32e410b8d461a8408541c3838600ec0d5866283870d8c07081ab0b0e15d41c68ac70a1a11642048b1503862a9a1c6d00919ba06ac1a0834f052e1a943518cc719b233547fb838d0c822adc360438d99520d6c66c8cb70bb23fc21b1d05d03561c0455e41c38b0e160c1f28a6d1f6106fe7d38732837b160c2ba8591099a12820ddcfad071901e61d9875b1f760d8a020c4b9072100ee01d834f0b5a070c1a985a503fe007c0fc800f001603841a08079012a241201dc5750b0e01e404a803b08b2070c0dd81bf0b4e163c2be8353069e0824106804101c22b1c00581970402004400684391fa501062ba858700f2025401d8459038606ec0df85930d4e1a9435186a106aa0d241a090470d5e0b6c33b8b13026a01040058a4d0c72245446d86dc808315d42c38079012a00ec22c85ab09262aec0de403b80f202542c3857506a60d0422c823b041a00ec09a8c75158e417201dc079012a0d042ba858708b20d54474890d01c22b1c6508ca91f8e05dc03c8341069e168c14b809506a608ec0e181cf0d4a1a841aa8587158a1b2c1c8875f0efa1c8401d81f501ba010201dc341069e168c14b8079012a0d4c11d8ac50386073c35286a103ee00ec020c7690dba185c0d98c748077070c03c809500760104005490d868201e404a8353120b08ec533820c91d301e404a834106a608ec10682090aea161c22c81c306aa0d3c0fc81ff120a086c0cb80db18ea4174070800b007e23a448a8cc691d31a9c35288e90db9241603c8095153923a666388db91b6026c48285b31219236e52985b3148d1da652b809b12211b7652a809b121d1ac602e86b08d971a9435086cb16c21b02365c6150c362c0a31cc3550b0e0d4c06e800d01b5070e31c85a70386331a357c5a7198d070e31c85ab19b218e436e81c10b5a15d42c38079012a1164352835506920d040e1898d0d5e298c09a8617080e2c4c56382db208e082c3348ac30d963e7c65441c38c721b740e181c10b5a15d42c38079012a11642d585a706aa160c1a9834f07c20f9400881090096036c3b48135084a101a3b4c5750b0613343528ca912262a7c55789fc8dbb18e42d685a70b0e160c3b483e5003a1b723b4c35500f2025431c85ad0aea161c22c86af026a2b1c82384070d4e08243b48669013e028447488e30b6e236a526c5ad0b4e161c2c183e107ca26ae00e90068c7301e404a8353068208ec31c490b945e027447f461d8c821872365ca4d013a242a357c6a713561abc2dc85b516751abe35386a516ba16dc59e4639954218e42d48cd88c7331d431c8aa1041a01e404a85870aea417422c8ac7026a2ac47e38cc68c7331d4550820d04123f1c3658ca906b616bc82e82c70d4a1a845358639075e12d41c78acd0d5d) (ReplayFast.packedGroup 6 0x104c2f8822317b52c66024859d13ea1a9c3518b190bda080c58f4b198b3a27d401d86a70d4616542f682031632122c2488383164300141d54ac9809216c41b18cbb06ba176459087970f222d3438c876d1f762b2459f8c970b3a3f4c206843507fe016c5eb4b3f8d4e1a8c1b3840d170a30542f84ac986c632ec4fa86a70d4613d458f84f90406310c2f885ed01c210342c8859d093e2b2464b4b1f80721a8c3508b1e96331a8c3508b191682196c59f4b218126317258fcb210cb22c7a5fdcfbb06d12b26251836486c70d8c02448e9850224421b1c8e919262fec4fa822b15920d8a5fdc6a70d46088c21585f09593112c21d83590aea0d040bb8ac9183630fc3588bfa959315f41a4850d01c2056409e4a8b8e2e1d5c3a9c4ad06d10d8e1b189f5181a00ec5e783a9080e102c56383af081a179c27a836704161d4c163870515910d8e35386a30bda083c2f5840d19aa0d644fa8c0d0076024c62c82030b2a180c66e826d03261c5c7eb8757169a0d9c1b18a8a982b083c0c74c0d86a60d04011802504752ffe206836695ef27d435386a30d4217c42f582030b2219e24c4c9f50d4e1a8c35086771312164457b4b3d8e6e099a566c05d0d7127d659e8acd0076165410485e70812083c1068bf7012631644fa818f0e2e1c245ff4c09803e0eaa5ffc4f5058e14345644b3d959a00ec35386a30b0e15f404985950b3a2fdc21c85f1041e2f4c65b8c9318b2335420989f5031e1c5c3ab8b3c97ef088c104474f8e9e0da25d5c59f0b2927d602481cf175627d2341c68307192ce61ae8b3880eb015c03a4acd959a335435386a30b2217b41078787012631624fac9f5198d2b36024803b05022ddc5664bef831e2fa67ef871297c7088c21c4bb79f5606ca5d5c03b03a6075c0e78c75176e2eaa5e7c42b080d2ede00e81c8975f0ecc5474ba792ce1dea547c77b151e1d6a5cec3b320cd2e3e5c78ba703a62e625c7c1d103ae31c25c5c00d009d2e160c581cf1f8231e401d802503960a0435386a3081a17c4107878893eb165c4fa4b7f8a52144a5bec20d080e02ec0ba4b7b802e0e025bbc025039905d6192817496e3139c26f83a496df2fb45f7858a96db180c28780e1093d2da606280bf16cf093c06f4b65982e30541ab4b638f9e1d0a5b0c4a316bb13d424f4b5b8502072a5acc28903652d5e14781b296ab12d45a9c4a309392d4625a84a309312d2e28780e1152d2d161a2834b04f12d0e1458266967b12b41b54b3b82e6031259bc2f704960d5a593c681164d1dd61ae8774965f0a240d74b2d8512098a593c6410c191ede3db871e962b169c58a4b25876a340a58dc47307512c560f181c8962740b43474b0f88f61a52585c58f07512bfe2d283a8949b0f7c5264af58eae0daa3bacfbf150e1db43ba4adda0060992565c603093e127425f8aa6958b14541b54ac385161e22560c2b70c9d0a7e83e836685370a7c19d829a957f0ecc1b34abd845606d255dc1d503652ade2cc83cb07011dd61d7877495630b043274aaf953e127a554c1f900952a9e27f85070b152a8e7eb8a529543127454fc00707092a5e30184a0951f3eec1b34a8b875e0ea2543c6ab06cd29b609e8185029e162a535c64f0ba9299e145891094c700944f14a57855e0e3252ac5a507960ea2529c1d1031d29360089028948f11bc1c049e38b4a278a4fec28f03691c3e387833693c70f2c1d5491589c6193a489c5990b2924461368262921f0ecc1c7477f8efe1a3a486c3b7071d241614081cf0395240e1de8cfe91b7190430747df82061f7607e86f30d691f4635c873704c51f1e15982988f8b09bc13147bf8b421dca3dac47b01b91ebe33785948f5b14ec18081588f4f1c34398479d88822a123ccc26904c91e561da838e8eeb1dd41d4478d839e063a3c5c4b508760eb23c4c26b0f0901d60648fbf0daa01d23c3c26d0f0b098c3c1cfd903251e061358fb28eff1b1c3ef477d8b420e123bcc5a1002e0e123bac43b07f91dce00b81a88ed30f343b3c01f00991d8e22083908ebf17d43aed0790e051d3612f81928e17146c385407b88c601ea3a5c01113c51ca6008872889af1a6c26b42e78d3a0b9a3a4c6a5209d1d1e15990328b971a942e5436b86b20daa321c69d0c85052e0be814a8d1b1a64346468f8d321a3a065c18101950d961ac836486d30d641b4436786b20d9a1c5c35b07150e3e1ad838e81a3060406840cd830203322fcc69f0bf104160bf81048d0b1a6c34243fd86ba0ff21ffc35d07fd0fee1ae83fa87f30d741fc440186ba10022fac69f0be91cf63a6873c8e5b1d34396473f8f121d9a387c7890e1d000e39f80028e731cfc39c46ed8e7e1bb2384c77d0e111bd63be86f48dd71df437546d18efa1b423a2c7a70ee91d063df87788e5f1efc3b147278fa21dca392c79d0f5d1c1e3ce87068dd31e7437446d58f6a1b52391c7c70f311b3e3e386ce8e1b1f143d6458d8f2a16322b6c78b0ad91c0e3c2856c8dc71e0c2b646cb8f0215b2361c77f0ad90cde3a483368d7b1d1c19b40038d7a000a27dc69b0a82196428c84fa82d705ec0b540cf8302033a1c8c35b072105b60bd816c848f11a4123408181021c9a34bc5510e19175e35185d68d2b0624391469383121b8a0b3c01502cd1a4600b86c28d0f1a7c343468b89ce4102344c2b9209919a60098a8e81bf)) (q (ReplayFast.packedGroup 6 0x2d2621083c906ad2d062d6802516812d1e104831705662cda5a0c1c90566083418b8b39967208322adc55b02ed2cfe10f820a9673082459bc25305e209f259ac1e30b4e174a599c1c516630c5c1064b2b842a0822591c02115f92c7e6038b91163306240c3801d16312c760a38c289633003c0f0804a960f06240c18afd846a02f257bc0e102752bce1d7805295df07440d88aa395461c6a576c1d115d61c4c5294aeb8306061c7d38fa1072206cc07a80f7125125de0c48183030e25dc466809d12712b6e2f685ef05f62b2e29b845a959311cc12885fc955b16b41d44aa78b1e17cc552c5ed153b11e42fe4a9b8ab605c2549c4df151b155c1ab41378636155409b817294fb176427c840094f30d747e24a77850e2eda09ac0d3001a04d4536c08b05fa4112532c24f0411291627186508b970b042e54a25a062084a2e1c423080d01160ea85bb008a06ca2dfc5c30b7d283e0068158941b13c432949ad927e29dc07289ac93f7166c0d149f78a1610223d2c4350f4927d61048319041527ce2958531093d2786048808b04aa03723c5c6d70dde02a43c580fe807300e459b49b5807229b24c8c0391595263601c8aa68dcb00e43724149807205222c5c039206d0d5e01c858a84fb00e41ab427b84fa0d0c13d498b8bfa09444c4c2170411261e3558368930b10344c1c43b080d2526163820c928f13d420543c38786297a480c11513c11ef602b86b88f371ce41324791a0de0da23b2c3590d751ca62a6831520851bee4d080f112491b864ca80f312391a9e4f38a4f02262c8a352c0e10a1e04f2351c991141e046c50646a181a6013233cc2d90415195e5008a8301e62502322c28704c50f0e595811313e504d60068134842308441e146399fae0642303c6070c17117c0c845879f4a0fe22c1c025039515f63c985759f96098a1c5c75706d10d96115820886c70d6c35d4353803a002a1a7c05d1fd50d2651d8a2501ea24ba1a0c659148908fe25a838a812700941d540558436004c0d240498c261a32021c01d001e0784028403b801e160a01cc6a70d46161c2be89f506c6010c1d78365007232cc01d8cc1009217ac2f68223040610e41a0898d0cae2a6c32d8638809301241b1803906ca1674049864500a900ee049803906ca0d8c01d83490c0616542ce805480730d4c1a7859d009200ec02183af13ea30341d5860b08760d9435386a301260d047e985950bda103421a82030cf21a8411f8c55092200e211fc0490b0e182c1b1857508ae27d4606834f0d4e1a8c2ce85ed041e0d9411a80b306821ca41a98b8f06ba08fa350cb3917bd19e62ce803b07fb180c2ca4353869e1674024803b00860ebc4fa8c0d07561a9c35186a10bb217b466e82031312124433c434f8b0e012430583630aea115c4fa8235069e176466e900918e90d3e0498c590092161c30583630aea115c4fa82350d4a0d74115834f0f2e31a435f86c0869f27d402485870c160d8c2ba8457046a0d943528043077a024c1a9834f03f2195c1d7898d08760d7435386a30f221e5c3b686bf0dc20ff4200840d082619642f88af704462f7a370c9f5009230342c3860b06c615d422b823506ca1a940498353069e07e40598043075e08ac02d86c117862e2c5cc46c183a606c2352c365198d195e1d786a50d4624042db85b31559182e02183af13ea00ec60683a88b0707840d2436580860ebc01d86a70d4a165c2e6404386ca010c37080488a9709cc0c8436586c61a9c35185870afa010c2cb85ed17c617aa021ccc70692010a1a0c09300920d8c4fa803b0b0e15d41a9834f03f2080411a81b9079a0d021a4c64500910d0622b83a8852f074c0c7812fa01e06c2022c6bf0f35010e0218cdd19aa180c35086a30cf20b1c01d8bab15ee1654206859d008a3162055c35d0d65011664983670eb21ce47ea40398cae00e2021c3650b620d8c4fa85870b0601240498045025e1c040558005052e0f9c021834100aa195c1ae85d909ea1e443b68bd300b60ffc2098c92868300ec1a7834106910a5e2ce83711fa502ae606800a80731bec01c80aa825f01241b189f50d4e1a8c2c385830afa080c2f885ed06de0f9c21c8047803e2d7a022c09306ca19542d8836313ea00ec35386a30b0e160c2be834f0682001c0048b07052e080c2f885ed06de2e841f38439025e0224023804506930a6436081cb14c904be00480070afa0d240979044808b1a943518089008e01142a586590c162bcc4fd80e31315182e351860b136a25240718a7c8c171a9c35185b515de261c07189f68a971a9c2a5860b136629e407189468c1716d44f7898301c62baa2a5c6a513e226140718aec852f0d8c32a8b07012616c44fa870120be0a5c09f854b0cae3e743de8cd9196e185c3b2860a8caf1a9c35286a30cae00e432c8b31166616d454946578d462bf430585b5154a196c546460b8d4a1a8c5b9865b1651152e2a5860a852f0d3c1a08a9d046a0a5c53287bc8a971a8409f80b90a96310a305c6a50d422dd401c8b3486cb2c64564836313ea1a9c35286a30d420d946458cbf06b219045a38b490cb6195c58e858d04061d5c5ff85f086cb2c6464985d906ba2b244fa86a70d4a1a8c350834f0692024c58f8641168e2d242c6865b0eae2c7410185f104ee103456d860b06c92c7e1ae86a70d4616343ab8367081a) (ReplayFast.packedGroup 6 0x70613a895481cf061c0c18931030a248409d8969022630aa04cc19b001a23e404c8fb9173502660cd8013001a25340158b9103360014009800d03821d6c071894d005602645cb80e70312060c4b9834d03060d1c4de40998eb600140cd8013001a070407180e506d21d6438c819305d21d447d0894d048a00ac155834d03060d1c0738099051a26f604b827514390a365c081790196326c19b828d036902660c481830456026405e8b8c8eb7066c009800d0eb525ce57e8b8c81cf0d640c4818500061aa454387591fae10341b4808f01ce083c0c9494d83823f1c3adc18503820d341a3827504d627120e0cb950206301a0cdc8f9069a06240c18185068e0d4419f8bc50382253447189990eb628140718fc7143a066c5df494d838223e45e28359000e0d340c48183030a0d1c1a8833f129a0b1c628813b11ae29c45dd875b171204740078bfb0d5125360e088f9178a06240c289bd11ae25cc072894d07161cda4dec1c111f22f141a6834706a20cfc7de875b137a2f0453f89cb14e20a045c481af001e1c6c5fdcbfb177d26f60e0875b11f22f141a68189068e0d4419f81871f922e2458c8053177e3f1c4de81b713953f260e088f9178a0d645388973129a3f2439b4fc18d6e099a5fdcfbb1fae0da40738190929b038c130475b8312061c0e7802b00a62e220e0c8f9178a0d6400380050312060c0c28187119224844988a7f12e63ef44ae894d03823f4c5dc8fc1096a0eac5e48601093a128c7ee8bfb0eb53f763bd80050312060c21d809d017e2ed27e0cfc10fb93f4e0c38185124225cc4ae834d067e0a62628c00703060614163811302762eea4b9ca7f000a16142bb81890306061c1408bb912e6073c02981cb171216ac2d68bd9099a2f2425c88e5005625c24b9c1871772250c53f88f9178a25cc0f0819b1712040c01b89550d9e03a46284973830e060c5dc8a7f11f22f141ac834d03120d1c1a8833f177e3f1c464893112e603dc4b8848512de03a40c887171f931ae47e0c0971f822ed27e3c0e501c61e427e0c005160d250e0c18187140a03c44a14fbd800a06240c18fc894ff061c47c8bc50b0a15fc53f8fc692e7061c0c18931000e061409e8973022a2eea53fcfc10312061c0298fbc91f706240c38a7f12ba00ac47d4fc789662f54256896e9f832f047e0828717713f060e780050312060c0c38fc1119224c47e38fc98456026c05e8bb49f8f23e45e2834d068e0d4419f8fc71712003c5df81af0e421c6c3ab8fd706d203a40c84fc7806e41640d74fc1839e23e45e2834d068e0d4419f80e501c61e445df800f1f7b3f045c44a71805223e45e2834d031206141a8818711ae248401589b1137a08ac4e58281036e07dc5e0819b035e271439080e70715272e0c381851242060c4cc89cb01e22ee24dec185030626640c488d7000a02f44de48f9830a061c0088015171223e47e08920937b3ef44de48f9802200545c48a71039e23e2538c011002a2e245388fc182062ee27dec09b176929c600880151712005c002834d0312060c1a88187101623244a1893103ee00dc36786ad012e2bf45da48f9802a005c53888f9067e0d441a68347177e061c13a826b12a923e61a68189068e038c015827511f129c61a68347030e29c25e3c34d030a0d1c1a8833f030e2f1c00b8015177e07dc5c48bc103a226c4538c94301c609d45384bc7869a0d1c1a8833f030e2f1c6338b9b0026312c0fb81d112863ee60818c0e9f5f0ef41d98b9e990f11d464342b985720ac40e54fad86b21ae27d4c013045206a27d2c3d5003e0ea2472c8e501e22332371c2af09ba041484d80ce8823119c28e86e2881f103c20886e29f470acc12681b703fd3e7e2b081769f3b139c26f83aa99bb15bc2bd845699b30bec2eb4cd58896101a668c47d163617f2665c5ad004a2ab41d684e107cd331e1288ac908fa2ab2660c5ab204932fe3768758997711fc06e4cb788ea154422c453b8a764112659c013085608a40464bdb83960c7c1588038857716840d34043803a003c02182bb056a2f6c0d346938436082a021c04b0d26010a547c3b5151d29163288a4509d2127260bc22f0406305a654c20b041a086410a8c61846609f260bc1e30b3608241058c1713f608cc1588c6098b3086c62c4ca59592328610e8208992f08742cf85ee83eb166c00781f5192708740d24c8b8b360f0262cc209041627d462c4c87849e02cc06d4b31863e2cc263ec32717a51df620380170b421df42048b7b09ce1544294847106ad31e62038c7588160ea41d68b858a9e2e12638c21d0b3e17ca634c9f504753166009821b00aa310c62c81a898c30bbc13e4c5d800a311e1058209034a06a462382ef18b931661778c5898bb0c6462cc24d04f9315629c815898a31d441b44c4783520ae40d24c438436004c02a82b9035130fe0048a97093e137c2664aad804a2ab261bc4070bda10742fe447d88fa17f2611c00f03c2306a60fc53106ad306e0d282f7034d305e0f185a7034a00140e54c15804a0eb2606c21904152f7e177820a97b7163c0e54bd788de115a5e9c55d0cc52dde2d68b769787040c01b4bb78aa2155c2504ba18a162a5a5ccc20d05e208225c7c55d0bed2e2e17e820a8de3057407f80a9202e1bc25c2c4e10dc92dd61108b7385a6082a099c2230e02023c17981332089)))) (q (q (q (ReplayFast.packedGroup 6 0x60c09f896b0226239c171818508ce11b435389ef0bc21a8c0348a24a0cb168c56bc5ff204125ae1a3818712d60d34071827915ad418683c85f48f73092423687b894b706140c488d913b604fc12182491372177c4f7475d88da1d7434349ef830606144f7811314b5242609f8585069a19443878189030e171c2e2805320be2ea401580311211417e0c181851366044c5054b2980562ea23d7c13f0f5e2ca21e1c13f030606141e1505d86161a324f8cfe90dce1aa23d7c183030a27c22f1c5e30f5d2f4e33e867b0bfe2f4a82cc22b01851cf639e87d8a09f0874105504d8c021324250504b849217d23afc24908da1d7a52bc4dd14ad4126215840894c30f8c01b4a3d8aee0cfc2fb43418682198432d8a6086830d0451e413f8306061409f8c3aa08f06140c18187122e134c26e89a10c4e269a813c6c9204d410e2bb858909921142815cc9b205541062c281830556172c50547e18b0a0d343f0903f8d1a184c32746278aee0cfc3138662a077060c0c28305061628b431480b8a06f0aac122802b066e326c81350358b0a2b02314c577067e18a433150338aee0cfc816c663202217da815c02d08d6409e0a380d0a02317fc33e500d8312060c4708249147d29760c18185148204544ef490183060614480491f830606140c3891f022a24ba4f8c9f102262972804c1130a4e297a387c183030a061c49d8113124d05b607882a30e1e05b2803c183030a199c32d83c29487060c0c286591203240452150018012142c4fb84990a623ff67ce835681d303a41b54ffb864e08ec2d586629fef14bc8224fed8e0a049a7f5c23503913f7e0438c54857b0af43294fdd84aa037a7e9c05d00053f3e21184089f93110c2054fc7875611c41d64fbd820e139427584989f7317fc33f4c63881211bc2054c5d883a2c5a391c7230e25314623985fc98131ad43748fcb01de046c1324bfb879a30225e5c771080108de11b823104f92a562b8857315292f1e1358bc583262ece085826496df0b1c1054b4f8b3e317257ec20d0cfe08dc3314a9388de180c4f98603152e2a4c24f4aef86ce0fb43bd4aed895e40a253fc00d1f6129c61ac8b4e943b170c2a884089397168c48949c58b4a0f2c2cc85d0937b26f402b805f179526f65f9805b1769261e0c9900f036925ce4b9805700ba2eea4b9cbb500b22f924b7c1b512d3099c4aac22b12912536029804d001e07e249ac57f0b1215dc2c28b6f00c600341f38b8d077a00da3b5c189030e00343b5804c920f060c0c3893501ea2942405c26f051907060c481832021026604c880b0381235e2c281890b12061c025805300220f82405c05917a11e0e0c481830046112c05f476b803e16140c48589030e0f840cd8052838307042868c3a813302640e04751876a161e0e8829e8383070465a428d8f0609920e0c1c103060614030805f17ca0384490813b058e017c02d8bb5031206143348be7000209ac7e741c1838215dc0c48183030a16241468451018602fc31b822b000a0024045858718da2f2c6098059101630ba2c3c183030a016c0308bbb0ea204ea146c1c10312060c0c28023017a2c1c115858700b601841468bc1177603844058bb8851b06242bf8132838306240c181c1017e02f42bb8589160e11442c3828d11ad0fe61358264851b06240c2806103062c1c05f843b081a13d449083f90ed63e844838c290d4a0a32490c183030a176466d86a51875241e0c48183017a08ac0da81b1120e03841438c04920f06240c286690016003414388f99722074460348d780b62f422c3c22b030606146368c130b0e2f2c02c8c2f01c2202e09d82c720ad161e1a68189030a0d440c386690b0e0034025804d07aa07e22c3cc13031206143348c4f18da0d341a8833f030e2e8c0fb81d1052a0a1c0818940838306240c280050042006c01185870382082c106820f0456202c6178c6d174601645e5866915de313a405c061187507060c481850382016c030880b177507060c48183030a30bc02c8bcb011219a41078203018610ec0e04751858e06240c2822b040602243a848c98c0216522c3c009030a060c09d82c7004213d446482d90b0e0824115875100b631b482b8c128ea32ee482b8bc08b0f008c00d8021081a06240c1820f043a080c061843b0382016c3a88bc883830d341a881f718da2e8c64f8c13189e161c0e048c9800a06140c4880b844602223a8c34d06a207dc3a8828d851a31fa3a8c28d184a318c5768bb28b0f07445758712851b00042ec8586838331b45d18a53189d066e1a68351040200740fc40378b0a06240c2857f030e23e401b88d711920394259890682d7153418a816a813306242bf842b026500de0cd800d11f200142c285770312060c2c4857f030e02644988037012e07045e38afd16dd07060c38183013224c40c2892111f2066c01b8111012e004c0038005069a0d1c0e08c2717ce1d446038183030a04f40c38931069a0cfc242897101ee25745838294838302640cd801303820da43ac86ed04d603b20e0c187030a24841a68347051900de00280070026003401b8187030a248440581c101d2261a0e0c34d068e061c0e0475b8396039e2c285770b5616b42664037830e202c5cd8c4b01ce0b1c35c87370d521b3401b81cf03a2075c6338c8d0b4e072c140826b04c11d464b7828d81d2) (ReplayFast.packedGroup 6 0x247c46a8829132e27744ea811f0a861a7c236868709b600b43d4873f0d8e0f1428b8515200908f61a685850092194c2d8813f0312060c0bc8185030e048c09088cf103e245c4d289990d3e11b434384db005a1ea483c873f078a000c3ac81b70e06145c56241b7809204fc0c181850a8214f405c8627134105b60c1818514ba04844d3411d8b0a0d3432740cb8b0a0d340c280cb0e92277a065c049027e16141a68183030a04843a489a6809304fc2c2834d0312061406589db11b201241228249136627bc08e87490f5d04760658049027e06144ed818911b209244f7811d048a26cc11e89bf066a060c4d18187124e0cfc26e816d020a03c43a389ce82db032c0248a5b078606140c488d9048626e409f89db049227bc2f089e70a460ccc37c87cf060e1a120b0c15d02ca424c082411d830a062446c82451366061c493858906a200b483389e48093060c0c280cb1346061c493818911b2276c09f834d068e01240b0809502ba026c04e89bf13d20cdc0db833105c20b7c4dc89c90ace1ebc26e811d020a00ac83589b2823b0614065804902c202540c189a30312236404d89bf013a27a419b89db036e0b7c4e485670f5e04fc17089b90bbe27bc05c811d02ca0cb418486f70dfa1f6c83c816d0bf216d482f41b78306061409f80cb0092058404a89a30312236404d89bf013a27a419b80b90d3204740b2815d13b60c240c389270b0a0d340bc81b7061e1ebc15181c30fb640fa187c4dd055e0c3a19bc5770b120d4419f8ffb0bee115c153c5e3081106de08e81850196060c4d1818911b2058404d89bf027e059404a804913b60c240c389270aee0d340bc8351005200ac01689b313ca0cdc3d7869d055e070c3ed84d302da02e43378ffb0b7e2eac100416d830a0d4419f868d0c2e273c0db823a823b06140658183134604fc4ed811d106a05b20b0c1850196276c09f81831346047441a816102db195451e80b90cca1aea0b0c1850196276c09f8183134604740c389270312236441a8161005200ac4d986b90e2e05b417082df1372063c4e48689032a12ac5f3416d830e061406589270092062446c8161005626cc01689e5066e1ebc157869d13b6060c4d18029061216141a681790b120d440e187db09a605b433785bf07ca07fc10085ad175505b60c280cb13b6060c4d18309030e249c09f834d02f20cfc05c8fb90a9a05b415344d3830a032c4ed818313460c2409f8a3d0172153434743378b0a172a0b0c585069a05842b581850312032c46c832d0306268c0c38927069a0cfc37180f1054f0a644e74161830a062406588d9065a033c36d87db1936276c0c189a30612061c493813f0c260a9c3d786e301e203cc0b089cf13da1a3431980b8854f01240c280cb13b6060c4d1830902f20a8c269833705c20b7c4dc89c90bca159c30f82a689a7061406589db027e060c34f8699170e27bc05c866f0bb60a9e31285948547061c0c280cb124e0a8c15389cf139218a42b34049865a061406589db027e060c4d1811d0612062446c83c309a6158c291851f0d4e27ac1839033017219ec2b285f5019e1b6c2e387db009117d60c38185124e062446c8835005a2794543836d1939171e0c280cb13b60f0c172869b0306268c1848187124e16141a6817919360cdc157856b8c9e1eba2b2d0330cf6060c0c2813f060e032c4d1815d1849134e1e184d3060f19542bb833f0306061409f83c301960c1c4ed44d3830a032c4ed82e50d36060c4d18309030e249c09f8585069a05e434287cd0fb21f6c0de82a3055e273c3d786290172153481f432d830a032c4ed818313460c240c389270312236409f817906a215ac2b4846708da118435389ef13d217842ee83c313760cb434287d9037a0aac15789b30f5e171c628432d827e15dc0c18185067e1954183c65b059717dc05c40cb827e06240c1896b0e1e044c47388530aca17d4269832d05960c1c81d87af09ba18ac1e1900909ae1f4c3ea87d9061a424435e9027020a051c23086b101951af609f896b0226060c0c488e70e1e15942fa84d3059618ac80483c309ae1f5c8158a4b0faa41e41838a19060a28b4014802b14163e8c2d885c90d0e27ba315c13f12d61c3c08985650bea134c0c18185061602e41838a19060a28b40c488e705c618ac4f786bd0d4617942bb833f0e5717dc331863120491af6236806904261cac8188c9b0f4203442fc8029005616c47d18a0a8c5715dc2c48351067e176c2fe85f70782198a2fac189030604fc4b5811311ce061434f869b13de297c2ee85df149e023c0358b828acb06240c1813f12d6044c4738577030a0cfc12182490d4627bc2ef902d0312060c09f896b0226239c12489ef030a090c35185e1149e01ac2ef83c30cf60d043808bdc89a7060c09f896b02260b8c3878179030a0d1c2bf85f50aca134c26e84db14b21ebc5258627208202e40de87e10caa116c80345f5830604fc4b581130e1e06142fa82a3055e0a9c51687af144618a405c85670786402480384d70fae1f343ed86bd0a8e296431590348d7b06240c1813f12d6044c47381790d8e11b434689ef0c2624222b3c585068e15fc2b38fb908b517d60c48183027e25ac08988e705c61c3c0bc86bd0e860cdc83c902b144a40dc09f896b0226060c5058a4b0b120d442fa89ef20cf17242fe4a258312)) (q (ReplayFast.packedGroup 6 0x6240c188cf02f205b42b6846708da266c2f089a482db060c0c2816c82c3032c09f804901a2046c0c18187030a048448b82af0312233c34e8179031a1a8c0b0816d8a32145c4d485e91335058609f818503060124068812102f2032c34e811b0312233c0c38917055e0634351815f017213742bb834d06a20cfc0b089a902461c0c83c85df0bca2694124875d02da0e342d8898f05be17dc33189930cde06542ca85ab03f10636170824303790586065813f0092034408d8183030e06140908917055e13740c488cf0d3a05e41728685037a1f5c12482430d8e269435184670bc2266a0afc0cb027e0124068811b0306061c0c28121122e0abc26e8189119e1a740bc86670a820c2c0af89a90a320b9434287d70fb21b1c0de846708da090c4cd89a50bc21a8a0afc0d1061601242a08667019604fc08d8183030e06140908917055e0624467869d02f2057c28b899b0bba17a44d286a304920b84589415f827e0124068811b0242048c18585410cce032c0c18187030a245c26e869d02f21dfa091c1850312060c467846708da266c2ee89a4823b17a410540d183120614024813f0246045446a891f068e15fc08e85190a2e145448089d908b60344015815f135d034609f8049023a048c08a81850a2e275c28a89d90312235406889dd08da0924065891f055e13740b0815d020a418437e415f830a275c0c488d5005a057c4ea86030b7d05860c4818511aa11b412485850afe033c64d87a90d0e16cc259836d13a9057e0c4818511aa16142c48029005a407c4ea411d83120614024813f0246045446a80d113ba150c065891f09ba1a740bc875e81a30614024813f024604542a180cb123e137434e8577030605e419f81b702be26bc08e856d0e061b1c36487450fae076c4db80d113ae17740b0818d1201076e0db8185069a0d1c2ef890105ce41ac4e140d18312061446a85850b12090c03680d1083200a4016835f13aa17241f34161836e06142f085dd13761a14480411d809204fc0918115030a057c4d7818911aa11ac4ea85c90239057e09f8049022a06dc0c4818511aa150c065891f055e137434e8577030605e419f816108ce275c2ee890102be063632a86590595057e08a8185031223540bc891f0a8606dc0b0846713ae177448085e1137600ac122818d0d0a057c3e9830d020906de0c285190a2e24042ee89d682c300ac12281610ada1b24067418d8312061446a81790ad2119c4eb85e10bba26ec48081bd0fb21a12091c13f0092247c2c28189030606142bf88e1132e048c05c823d03b6119c2368a35147e17842ee86a30cf601a45ee80e5086a12cc51c41238306048c501818911c2032c024813f0aee0cfc0c6846708da28d451f86630bee1774808418d923e060c0c488e1005609140c289970a36137434e857702f20d1c2bf833f204e1f643d5856d09ee135c480845b0cde05b451f811d2042168c331416d8b6a1a1a091c1830312238409f81850b120d44091900d04861a8c2f08a3508ce08f40c685fc824701240c18185132e146c0c488e1019604fc48f82af09ba1a740bc8123017215040b68a33036e076c11e846708da118451a8a3f146e17842ee8ac90d46240450a82e90d0a0c4c5b1423d827e01240c181850172076c2a089970a36032c48f84dd0d3a05e41a3857f0d8e1f5c26b890108b6180c33f41db868e15fc32a845b148506de0c1818911c205e42d885c9036d05b6016846b204e15b2091c049030606144cb851b03122384065813f123e137434e8179024605b42d8818d036f1d7451f418d8aee0cfc2de866315ae17da0b6c183030a265c0c488e10b120d440b685fd147d05b62bb834d02f20d4419f846d0ada409c33185f7005217fc0ff82010b562eaa091c183009215dc19f853f0a7a28dc51d86630bee410c316862f054e19f208ec58906a217f2065c049027e16141a681890306061c0658115023623844978a41023a172c3298749146616c451f900d0d0e40ac3d4411d809204fc06581150306046c501813f0092032c08d818703060454497818911c200ac1228a410b0a0d340c2864f0ca6168c08e812301a201a403586a3146a17a481089010c3e188c31085ff06820d24612412383060624470834d0b0a194c08e85b1030e24bc01582450afe1b7c64d872f0f5203942fc8a39147e171451984db16090476236846b147e171451940cb809204fc2c2834d031206140b686530196047448f88d5031a048c236846b13ba17144ea41238312061446a89af0056091409180ce831b06240c288d5135e00ac12282ab0306265c1a685850ca616c40bc834702ba058c0c689dd0d3e1a1c3dc87ab15a6076c0c5827104fe270a0c6c189030e17140298b90824706240c288d5135e00ac1228183132e150c1a685850ca616c40bc857f030e1b7c64d86c90e5e1ea42fc89dd0b8a014c4ea8b8109b60f142b6835f0a2a12cc4ec411d869a161402486530b620474309813f0312060c0c281870242233c48b81b7131e00ac09189a50b8a014c5d441238306061c0c2813f0092048448b8189119e00ac12282ab103e048c0bc869f08da1a1c3cf87a90f561f6c64d8ad301a2076c35a8fbf0dd21b540c690470172199c82e418d8d8e145c28a8fe9031a01da065c13f009205b41a685850ca616c406585cb047a06240c18179030a) (ReplayFast.packedGroup 6 0x10ac204850509fa035c22c413581a6001c204852f0269176e35c85da8f530ed43a947a789ca041a3d2c3b50ef51e862b7857b08a11e7e13984ad01da1e7665f836a8da31b442a5452f8a5e022a3c8c40d15e91e1683480b88d571aac0db477f817e0c940b9475da08a021c3ae475fa08a01f43aec52f08111d3e044808d0a7241123a5c55116fd1d260e981d119e50d262248348812302243da80908e8f0ef40eb87908e8706140c480888e7f1cdc7ea472d89be12ca395c70d16991b46368871683cf079c13e42f785ee2f7a394c2870dc51c3e1d986f786b21d3a371c2630f0a187e399820f1f422af410440cd84f6033217cc2f90121033630f80cc8dbf0a2c351ca670d1f422c30e45e580c20d642e286bb0ec21d6457744378ec20e3a214c7610eb22bbc3cb441f876a10421a4c41f0851035e20f840708ea1792066c0cd01ae10dc1a44633862e18ca344c339068a0d0c14c8201039512362c8858f091918ce18c8b7688630bcc82243498b2e0d7c111870117ee331c1a48deb04d618ca1a4c59717ee331c3808223004a002c0068431069216042b88457199510c62bd8cdd19950d262c88667098a165c1a484b30862127c2f8825d8ce60972319c2c7000e038429d840d15ba0daa29dc5f101220bd429d4437819a035c2cb842b209227dc27e8436869316442c7800b06920d5c246c4bf1f3a12721a4c34917e910de111870117ee18cc12ec2f508b5089e2058c631519035e0668deb06be16442e5848d01ae128424c80070446089c25984370a6a0242113c35f0d4e09ac2cb858509ce13a434485910b1e18ec1498bf7045e16442c7863b0c6a0a442fb8b7504f9035e135859706be1644347848909be1a8c25989f30a6a14cc06b85fd20f5035e113808f0be2035c12e41e984fa0a440f446a78ade15c425946a38af61604259468d803a072a0f4c1e9039512362e585971bd609ac1af85910d4e1a8c36f848d0cce139c27486898d12372c3468e088dbf09ac34746db8eb20da2364cad1143603cc4a946c78aaa05c2353c5cb1bd609ac1af85910b1e1a9c347848d0cce13a431a80cb0e011a3e2cb868e8d7b1adc13246a78b96165c6f586a384d6121434746a1803a2daa347c3590e0201e41638adf1c2e099439b8fcb0eae1e4c1b5836907da0ecc70346878d0e2884078895a8d1b12e4710468995b22ba470b83b31c16190470642b5856a0422343c0f701ea24aa333c49d0cce128233ac10712b119c619281768cdf093c06e46678a5212ca332c4bf07a2024a2bac1910aea1c5232dc3270bed190e0a280908c730ed45c646338856331c2f8463184da189a317cfd71f761c340c883690b72183a316c7a70c2118ae38b86298e6e189e0c881cf16b6098a312c739178d188e0f680508c430b04329461f895a387a066cdeb1bee387c1118bf713ea165c11d8e1704a20934127826d03a629ec06688ea8bf31c642a545f583a2152a2f2ca6d0119178e1da83688bb71c5c0c845cb88562f3c824855108b215ec23a81328b8f14a429884088b8b018400145bd851e06cc3db861c8adb12b45fe456b974e0da228cc7370eae146435c4569841208ac0d8456783a2294c0d88365841e0d922b2c50b13ee2a4c20545638a520d5a2a1c01f07aa0eaa2a0c20f16de098229fc26d0c8914f613181d10c721cc228fc1d30a9514661f9836a8a2b0cd43cb44f78f2e0a1c26bc6bf1f9a134e4aa81b488cf3f5c7e58bc4843f087c5b9442988520d5a230c50b209110660bf8a5688230d6454343c580be1e721e1c023187d0e360bd8728808707840214181830210421a4c01512690d061e38b48866f0d6483f40cd8492033219ac35b00050cce2118a1c866308cc599432f96822dda196c22f16550cae00686a086530d6c02040b989ba02e20fec0211fd507ee0fe834b03f50c4e1ed8aec861f08745a7430b80c229f2183c59b16690b9e00f874a85bf149c26b42cb8b3e0152065c31d01950af617e8fde855713a415e42a78b5a3052151c5a51f4909c62cf8fa884870ca47cf40938b5a024a11ec2c31419084e2ce87a483b716845bd40818a6a02020dec4f5096a12820dbc3bd06d106560e581cd03be0774630418d88ea036a0b6c5ad0b2905861358190819b11b40668cad2095057e25c838e827f14b422d412385ea19c422d412184b616f4628411d8b1e106c1c080d188e2101a065c6750aa617da05cc2af0c8501262bb8183030a0cfc09f815f017240b40c18185027e057c05c804901a2048408d811d019614f44d08123147a19bc2ca85e50415048e2bb833f0c5e198a08ec6551479032e0c18185027e057c05c80cb0092034408d81870242245c26e8189119e1a742bb8179067e05841958305132a05b408e89a90d0a1f5c3638461133a2f4c2fb411d81961a7409f804901a2046c0908183030e061448b84dd02c20cac0af80b9060a26540b681230e5a0cbc0c488cf0aee0cfc08e899b031a1a8c2f2872a831b01b4109416d8306061428c85171352266c2bb833f0bee198c31885e282c3060c0c2813f02be02e4065804901a2046c0c38121122e0abc26e8189119e1a742c2857702f2162419f816102da1a8c17081230a32145c28a89a91336267c2ee89a50f7216c42d989990bee198c1b685e30b520f82091c7d9030605e40c2856d0d0a048c4d4416d830a))) (q (q (ReplayFast.packedGroup 6 0x9824f2c59d1e3d2786497859d1bfd1f6613687b68f9b0384762472984da0104033899d0fb2043c49389e10e52019c79985990f99278603381ab125e1f342cc8e0e8fb31bfc2cc80e11d551f3e1ad84410d610c36020835b1d360c344f747cd8082019c78f8eab125e23544938dfe84871b1c80c82430cfd1eee7c185991eb11e162cb89e08e77167c2cb8f108dff038476146f981c23a3a2f2c5971cf9149e0708e34887f05f40bf80ea817302e437f8104859f165c79e414b825613d424c411781c2288a020c11700820ecc0a582cf0bca0b7a207c59f1c950b7e070859f1d290b3e1d9835b095a09bc1b487590eaa1d5c37687390e4a1634077826304ca18442ec82ed05be0c143e6873b0bca0b3a0a5c0410766052c08b430d91aa0c2e02f86b882970d6c09884288083045c2cf859700823c4407084ad1d22052c72340418b2e045c020826b06b6038450e8e7d00c21ae446a87d90a81052e030826f06b6171435c86a90f621cdc37386110c1e098c13280ef01da0a2c16680b90f760b7a020c4ad04d6267409886eb0eae1dbc3d880ef01da1ea41b4836b0c22183c0be852705da0ec4209869b055e010408286f9061a1f3c80a840f05be052c21f830a8083404c1ad86b900c20fbc0a580410f09045e033835b14720ecc2cf89e51e120384256826f022e3a3a4f2ca39076627941c5c4ad0715279603380e11d8e39d44f28a2d1e6d045e1b487590dda1ce400180ef022e099251cc0670012001c4f58a39095a09bc098899d0eb21bac3d4836901da0ebc08085971a5a03840268a231fd2249c6d380d31c1d28f64978dea8e7b1cf41674a398b3e28e251dc5971c6928e62cb8f04946f165c7384a238b2e3b0a4f5c5971f0527a61ad8b9c8f3b1e747f449e780ce3e124f2c067125e23544938e12935f24140b045418e2e1cdc2a08192930f08ac4c349599bae24bc74f49538b3e16746bb46458b3e279a033c9530c8a26bc4ac805913d226bc033864512b201646bf495992a6038451180e100ce3a4a4a9c59f0c8a019c4d7895900b201746aa89e50b2e0a1c4a98d7c92b319140708067135e358c4f5859703563a5474889bf0e7225624a9c95312dd19162cf86449447168475749e98b4236624f3c59d1d15277e2ce8ef68c8b0d6c35c873713be038403389af0b3a35dc7458e411dee051c4dc826f0c8a27a24efc59f06b61aa43738a2301c2019c4ef85971e223a4425689e693bf019c4d789de8eff1dfc06049b982ba1ad401e8707058e049c10684f51371268e0ae89a2946712b48024a23866a25624edc4ad0c5d25ae2cb8db080cf288c13680e113b6019c1ad896b0d72016471b4a2381c2276c033835b144638e24edca3300ce26bc51b80e11aa6267449389db03a6058438987151f423f2c36089551fa928de03389af0b2e3572519c9af00ce357a510c95311cd27662af817280cf019c07089d9144216741ad8a33146b1ae44ce4a3380b2015c4cc4a2193b203841ad826b12d61ae402c8ed293b328841ad89af01c227644ea826d1ade26cc6c6892f1a9927666b8826b13662764516c7d703a6289638d8fd702c12886070806706b62884480899d0d72016402b89990b323b2a4ccc99913dd24062ce89009443019c4d78d990b3236ba50ec5971d99019e5108a1d133a09b41ad86eb0eae1ae425680ef00ce0daa510ca1d1442254c4ce4a21943a26bc1ad826d01c2165c6b689b31a9624bc4cc8d8a943b2874510859706b603847668a2380b209ac35c896a944326bc1ad80e11ae209ac4d9872913b12876098895893e3016413989f0943301640014a158dce1cc20a8c15105e62e2a506c04d00a2280e12c818c93df3a6c4978dd293d7016402b89ea93db0a1c4b7c7210e6e25ba4f5ce89125e37424f4cedf125e378a4f3c26f1fd127966a1892f1ae927862cf8e4693bf36bc2cd8d7e93bb3f6413249db9a7e24bc6ab49d99b1e24bc6a749d780b21ae21c5c38b1339275629f8fe50fad273e09587090e6d272639b82649387142c20549538766404c3ab8952937f3a2471589bb84de19124dcc40b136f08ac21d86b09367264c02e815d08763efc7d9840b0e0a083c27a820b058e04aa4d7c0e1133d26a61438e62934f2fa40b049a583fe06824d1c4b901fd2686137826489af135c3cb499f800e165c2158bcf04461c045fb8ac90a752676136896a8ebb09b43ae499984da1ca24cbc5110815264e02e8992932b0a1c29e49939f660d94358498f876610424c1c40d13061dea4b5c7170e6e2f124acc3b30ec21d644a9c77b130a2afa49ac2870dc709ac37147ab93ee142c20687aa925f00243e9492786b62b3248fc6b911cd24260e981909203165c7af48e783a61c5c39088e1831e0d9436048d9836a08ac32e48d584d6163c004862a919f1cdc38b8bc68faf074c3eb47e1839a0acc0e447db86b63f4a3ecc2871e791f5e14381b285230a440e647d3960e1ee62c782350d5e07f45a384aa8f6f1c6439c8bc48f6b07240e682b304011ebe11a8bf68ebf08d410446258b3a3bd209ac04d00960ebc0e7829e82631c6431240d781ae10ac0038409080e04d423a80dd13c20d14098875e8f57102c21d8bae8ebb1e4c2338b4c826b001c09a808d01160bf43ae40d781c2035a297c26b0af904d600384090262022a06bc0d7085604d206bc007179e) (ReplayFast.packedGroup 6 0x2b9617a85ec95c710ac2f94adf86b2275a56cc269039e3f8a562c1d3150d134e2698fda950f2a1c7ed82c704160834107822b031e403c5974a878e661cc47d08fd7158a2cba53dc3d3074d296e08180fc8953001c25446758052040c33a44a9949608741a3834d095104ae0ae812a94af015c6b74a4b800e08746234a3d888611242818356946b09e410e81a88a07109c281840893df3a0c2ec8e7293cf16a481248e18d7e1c6447049bf9ce628b47c049b984d607f435781cf050215d24dbc2cd168503fe02e815d01fe1ad23a6c74d036926ce02e815d14b61ad24cec7390e3200243134323864618d207fc6f301fd1e2e166834e8f0b2fac62c8d448dfb0b6c024464380b201746a645418d7e134a27bc2d50409124e58a81e3034e2f6c0d24039857200e218ec31d0cc5103e62c821b0e850eee5838235065d0e2e144896e861b171c24c42df892a1652157c20f040907a61438fb682970384718411784de3c0206bc7310e1a236a033c04100ce39b403380d7020b038471b40d781ae0c342c8858f1756041403381e9095a09bc08b8d55000e1c04111814a83d3019c207414b858e099439b86eb0eae03bc321836a820b0abc03380d7095a04143c287d90eb207a2082c105095a29b403385910b1e2eac0a58dc0855f019c51b8e75020a167c722410584de12b40338131133a0e2c3ac87b10dd60ee41dd83bd06d6183c7f480ed01de14941578105082e1d1437e41e98b1e0024249836a829701741ac86a91f76150206bce7f00cf167c020806701ae3bfa033c59f01c2035c749859f05be12b4137827b00ce052c030858f00120d642e28c090eb20da41d781e907550b7e2cf80d71e2d019e3c581ab0b3e038406b835900ce0b7c25684f7137d019e143878b06b2019a3c5c59f01c2035c74980d70b3e1e2c6f58a6d1e0d1e2e1ac878a80cf0184033499f850e1f424acc0e501f114665fb8a4b0e0113de28c84f6925f0a1c7e047b9877a10422a0c58f00120d64802849386d210341d7840909260eaa0a5c59f0a82038406b8359008216442c780091dc23b8c7448c4914da31e46f0843b0892110c53d805d02ba1ac44f78fbf0d5a26e411587050dde039410680fb058e12d40a545418b3e15042cf80e101ae010477d8c4d1d1a1ee46f28f01095a29ea3cec22b05022dda2a0c0d7147a035c29d80d706b2163c0048f0718ae26da29dc0e11d250fc6137857c87d709cc256811788261e7206bc3eb022e035c186c99d0dd609b40c5858f001209ec4f3838b095a0ebc07783ab023207a6249848915c507962568fe8822f0fac136854101ae0fac3ec875904da062c1ac858f0012045c13d80e1071612b41d7836b07561034249848908122b8c51a83f112b1045e3ec875906b2001c51a805700be03840f281171d3e30bc6b585b1095a0cbc380822306d6331c206853a83cb062c13d80e10fb21ec4136858f0012165c4cf8bbb1ada35941978c79071612b466384490886183c4f785b315c9035e1f5826d03ca15041ac89b3021e2674375826d095a3fa406b830d150d035e02083e9133e035c4978d8683cb0fac4ce86eb0fb21ec413680410b1e002400380e1185a165c1c584ad1d720ebc1de862f11b603b45168cff0e623afc0808e9d04ca014416381e50416083411081e8948712b451fc10301d9279e1ac8a349367017451a4541850e1e1c107820b04120b1c1158fe687d72b641f58a430a82017403089b314da3e124d9c0410012279c7094541850e0d6435c854081af010470380d71a8d1506135854087d73cfc56c8a3f07d624bc70f49938b2e386246ac2f7057209d2321c40d0c850fae02e83590d72163c004826b11aa26cc7d989930a82083c21d828b15be01741ac86b50e0e05741058209058e08ac09586b107d60fd452b4adf875a132479c4a3f95b228fc030835900821ae446a8f2e947f0d640208f6d15be28fa574c5971ee92b7e13589b295bb113c223835695b303847694ad18012163c1d68fc70b222b42569c71702c12b462249000939f273c1334acd8a221022470c1d311c12b161b2818e956b01646a44a8d841e08ac14b4a878082381c4978f2a83d308cc0f44a7d8e4206ca53dc35900ba057435a90050e0e1034204840709ea10ec09589550d6129b62c780091471297e02e841094bb0d648024a5b8e0e04aa52cc7571339295e2c7800900be1dd2527c20914970b1c55a44c389860f4c1d54a3988961e0c63c49b798f226dc1974969881628e4203478b850e163c004805d02ba1ae4356873712d21e2a521c0411eed279e2c78f7713ce387a520c2c7168528fe0208f2f125e382a4f3ccd313cd27be2c7800913dd0c8e31d8323171d28e62018aad170a0a9a511c4c3075527be2e38ffc93cf33542258c7493cb167475847db80c211043ed8bca93c30adc32949af863605ca020c59f0081189614380678d7225ba020c04100ce18924ccc0e11c551f3616b820c80cf1674033430d80c228d2033c041061a1f34033899c8e071d1438147cd8b3a3992394c0090f2e15f438c89ae80cf0104033835b1cbe038435c80611c5d0c362ce8041061a1f34394835b133a1ae4030805f01c226623e6c901145a3c92186c1ab0e520d6c46a86b900c20384186472993ce0104033835b133a1ca435c89d513ca278402e87cc920b1c5c39b8191120a)) (q (ReplayFast.packedGroup 6 0x16e44d640a388821dea04bc35b06ba327a03ac40d043a19d403a820f01460d7c2c2834d0b120d4419f809703ee0a540748b95180e04d462482870f060f8c62683b511f503a61a8834d03ee06241a38275045a2e4460588f90b0e03a4135802d11d508b61a6834704ea0d3419f829506b2060c0c2822d172e0384135828717263ecc50d8111138108b61a6835103ee040c3cf8c7701d306140c381d114a6246449f87170eae03a204bc18903062c8c1ac820f026a025c5f080e1045a301204bc18903062c8c10780e106b20d340c18185068e061c04b8b8d17ca09d4081826b1f6624ac088891a812f0d641a6818903060d1c0c38275053e2e4c081826b118e3ecc04b892a853f0d64116c05d0f0104d61ac834d030606141a38187172a301c5f380e104ea309c0818fd302ba24ac3ac80e9122d028e00480070312060c0c3804d009604d41d780e1184e301c0518b2314be2f9a051c1cf075e0d341a881f918920f542df8287189a0a7c11640758cea0874107840d0306061403a80a30092102c09e8203058e0d640c481831186001400680bd12e6179c502c973069a0d1c1a8833f17ce309c6038bbf02ba051c01e48c38aee16240058fb1003e11623c6c3591465028e03a820f081a026405185e786b206240c384110d520ebc7eb878d00a50a7e25c860118bd028e10e8c56810b06240c18b230aee16240b6845880eb19d410e820f053e02642018085140a0d64206807506b21e0203ac34d0312060c1a38351067e2efc03a8be71646030c6248b07180d021633a829f0806026410e820f081a021400585e7004a008c05188c3158e2e4a461c00b004a0d644618fb514a62b1c61448c3958e309a051c351069a07dc04c84f506b22a644618be7180e26cc0ae82c708223efc10690170456028c016802f2039230e1ac81890306061c20886a91fae294c0c78beb181600bc018815d11852a6604c8a0586b21e045ca49b18d723ecc390825f0369179e2f38ba891e72fc44d98c108bcf026420883b50bcd19d61af83a38b1215fc5f1429f843a083c14f8085081a060c0c2813d0746102c0248347067e19d416d800b07422e823a8c26b17cd19d62bb858908b1179e2c2857f06be12cc1a6834704ee31346558273095a19d460843a3881610ec0c481830f062c8c5d483a3151e31aa1d1c3a3180e1d4460843a387462a3c62643a383a20a1c5f7429f881610ec0c18185027a0d7c2c4821d041e10342c2834d03120d442f385e107461e0c59183e303ee0a7c4798c74853f0d441a681f70b120d7c2c283e3053e23ce47985d0853f0d441a681f70b120d7c2c283e3030606144718c3f14d60a7c50289b1153204546134c3f98a6161c6374a6b83ae075462443a3987e102c21d8359081a31641d18a6b18c231d403a8bf5175e2fc263acba5175e2e7a630cbcd175e2f2262cc0490306061409e83fd188f0d1c19f82da987f0d7c00c800a94d715dc2c485a508b123ce2c2834d0b1223ca50bc40d08211b660c481830db123ce2d285a307c629aa471cfaf174a0ed465146d9942e1b6447980a111c51b660c481830db130962bb8189030616240108c2388a202fa60fc4f5058e012209ac189030e04d23aac7590eaa1d5c39c87250b1a099432f8610982b13ac0834c09839609340e642b589d60ad212cc25901bd2a262cd8a8897d3137c299835685f70cec19c827484230bec22d40cf89b200bc2dc8211019d2f7e2cf81a497b716840d2420584360812364c5a50b291a1e34386c8979714a42a98356825f07440978190825701740954bc79e363a4c27c8f06978b3ff422c42bb802e0aea5c1c5c717052e9e7248f1909723bfa4ecc0bd13b203020e2c02103892e7629a904485fb0bf410340b18abe02c40b84b8f84c61ccc7d3815e971713b432545d78bde17ac17f85d6970f164c204849f094214c45c1c4df044d2e061db81ba96f714a426f854f06ad2dce5c284210292102a5b5c55106ad2d8e2ab845696b70e0c1c084df183d2c6e8378366879f0f3c58d85cc966710941c040cd80c60332595c01d16552b465688ba095c70d6c35c45c586ba17121e1c60307850e3634c838c95b316445714aa381c238ba311c01d0c45010e1a580429497167c52544c38b52130a195c01b06551da600887688a8716942a147c7801a034c00d804e835f074459b8267058e0834105822b041e2a8c0d746af87a21b920d4c1a915b206920fec6af03fa12ac14883170f8d2c1e11581e8852316ac0108235160e0a445994b4f83a62fba5a4cb6f04cd2d1e2d48594881f004c2074b4187aa174a11cc05d1c21079e2d381fd00422c1c11c81eb03cd1f4e01087d2967326141b344938b36124a1ddc02507751a362d381ed0d192cbe01085a7165d2cde0e887330e623e847eb81af06ca294a59ac9fd12aa2d0a599c1fd046a08e459c461f8f0e187c29f4a39804628e24c1d013130508a600382288f5f1ebc6bf4b2f960e08d425581fd04120b5c0f58b369657308c58c81e100760854595429389be18ea11cc29304720732595c33104f928661ac8a1895c72b8c38090490a5a048a571c22315c5124e2d38492962b1abc0fe8b310f8d1b6e19a86da9627176476b42f98bb23e62138c22105a2082a114d049085608a417c8270960b11d457ac25901b92bbe14486e295db083c527ca4f0415) (ReplayFast.packedGroup 6 0xe941d5845700122e823c0c111140e0d3419f829511ae250c1a6833f052a281c3c08c6f051631ec1de85ff0b52319c476c59d0b29235e0c4818711ad1e060c48183050e1e0450088ed013a2a0247cca0700ca0d340c4833f030e2fac5f08295050e235e47d88ed005a25022dfc21d17bd09d60328351067e08ec6504111869a06241a8818703fe07e400f800f009901961a6818903060d440c38b2300ca006c0e0811104ea16fc1ca894c8b7f06240c18065003602f41a881110456070421d8b23069a061c46b81cf03f2003c02683af18e606c439090130ef6329a13ac11100ca006c0c4818316460d341a8860304ea235c5d581f884eb1e0c0c3806503121da41fe811103062c8c1a683470b1215fc1a8833f0b7e302c6098b65181e019c5888a7f03f209d460384391772074c135841314e516fe1a6818903062c8c3c1818700ca1da449583fd0222006c05e822b03820d442df8b1103f2014c1c98a97013207a463945bf80ce3242088c0650036044453085850aee180c46885bf0b46001c2668ba091cb31dc2f38c1c8b7f06240c3804d0b7e012a468c603204107d616c8511009104462c2857f030e01940c4876900360f5402684b3000e1e0c195892b030602f40fa822b164606143528ab9022231b463b8c6718922f041f58c28822307a460c40658312060c5918065004602f41158111183223442d28c7315ae0a1c0da87210e3e3f2c66b8b43058e012404c8fad192123462d2859907f91b067e587c4822306240c18b2318e606240c18b23175201940118783017a02fc0888a07069a0d440ff822b0d821e061a6818903060cfc0c38287052a250450088ed01e600b4541839311f51b061a6834706a20cfc5b28c07144a1b022f3c287149d04661ae805b0d7104462c483510bfa0d340ff8189030a19a42c4857f043a167c2f781a5002e10e2032cc1900ca17fc2f38ba90312060c591834d06a223941da81111396319c64581f7189607441da818903062c8c2ff89cb18ce23e439985ff13960ed46458c950a7e312a088cba90bce23941db835b0312060c591834d030a0d440ff88ef0f0223443528c3311f21ab404c81110232282a47cc18903063e8457581b1087641623c0c781069a0d440ff8a07002e168464948e580ca17fc1e185e7175206240c18b23069a0cfc472891d052a23e248ec5ff07860d340c18185067e12d43528295069a0d440ff8189030a2c044a18a070cd20a1c6148bc100b210da472d06500c90f960c4818316460d3419f8294878716142c483e513960f8a032c5e70312060c59185850aee133403287210e6e0f0c47288fd850e0a2c63d48e58312060c5918267058e083411581b518e50f0e0c481831646308460584d30312060c591886080cb06240c18b231752404c1e188fd07220e3c21d80bf001221841ad834d0312060c0c28351030e239437d802d005e24e44a281f70d7219a404c806502222bec5dd48fd90c212e41438c7a90c330841448c0a8787404c0c4818316460d3419f829d078606240c388fd12c200b41c743c3a02606240c18b23069a0cfc14e835b0aee061435288d310c21dec21d80bf14be0f0a469cc0509723112430c35b030606140c38861123a24b408886b890c30d6c0c48183030a00b435c88d30222237a2f3cba90312060c5918577069a0cfc6358c11052a0a1c2f38049058e0b6461688610e6a08ac1e180bc90c3304463582870bfe2cd44308b3c966b30446358287031206140308059193e2f240b38b370f022c02430cc6b069a0d447d68c83139607fc65181d510c21ae22f3cba9166a1c8404c850b0bcd2cd604c8c110312060c5918c6b050e16142bb8abb19462cdc2668caf13fa2cd41158737017a1ae40048ba1012d2cde60882871916308c59b8c4c984730446458c4d0a7e32aa530c5770312060c2c48c2291a306240c2818711a200b448c46cd8d9a1aa21b2c0630b0a162400a8a60847f10ec11f4071814e0d940384c4f86b63eac0d84c3f83120614006808a94d730b4519c1471791281e61f8a6b18dd23be5198c6a805706240c1802b11de026c5034c3f83a2075462945878312060c2c34be3871e31aa5cdc1290e0a3efa573c183030a0d1c19f860309222b9c0244b018b0a0d342c4835107ca07fc47d4afb8306061409e4ae7827a0b6a21bc35b086d2ae60c18185068e0cfc04c8049027a127c54cc60305b51ade35b87c4935b0d441a681f7068e09d40c2818718da313c5d188f103a226b2534c42302d10de61bc849e94bf026435c4a51869a0d1c1a8833f18ca0b346134a498ea209ac3b18c4e946b169c4894a3397520edc6374a29869a0d1c00b85a11469289e0e885da94271adc7ea438d8c2a0e324b8cba9076e330a4aec94904c925461358c4a92630f2c8144437800610da495c35906ba322248dc4130f1900fe2c28589007e0f8a483c5ff175523e60c1818711ea257449880f712e123d647a8afb01e6289a47ac0f501e22922478c26f1971231e0818ba288a715dc2c48453030619d44bb8b0101e229423c0c78111c6320a461c4b91509011632080448f03238c64683b7173519d665384411969179e04b86b88b0f2ae4478809d142500ae0c4818712a223d40158a68853f0574116c183120e28a209acfad0e2d03a61a6834704fe06140c383bd172a2eb4256827315ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c041a3833f153123ae2c4857f007e10e44758c908747324450b803e811300fc2c285770312060c0c285890afe10e41d189b5000e0222478c1390e0100fe01f8c9081cf306435a870711e1022e0c48185011500fe01f89f7007e039c61d81831197061435240e786b200fc07380591f7e1c1403288f90826232a47cc05918322fcc0a388f182ba049460f8276919728643ac88cb0adb15b41b548cb9832060c0c2815d028e266a073c189030a039c5e8473f89f226ca359c58906a223e231cc351067e1e0c11d427782ba3fb47df403f84ee00fc163878a807f324413b803f01c6026446e83590d721cdc0e3c8f104c9038e0c18185121500fe13b8183030a00fc04c890a807f00fc1f48c9106b206240c280e301cf088c04740e3869a0d1c2bf8351067e116c5ea88fb0d721cfc5df403f992200fc14083591f8100fe0c1827719220d6420986b30f1630640c28fc10d721cdc132803f01e2038c4cd403f8312060c5918c19030a061c4918933119601a407b894b12ea080c0738b77129e071c0e6809b007e00745f8863912d91ace60c892f18fe1764359891d8306061427a890b81c204f23c5c183030a2bda1a7c43b1f8909de60c85770312060c1a3857f067e0b6c02484f50a26101c106843b045609dc6158c9d059a0d3c5f68b2320ae319a13bc359067e0d1c16d85770afe0124289820d0456082c1078407013213d42c2834d123a24b43c58bdd11ae09dc35c84b30e2e242a3c5c359041a08ac105820f080e10ec024809909ea16141a683470afe24ac3c588d704ee12cc4a18c2704de3eca4a1c35918320b3435887510ada2b523c5cc1917761e2c5da492b86b208ac495492d86b2101c21d8c191882337c166834f12562ff248ecc1906b20cfc1a382db00920834115843b013206240c1891d1882337c35882cd17fa24bc5918c76923b0d6419f834705b615dc024820d045610ec04c8589123a24ac5f286b91f7e1c5c39b9017014e03245c9892d1852007458c8459184e16b4318492d960e3062495cc1903d206240c18b2318e524762c2834d030a0d1c2bf814704de12b413c84b3138d242e13784ad20a6294456a48eb801a23ac61f48ff875e104247dc189030a16242bf8669087231c247cc5f30be2165c2fe48f780b21e32475c0750e8523960c1818502752376070850d15f5235e0c281890cd1218607288048ed70ebc3484587841e0a32188c585069a194c0c48185068e0d4419f82950b0e19a4188876b16ca30745dc8c2110c219044e888ff00d208745594311869a0cfc14a829f03ea01942c281890b120d440c390250622168411d839b07ce0824007819900951dae3b58587053e07d42c281890b12061c46b84b507fa0e6c2d083e7001e012c00581cf00ce323464a85bd1931235e3b582870b0e0d3419f82950b0a194c2bb818311ae28ac51788dd0c2a198c51848dd830a060c0c488450cd22f6402b862491af061c2c2834d0ca60cfc14a876b050e235c0ae858711ba23ac320821d11c923ae5a58c3291bb2d2c62248d792ca03cc584476b869a0cfc14a85850ca607d40c48183030e302c6378c770ed631ec1458641121625945178b0301e60e4c584476b869a0cfc14a829f09920c422c3c34d067e0a540fa80650312060c1a38351030e09dc2c38c0b18ee312413686870726235c614815d143e237404f823b1421161e1a6835103f20d1c13b833f052a1614329829f03ea06240c1858716ca307460381d304da27fc4758a6f013a218453a83930621161e1a6835103f20d1c13b833f052a07d40c481830ed60e4c46b88f9050e161c50d8acf013a23da47cc4c90ed5235e0328351067e08ec32e476b869a0d440fc834704ee0cfc14a85850ca60a7c0c181870d0e0c445a58587850e16141a686530b0e09b40c18c5f184e314c320815d145d161e0c18cc918b631040e9815d14010e761378cc9145a316a188c5ff0c750a7e0fa8065069a0d1c1a8833f0b1e164c2d685a50b520e541cc839d0476082432e820f062209e42c381ff034e1bc41a6833f052a060c0c3829f181631dc624826d0d0d0a7e1a6833f052a0a7c60e88610f0e301a14fc29f18751bc65f58be117ea2ff44ea8be68b0f0d340c48351030e012c10e81f886231614003849d06e6199a14fc18903060a1c14f815d0b0e027c46f41f583ea09d62d288d083eb09d4049833f069a0c4413a85ad155a00940328577069a06242c48351030e072c22b81cf03ea1dac4b988d7040200a43b486f1163e303c3c0c13502c11bc61a68275004a16b40e583510aee1624556806508ae1dac46b820103ea25cc3c086f091af16b458c834d06a20804442c59f07f91e0601285ad0396073c0e6822b155a10ec0498189030e1da458c828b0f02221447d8c008f030d642648c988ed70d340c4818506a219a40b3876b04011bc62bb858904ea2ab4032802508ae07d42d681cd045610ec04984b5031206140c387810cd22c644b986f10206235640387dc8de32e343788b928f0300942d681cb039e07341158aad08760d340c4818506a2061c10087690ed625cc46a878117ca2ed43a8814713811e063c088858d621ae45698c268f030d644a8888484eb06240c3811100a609d43c08b91172e2e945168b948f030d3419f829504ea04440328a0711f21e0446b886111f716a42bb85890992) (ReplayFast.packedGroup 6 0x61c2ca85a104f21a1c137826b18b500ae285833f068e0b6c3c18027069a0a641a8820d047616b401281cb001600ac24b8594845b08b460c4379940e2e945ca81d3172d0d5660c8183030e195a116c22d01ee03d480e422d9832060c0c3894501e228220fcc5a5122507060118456833701945f2411f80ca25ca03bc037002a1d0c36e808a809700dc2cc834d0b420d440fc834704fe30640c38bcd17822ef45ea8b8904e6074c081893e804f009c01fc59d006d00ae02080370b3216841a6818906a2061c1008769194d009e013811f007e00ac025807586b600dc0c2818902ce30641a3833f00ca0b6c024820b041a13d404c820f045601dc03a81e9185101de60c81e9178101d61a6833f052a051c1ad8fbf0e0a1b5460c8183030a061c0938077081a101c21d8a8501ee1b82025c037030a06240b3834d067e0a5460c8c6b185a2f241438a3300b2209c312402b8056329a01fc601168d00ae1a8833f047615dc1a38589070e11641068b0d0815009e01b8601023e15dc2bf802709ea0264289806507fa272c2d4809700061dc401f802b002e00441e1837d081a1bc44d6867507f500fe04c80970d721cdc1a6833f052a3064242807517d626ec5fe402b823e180401b80270aee15fc28989cb07fa16a41a8833f00ca08ec04c834d068e0e0c1e1802b043a0d52015c03707060ebc2bf80970d721cdc0018761183215dc1a6818906a2061c0fc804b0012083481c82c7096a2f8c143839d04c1009e01b8601023e0d340c48185068e0d4419f818700920b6c03283fd139616a401580150cd21d0c0fc80270706127c1e180090095009e01b801501160d3419f829506da00fc378802700ea122436e402b867e0d1c02482db07fa16a404b80370c0216241a889cb023e019411d857708ae0b1c1a6819b038208b41b68a29007e07e450286f10cea1b645d488ef03a200aa116c0370c020d444e583fd0b520d340c481870706127c1e1800909522aa20e0c00706f1066e19f834700920b6c03289bd023e0ff42d48097006e18042c48351139608ec2bb8457058e2abc0cd801700220dcc50286f10db225c45098caa8337012408f8601067e0d1c16d803700ca0ff42d48aaf012e000c3b08381075e0f0c0cd8009094212d41c78ca68337025c1a6833f052a30640c481870016012c24481cf00ea29dc5f5411f8b562322088c4c9054d03a628986fc80eb19d42bb858908ae30640c3822d08a603dc079895e807f06240c380530336013201bc03711ba00dc01f8347067e01d407485a50ad2408430182db0092100c24883a481d303a401b803f085601d43c1808919220d640888bcd02562fd2088c0e9006e00fc21580750f0602246488359081a1ee408f83af022207040c481870ecd04460748c91007e103404487b9006e10ac03a878306b204440e0cb89171a04ae0a380e68223047c1d78c91183203a403a83590312061c029800f039e04445568093087612d409586b10f3a03fa095c03f006e01d43c18c91081a2f9c0b087170eae15b208fc03f0112285c64840e9992200fc20680890f1a310203acc191876022401b803f192201d41ac842b01d204ac2cf811f034a068c0078269173e28cc075c1030d6a1ba4075411f825600dc01f842b01d22f2461d8089192210340e781c1173e1ee4651836503c6047c65741c1992200fc03a83590b0a06242c481870746003c1f0804d00362fc451980e6825703a461d8089069a0d4462681c10f3e0d9409581f88f3f15a40448c3b01d20704648803f081a06240c38053173e1ee41b28ca28ad30224648803f081a23fa0e0cc91006e00fc215840d0312061c65781c1039e04ac635841103a22bcc5cf41c199222f2408f812b806e00fc648807506b215dc0c481830b12082c59182c711e611644a3411f983231ac56f828f14f903a661d808919220d640c4818701d2000c3ac811f02560d943cf83af00a607b40c4818718320224648835900061d843ac879f075e014c0e786ad1f4215a4194843b03822d5c5f58b1d01cd15a601f8c9100ea15a463d479f99222ffc01f43a3801e2a22095c12b183232441ac80890d721cdc3cf83a3076a2ec45d68a6717291e7e0448c3b06ca03a2095c089187603a409583658b460c1e3009020825716242c283e3183232441ac86ad1f42000c3b0834d0312060c32783a3060e0ed45cb8bb113fa0a3c25c8329045603fc21d80c31719047e6488037007e10ac206878d17a903a601f8c9106b210340018759157e104464883590d721cdc7df8705007e10344719005094616242c283e101d200dc01f8c9100ea30642bb811f099a180424f84f5080607045fa8b6f0255047e60c849d1742180466789b7199903a60c48187000e00240264089987601745fc809900920d1c19f806505b500de47580e9013202241b28c910afe162401f843911ae161401b84b3081a30640c18187095a040c3cf8979126e047c6134365972601845d140e9806e324401f840d0f1900de2c4857f007e10e401b808911e206140c1813b05b2026427a840d19be32e42ec80aa806f23ac01f8c9100ea15fc2c4843900c616141a68189030a0d44334874311f223ec1b2902107ce08043298cc9096603a401b436580ca2fdc1a8833f053e0d9447185a7047523ee2bf8589007e10e4623870091f316242bf803f0872)) (q (ReplayFast.packedGroup 6 0x9c35742a9804e124a14fc02714790a560138a4a84fb009c4b44237804e2b72116c02715a10896013856483f3009c1a44195804e06520fbc027195107d6013830e838f009c11b41c3804e2e120e0c027182d066e0138a928313009c1a04187804e31e20c2c027065d060e013877c82f3009c4c8416b804e26320b3c0270dc9052601381488277009c2c54139804e4142095c02706ad047e013827c8223009c294858f06ae2f2c2a8863f012a0e9415b85c10ca503a6013858f075a15447e3849d091a158a073c41b080d038e211859d000a00242e1863d0701032e01384230b3a0df41e583c9078e0ccc7e783570a5a17ac2f9825708f902f622585c281331a3415a8622811701fc7ee4049844a096c5ed403f804e16a429484c91f8e2dac1d6403781b61a5453240278092022c01b840d007e0d6c00187710d721cdc04c82c7038e009c0708afb09ea00fc087892107fd02663c58026806f00dc01340778882416a01bc91d006d0126013803f0306061446e80e115f604ec27a82c7006e0d6c35c80770e6e01240e3802701c22bec27a803706b600fc0018771021e1104490840080ef06240c18b231832009c0708afb09ea00dc1ad818502760b1c46e803f00ee24bc6364077807e009c0708afb09ea00dc1ad8fbf0eda060c0c286a50afe0d1c22d80770802176466d4077804e060c0c2813b031210ec06182030d65012601380e115f613d401b8183030a04ec16386a511ba00fc5f98c0315c6176439b87cb04ca19b43a8868118e100fe04c80e3004d00de0248ca7030e00dc0c48769096a30642bb834d0306162419f807701e603d405e808b052a237c01f89e30382025a01fc34d067e0a541a881ff165200fa05ec08b054e06242bb81830b122c8c22b40978b4a2a4204ac5a90c6902262c78395070101de03b8089011723740134089804e061c01b81890ed212d41a68183030a0d1c19f8089000a0024012813d052a09e404585990b4a24c42458594811700dc1a6835103fe00fc15d8378811300dc25a89e3004e061c0c487690aee16243c5808908ae0a9a044c027096a00dc60c834d03060d4419f8187052a07fc01f8379002e002c09c893b01ee258a03bc187006e06243b484b5004e0d340c18351004602f44f18b2307ca1e2c0ff8203007e0de403ac5a115f1012601388dd004e060c465804880d31ae439b8b42809713245a540498092012c04b8c9f19622fc42ec805f00061dc433a84008097009c070803718320d340c4833f030e1da457d809900960d744638813099232f414c828b11a9012e01380e115f602643c582c70d721cdc0e3802701c22bec04c8fbf0eda336c0c3803703121da404c8c190d721cdc2ec840107fe10ec206804b168624bc5d88111172d012e04c8c1902061f7c140804b18320a1c1168beb099225da025c187006e06243b4834d06a20094153875b14aa12143bc82008093009c0708037021e30640c48183030e2bec04c804900961da401188c7017e24841ae834e809700dc60c81030f822e7a024c02701c22bec04c8c190092025c6128c6b050e1f72024c02701c2239457d8095006e043c2c2834d0312060c0bc8185068e15fc0c38023017e02f40658049124a24e446689e31302116c329905515921a6418a816b12fe25f400b897b211a0bb413f824912b60aa40e14049804e06240c18023017e0e4c01b80e115f61214348839f092202f40c3876911ca0d340c283511646080c03b81f703f216541bc804b12322314034893c804f15dc1a3857f067e012401380e880571bec4e64027804e00dc0c2818902ce02245ec8c4500b200ac657835b0256060c5918074811300dc0c2818902ce022404580270b0a15dc01584cd1832060c0c2818714d61ff440f80f31065022e61d802b006e06140c4816701122f2402c86b90e2e00ac0248089006e0d1c2bf845b1956167421185f3041e31c48298c4c8113306425c8089150a10ec2e180368093009c0158037031206140458167023e012461688d301cd01962ce83828093019401b81850312022c0b3811f005630640c181f502ba0a7c0cd80491466207a024c08b006e06140c48167023e0a7c024819b8336306214fc037030a06240458167023e009c0158caf06b604aa0facc19006e06140c4808b02ce047c013802b17e230040cdc4b901cf2a1421d89c2811700dc0738015086a022a073c02b004e306408f80e7188a30b461784b9150a11040cd40e7806e047c0158097004e0194073812b97b204ac60040e79452039c60c84b900ca047c01580970d5a3e9c01385850aee13341a68183068e0cfc0c3827f0532292434340e7823e00ac04b8065009102163018498809300ac6168a6b01ce2fc2015c0370056005c0038005067e009c1a68299030e06243b48577068e15fc1a881f505b60124289820d0b3a170c31c80850b5a072c57389e3040107d601b829f03ea0dd41fe402b806e0d1c19f802b00920b6c18883cb03e90c461a3833f0056012416d835506210e662d683fc86ab00dc2d0829f07f90c4619f834700920b6c14f8187006e06243b4834d06a208041a3833f00920b6c03280270532160c18886f0845b23f460c403f845a0d52015c5770afe00ac2898603006e0e74242803f0b1e0e641c1403f807e16521cec33f004e0d3414c829f006e30641a68183068e) (ReplayFast.packedGroup 6 0x14a47ce83788b07078c2c147b980b6104c3dc451583ae06421f1c57307c5143e25885148223164408841bb86b606ea13bc05d04ed02d628780b488a7062c229472b80c21caa39fc2b10fb911ae1ae873e819f11ac06746ab86b21aaa0aac1550f7d24e627389d2873703841cd4379804a0de234ac6030d290d262cc8348926f16747fa4049802e01223d1c01516651e76300879c8efb14ac3be46af81c21aba2bfc4e70afd0976296825c8987007c261422f845e2622366ccc70b990d460fa835082ab005c2d0815519b217ca2dfc35902061b322c2c0170b7e076a23fc009000e050e2d28142877f002400380c5017e0efc2c28b66877f002423f8b68856709ac6f5424f849e31a2100c20103f60acc5bb424788d216dc12387a3077d24ae137892a926711cc22b47ad8f5a17ca3efc4810fbd24c6144828b1cad01ee26a807a863b0c7467a40b9850e0a2405c492d850e3582495c26b1e2d245e13d82c48b0b11ec1c044bd8e8212f208bc26b022d15660b58a968a8b0b0c2a18584863b07446fb417f8ab20c72086c17f0a8a03cc086425784ae17f2370c52b0a9e04aa015c02b0dc203dc07a89169253242c69181d31a2d24962d484c9074918b6316826491e323c4491c509025524861ac81ba923b09b43168fd4920709bc481477b8012001c3bd83aa861b16a430084c90b2a08b4191891909fa0c3248cc4c90892110c2d4812b092613a41d580090e95245630084a081c728e407180e71f9e0ccc2e180cb0a520bb246bc359076627a44c1858c83df004c1658229204632ca0d0c1ef03411b662cf840e8c8f006c06989d88b7f16fc23e8c968b9b00942d681c88b8316941e585990b9a191c27485c08ab70d6c5c041438796235a05ac6d905b219740058143016a0c942ad490f8a3a243a489c0930535243e23183610829242e6878ef303aa3b7a278c35b06b23bba161c4f105861942229c90b08a6346a485c1d103a634d2483cb45034518361368b4d0e1a1832481c26b1b0123fe00b82a891b72afc4b3890e8157016c05545f984e6236c0e985f90f6123f602d83c291f7111c01183c7074d106e20d812a91f30ecc3a948f39716192c257838291d70d6c2c640e78886039a074c59101d118ce13d888885df0bbc01285ad0c66302447548f18942127c477c4c511cb12c409544f980c213e4472840091d70ae408f44898b52122223fc47108fe02fa472c5c50ee1238e033859111bf0ecc378890e91bb111420348d78b320eac1d483490b321dea1a3c479068d1b36366803291ab143424d48d3839e0aea466c531025502ce23a80b291971ab437780fa918f16ac48348c585162e3a3efc47b0bdd1f7614c833904f11f2e2c0902e8f43017c571479f80b20d6c5cd479d800e00143c6c5a90992128424e878b875a3f1c2a885291f3a04aa3c1c6010992199a3bec55108de04aa3bdc557068d1dce2cc80110a86293455582a309be14c42ab834902551dae1e585a50b32132430083ab074a0014004893106ea1282149c4e905251d9e135862681af09bc06b8b2c8eb7098c50a8a3e81330f7c008809914991d461d980a28ac7005c2d08773034a09a40e78a3f1786128c3b540bd800e02f42b141bf865206fc5a1474b8c02127c24e84fd098204aa3a1c55f158d1cbe0a1813d05e631521cdc50d065e1abc397800b0e860db41cd849a8e87106c2108383095e04ac262844907491cbe210800506e20eac25f8226816702cc337472b8bb213e40554035806a06c2391c5ad0b051c1633c8a8d0cb91bf637e83b316491bf64818eb8863704f418d8140877b0ef40eb81910b771c8c2dd40458512011237dc20f169d1bc625a8b5306d11b665b6850f0cf20b64040814085ab082c10482d505a21b62372c3bd03ae2c6a36ecb390ef51abe2c8850d0d5e128236cc22f023d1b56395860e81d303a425046b39cee132473546af8b22143419f849e806b027c01a46a5875a3f1c09c46958a16127a346c24f197519d600f8aab079a2c2a06dc24f01b519b62a884568cd30b6c18c8208873b09ac1ce465780c213e42ec8a788c7b0744543462389621724311839308121e8231cce311d1a3ae45168e9c8c470dfc1be80070b22127a2e4c4990936164454f45c18b3224c47fc89c5000a0b0448a89e28b170bd408f458985ae047a23ec25b0b9211f21f1c3e3089e2a522c2c2c309e2406a03dc1810e5e01ea18dc31b02ed15fe2988477025515de27882c30c9d15b62b68577128a03dc4a0457781e203cc541456d941224a407a8a008ad33b5471b828f1d4515962af8bd6804f005c01285ad0392160c15d8bdb063e009a2b1c5c30b3a3f3c09d8a688a2b0474289c4af0255132e4cb851105b22f4a254c4070276102207ec28f097203f2249c4ed08e204aa248c26d1e7d122626583ac88a73cec0eb8ee687ff34741368d0c87df39d41368e4487cb39341368e8487c30d743c78fa70a2a0fbc3bd43d788e604aa1e1c35d0d750e761378e9486f316b41538fc70aa204aa1bac5510a5212bc11b812b0276291a1abc59309390d56020859486a30a54005434f85123f9a1a6c26b04de34521a4c46f07ae0e0201cc49d0e961282013c02700710d1e0138b5a8683009c5f4433f804e2e0a113c027044d0cbe0138b86862b009c5e54311804e2dea187c02716e50bb60138bc4856b))) (q (q (ReplayFast.packedGroup 6 0x264c0178ae900e227ac02f8441076a2482017c0eb12d61cec480807113d601cc4c9805f014a162c017826b011e1792052c0eb12d60104023402f81d625ac03889eb00e6264c02f873b12020d6402080470b161ae438b8721091224041ac807113d601cc4c9805f01d625ac02080470b161ab436b8411075e00940c28aad045610ec052802f014d03ae03889eb1202104c09380eb00e227ac039899300be24041ac801f004a162c16785e50f7a1c5c11c40eb80e227ac480841300e6264c02f8359008216442c780eb15d2104452e8003075e128c3b883a908762d741fd40eb80e227ac480841301d5049e0758ae8814b1cec48080a50e2e063c107819100e227ac039899300be163c0a28723024e097c11f8a1d05aa19e40f5877504ef17647c9423f80e227ac03989931202179402f83590b1e1ac44d983f50ee9051614081278e76029438b818f041e029439b8b4881d701c44f580731326240402f80410b220f145aa8a5c814b01c44f580731326017c093407380e61f4c167408f881a0d647d9893d01d6083c1b081450b7e031c047407380e227ac39d890106b20104039858b14fe25ac02d80a50e6e09ac5d98fb2814b01c44f5804114fe25ac02d812680e701cc5748023014908e639d890106b2294c107820b058e24ba093cfad1201029639d81d1008203a425a85e502c20a1c38986ef14b501ce2698901076a01c44f58359085101c6357864512020d64020858f143a08e40398ae91472007c0238993030e25ac21d81470d521ab436986d700e208fc35885e480e7287411c86450a1e1d84480835900821644052899314fe006c4b581470d6a1aa438386d300e610ec1c884b5024e1e7c27a84a0824f1f4c16786450e7624041ac82c7041a082c115820f136101ce205840709ea1034093807302b61f0a052ca1d0ace240428787590ec21b741d782390c8a0d6435e82770bca1ab436b86b50de6073c0ae86b1014a06b406380f90202014a13bc90106b2191435a86f30a1e1d6421d83890816101c27a840d06d617940ae827701ca03ea2b3c90106b2191439d8239059e1aa47eb86b51f9600742c78766847f08ac04d820d058e00f211cc58b0ace0b3c3e989930c8a143c3ac8761120208e40208591076a107c1b4840d0946101c11f849c8acf162c39d864512020d6435486ad1fae3e842b346c58e2e1c842b346bd8c8a1cec3c089008c8b143c3ac8761120201042c786af143a017402c899312d628e453f8ae90b160ed41b389850f4908e6574802512020d6402086af01d228742f284b50471162e2cb8d368a1f1cec38c850f041e09ac0c9450f8e76082c163879a89a71afc38c873b0fa612262b382ce83ff06e41d280230b4a007c09681fe86570c642c5407f80fe2c3a187c3b303750546631848908110476226812a81fb03f408e81511de6169c76f415180820cac322811d02a20d6c29d830f1dca16ac35e8f12861f0d6c2d185a71dd638fc6ba828b13ae1cdc3e28ee882a33bf42d38ee0823b14ec08780fd0c8a06ac08e8efd1dde168c781829b0512134c4b78d7902a2275c0a38826823b03f477a853b0b260104003811d0a1e0e141c18fff08420c3c24c84f50a16141409583db1e2a35f4166879e8a1f001c199850e89a70104195cfff084a1b120afc28909a503f629d86451e1e168c2d38f191c920a2c1ac8eff174e3b9c07f8deb13da404c37a89d702be1e5407e8d7f075e344c080832a8f6b130424c46bd9c8e3bf430984b9051616bc07f8de90d6f1f74255843b037f0b1c0df46459e1e169402080090b2a125c24a840b18c610241d5844907a21226213812a833f00240cf8041000e0ea42448189025640f420243ff879212fc1d5423982ba017408188ca839b15b434381d703a60ffa0e1c5d90d75067e1e48a22833b2a6c0b8855f075906660e687e10f6a0cf414c416f80c208e2033c2890f1209b410782090456082c163834e8083167402080671ec501064a380e100ce3abc13780e10c8a252c033858f001205740b7819906ba250c0cf8041129a070c22481711e46210c186819d0e7e072a0cfc16f0332250c322894b02ba09bc07082870f8a1ccc7d081b5045608345279019033e210a0ccc64512960174137899f0c8a252c02e826f0d7a05bc16386b70502066235bc6451296017435b419980ce163c0048f2303323bd20b7c93b04de038403389d502de3c8a3bbc7770975250e0338ef48c530a244a1432184d627740b0416f831609ec322894b0b1e002402e815d02de1aa435c8fd70c5105be0048843064205bc19281cc92b7109c113495380ae1ad20ccc1cb0332082a3cdc26b0f35191632280670fa63c8a322c93b0c8a019c5168e628c8b019c322894f8b3e277a322c0e1129e0d740338947050e1f1439b864513ae14644a9495188be05824a7c067008229b47ab494d80ce3d5a020c06700823d3a4a5c0671c050f0e03083c2928f019c7314431886215ec06e432184f6210c190816e8a830a247f885410f2d251614481d312873f844884941851214f249dc597127524fe137875a927b1ad43748a3e9277019c7ae41c38b1e00241d4858f00120eb420581c3080d1f762058637026e12aa39ec66904151b0e27e812a8a2b09b428a468b89ce0c52330c6610e7a1a120bec17d0a421b0a1f1c57f06da1a2c01183e28a53) (ReplayFast.packedGroup 6 0xd64692845d0936126400485930c020eac7b28b8b1ec6040c2778641103111761ac84a309ce024c7b18f2304de0a1c3ad443382ba05920fcc14703f1106e037832f803e112c2248403085610a41e983ab0b260cbc24c800709d6283201bc449080601bc01b81158312045403d4393800a278a1c8c8c11176186c44a4115895e013609e849a806f0d64201846f00de04541c88f67010a139c27484eb045a0ff42d4860302da0a6c364844908962d2c0b88a970012001c1ac898b072631f409686770cfe11841958037052a093402683f5044e15b4730439386b221dc43e888110ea21fc2d986191ec10e46224840304563d9c301822d07fa16a4106820905ae198c2f4867683f320cc41e8615107104560fc806f08061124237812b0a7214c408a43258082165208ac44b08920d6424d808501c239a47028d9d1d6a05c408a4311884a0384397427384e6209443088868603137c47242fb81ce122420242e381c2143a16fc04105bd0966020849502d909561ad8f4e82cb05944274247851616fa122ce75020634c208ac15d0229089e11388bf114e16dc4374227844e218c2d9886c844f16e42da88a4831f0574422417f8cfa05fc33b416590ae181442c413d800e01041c1411b86b60d7475b8d9f02a604560a3881e81bf010411240d98efe037c5b3833d167501ee210841a80df138403d80d900dd03c6213841d0dc2089a06cc4c50852033e20384090886122205fc5a5204101be03780af86ba0d647ab406f80f61384037842d08661314095406f80f603242ce8aab00de0df41e583c7099201b61be8b8b0f4e0e1400a83af0ef20d7403680af017e0d740eb8f831ce209cc08184e5100902be1ae8d111a6634c469682730c8218ca036c35d00da34446998d31015e34b2036c35d00da02fe7848f051c8a3c2c040c64102062062036c35d010201b473a8e71015f19142a5406d86ba040c5e1880d10021b3c12c87130fc6063c2a5806d1b5502061ae835b0d663e2c3688bc280df167403d84e100de0e041e388ee80df128c0b2859d00f62aac06484e106ba0014003801506e6005c57f83a9155a164c2d481fb098a12c42428fbd0256192c04080cf01e202fc037822b015e045406c87e90fde16e43fc40d98fbe095406c80c5135e0832057c4850636030424080b50bad01be325835906b601bc18d80af0182217443b888109021364123887e817f0d641ad87e510421ff4415848109b6091c41b40af863604f405784830bf602fa037c35d022a046c03781471d3d046e0a38e8e822b051c761406f83a60a5c037886481e335ec6d38d891b5a17e46d540cf89c201ec57f83a90b52192c262812b0b263ef455681fb06ba031c24185fb017e0c6c54d80cf045608ec07883030632082c10785df022a35ec6d382971b110456063806b0d3e22ac45682e30236146c33040cf86ba033c6d4806b11562284425880d022a00b4680408181021eb2067c35b104220ac41c881f1046091404d80ce81e30d74338823b06720c7c17d8159104e20943fe881f01e20fba05fc0c1017e1dfc1928271023e0a6c1c841658b3a01ec1c9837d073e121c2ca40c98196039c1888fce80f70d741ac835b0c0e1a146408c850d3615ec22e8c5d083a3aa446e8dfd080e10244fb847108e611d42428f530266364c18082cd0d3e406403d87f10fce1fd43f787e50a4a059426a8703121d01ee1ad8359190a03240a3882d1062207c415816500f51a7e44c87ed00d620a234dc60709c212244ad860709c21a4624484088d0b13842118685091210142ab868f8c4604aa342c4230b3a197c242833e8cbf03441be465986b63daa322c6410b75182621683d9002205a2303c35b06ba3daa2f2c147104516fe34787c48b17206c32c881c89cb1de413d44e186ba0d6c27084e309be13942c5859d00ca1a441be8011084612fc6938e6b0206204440c835d06b63db4304827b1009162e25f856786b60d647a7454f843a1efa294c01706a1097e2d6849d04be12821dcc5a51f8e0ee41d545238b564134264825f0939143e286832e87eb24a448583f503ae3c82269c5710a9e0f9c1d244a58816122628286c28853109c20e812a882f12b453843f583a2242a1dcc3d1025507760ee81df023d0ec634f869b0d3a2de2180c157060208842f843918c96245a1b4ce611cca399c2fc8e4086c301042c88bb686a7171c273812a8617018402f8d4085cb007c03840d5823e071c06a41a1801e08540d042cf8082164407f81bd1365035600d80d513b1097e0128528847f17643cb42398082164480987570de20e3a093cd4b0e8e3382053c0a7024d05161ae830a824f16746cc40a7814e36d2075c05f088206ea053c0a70b2e36bc13680eb1222276c39840eb81d6165c6d780a7024e074c2c781cf03ae0a040a28d8719c6007c11c828b00e2364211cc0eb0b2e36bc053812703a6163c0e781d71aae05160e58723003a3392093c4ad0b2e36bc0538127077209b40c887151f963f5439287170eae0d641b5860f0c220b94303865f0a461a143ea8745082e0fcc35c412784da2a2c0c840eb8b2e36bc47c8a59014f163c2c88bab1afd02962c7862a811f0104007835280e3010426480e8805f12941d88368801b0104480835900e227ac039899300be03ac4b5802f0b1600341a985e50c4a0b3a017c90100e6)) (q (ReplayFast.packedGroup 6 0x39ac0b8810302590136040806f06ba00dc1ad802d1d6e022c70383031eda027402684a306ee0284298824d1ee2180c735815d0162158480c867e81630d6c1ae8f6d04de046c421840f04f502861378303006e0d741ad82cd04ca1cdc3758fe9013f10d46cf409d860601bc040802d006e027c2aa808b0d2e14ac1818435006e0d741ad8eb70116381c6cf81530236051c417809d01421f9406d8822813f14ac126813d20710206016835d006e0d6c181842f1b3e11ec23785730af63adc0458e0702a6051c41787e5013a027c08d8175104500b60378303011600dc040846f005a19b403ec6010b5211bc826849900820db43bd402d806e0c0c040846f01160d7401685990796278c2a1847f0b4a298c002810d0cda159481483130272066c60a89130162193c1a58343058203745658b9d0ba217843a78da900fa375c6e38147005502c62a183030796278c0029029182a298c2d2808b006e0d7405b84350bba054c03e8dd71c2a07e46a4407d86ba063c76481631b5900b601b8303010211bc045835d005a151422b8571020e04241e6834b057e3144031c2271f0100b601b808101160d740168dc717ae0d7401b808b1c2a383c2b8855f0c96384c32081a4805b00dc181808108de022c016801117f60f343b482e70b1e164c2d68121070602c403f8a0306ea128422b88f300c601f42ae83570536011447a8137022a0f9c01584db0d3a11a445b885110e20ba4385404586ba39dc0188390805b020401b808b06060d7401683af06de0db41b88395072e04ec042849b033a2e2c1ab824503fe39dc7388e3319ee39e4018804504de0b3472a8889113a1cfc17741ff86ba0efc09b864103fd04de09b88ba877f040c696435786ba20643ff803102ba3b2437f86411d8d00c673b8e710c8239d2016c08108de00dc045835d0126115c2b285710aba192c14d802d103a201c3ff88130c3603dc73b402d806e0d741228031011600dc1ae8e771ce2395467b81d50c82229c437802d15ea1fe2040c03701160c0c1ae82a7012e0efc1d38925074a0d5c24180050012163c2c984af11e6128408386c7010204b41228e7300630d7401881ff820634ca018c03110a20a6c1f3403186ba05740798d011d3e3b0c45180310b7904b6045880f0ffe07fc05087e3025a200a040c08b006e0d746788e0f1c2a371c0408e12877f0c0c04b82a7006e022c1ae83af06da0f241e683e300120eb408385930b52126436383bf1c22063e14d8439031e0a3c422889301e6201a0c7c35d1d3e0a2c0c7443986ba39ca1f3c0f501e621121f1c037093a18041d843bf806e0d747c343b186ba3e1c1ae83179f0234bc7c280451e6909ce277827286070d741ac80371ead022e01b808b015d0ad603789e2849b14c4289408b811611bc0378037049a0db412a844f07920f340b382370136126429b8601020e173c1ae8e731a5e0f9c7c44255806e181a126c08b00de00dc1ae835b049a14c425782371ed50936237813d093612742a8877d0b26114401183fe834b22ec40c813781e6215a045c0370116181a04dc16b0109022e037809b0046022c1d683c906de0db41e68593093a12640b38555086a0efa086c52b0a62126a061c1031001026e037835d06b200dc1ad8f4b0046022c15383ad1e3e164c2d28f550136397c51682951de1026e23b89f3093a10e42738a7f07c5022e01183a6806f043401b806f13862b1c2118359011609341068b9904120b6c03f8317013621ec43e884110ea1fac07b809d1b89026e037803708460434045824d06b22b1c4e1820d17320b6c18b820900fe030c45887f3109a223c04d80f71b89030e211810d011609341ac820900fe380c050809f0fcd022e0868037011604dc061408b821a00dc4e18ac708460d641ad847b049a03140028023003600847548f531a3e39740458f1d059a0a1c13387331f4206cc55d81cf03a23d34777859b034909360868037026f083409b840a821b108c1ac810d04a907fe3ff809d101d04b623d866e821b00dc037842306b204342c0847708f20e941d389250b4a008c0ff812d0ca20ad2086c037081614141268ac7021a008c06c8037179d0436037803706b2108c08683a5074e24942c985a5025a00240ff898b148a0ad61138f5c821b00dc03782a706b2102c2828ac702ea1224267824d0456108c2bf82b509da13bc346898b090a0b1c105821d049617a422a83f503f608ec1d887e910da2084434886b10ce20fc400830308da148404e810c890b0d6479189a90e69093601b848508ee09341ac835b08463d3a242c35906b6108c03780371e9e120e00f83a6849b0f4c25241ff849a07fa240c4af09110d5e1d2813d06ad11763a084ba88071ba407743e78206106a0b1c14706ba207c41e88351076058c27d43b98d4e126a01bc423006e159a08ac8b901e6215201bc40300de112408a840300de11241ac83e7006e0ee473144338b52180448c8322877310cc2bc835909020ee4004849b08ba3492240c3591eb910ce1ac85431eb900de1f38403006e1954225844906b211bc037812b0a6e14c424d849901c218040b885cf0902150c7008e611d5a192c2198f5e89030d64083841b1a4a040c731441b8b1620521f3c449080611bc03785b10836120409583e70a62126c24c80090b260eaa240c41b08060d640378e630b62) (ReplayFast.packedGroup 6 0x2c2018c06506ba0fbc0188888816316a430086350d1602c207bc02d0b09039642988b701e62052065c393156d01ae2f9811d0be10196016806b19aa27dc016840900ca03940168505080e032c12e820a81cb00b4204825d04190196016806b011601944a4818502490196016840700d61124032802d0812032c24585f1017e2b22065c02d00d62c5c0ba83590cb6110c032808b019e032c186820306a613a427580931ece0394423811b027503961ac82cd1d5d01960168407005a019427e806b162e141466a89f701160d6c2218489099e12fc21985cf02420b1c4a48b7d01ee0f4c1e8849309de1a344c580e51096216c428884f10ae1f9c34c8547027903960168359061204b434c854d1cc604fc45488b3117222ec40987f70a3a1194124841901ca0b747fb8832827f153434c802d06b603cc406881110321f8c09ec61508ba0602096c02d06b622f445a88af118220743fd85490d3a03cc25e818081ef0d6401689f700d62c5c0328443091212fc0458949058e082c125850516fa13f421985cf19aa024c11d8339166204b445e885b112e03dc731412d897e024c267802d06b23fdc096815502ae04f4446813f1059055e1ac8891027e20c20aac8931066044c2b4413d8a9a05ec7fb8359027a222c415813f8c36044c759413d8a3a1a641ae835908c61b2c3938414825b1a64016835b10962144424884f108a207c2a384630c361ddc0be4121805a27dc032850500d613f42218489097e10cc58b8cd501160484096413b8002227c441831905b604de1a2823a825b12fc049812580021212090c5cf097e0e541cb83d1092613bc01b898b0b2a05c4090835910b621444238857024618540b28f68824300b40928121113d0496016811b0243048c2f5411b86b2226c44e88090c2a03cc733410d8c021d2c282849e821311cc2e1406b82120004016835b080e102403581830b3a0284239848909020df41ed827b022e2b24439406b805a102427e8b17080e00041ac835b021a097463884f1023617c42f5820f0442085c11182030b2e364c0ab887910463d3403582970fd63c743e9818c823700b4204810d04ba101c08d85f3041204762cb8ac8823700b40868b1706b20d6c754840909fa000411082230406364c0ab85e4821b00b458b835906b63aa40848f53081213f4203820d04161c0464382211b26055c166869e81d30b3413240a18b3a24dc7e780a10bdd036e238813881a3111408e40c38b3a001c1b985590b9217bc2f580a185fe04fa044c35d1e663c146968e7103a2030a027c09d00222aac33a83cd003e013c0448591008211d4050837e8117027404540cb897e033a01bc04101d100061ae8359006e00047ab40638ae6134a000c037045600b41ac835b1e9e019427a84fd0a16143466a8e0300c6110c24484bf08663d9410682c706b23abc0008e62806f032c01b802d021a036c03280d10901036e1ad810d005a1de477f80db1eee01bc2ce85c9162e197c7ff827b0912054c139410d805a043408ac59d06f904360168109095e12c4086837b0b860ccc1eb85d6821b00b40b44109805a27da06ec381070a139c1ec869081b713f43118404819700dc3034095843a0552036caab0b1e2fea032c02d0811018e0168406806f167403183cd078e0ebc016809d011608ac01b835d00da02f40328779094612c40658379062a122c04a808081970d74058808116ee0a047c28d2f127e39ca058c5a90c02245431a80090d490196016822b006e018c1e383cd00da02f404e8065016208040fd833d068a0d2c12982a716ee032c31181390532180404a40cb805a02740b5813f0be102c6016822b006e018c1e383cd00da02f404e808b06ba02c47c040bd878e02745c586530b521e7430082b7070a18fc25886a5062a032a058c5cd005a00dc1d783c7079a01b404e808b06ba02c4258812b017a16a430086350aa61a94065c009122902f62518f071f0a3e1c2fc8f34816317340168037013a022c1ae83850f3a020618b8f8680db00b404e808b098a1324180806c80c700b404e808b00ca00dc1ae81db01022aac1c0879d0c96018c04fc06f012607ea040c02d03b602740458037013e00941ae80811f09028625888ef0ab223c401c83a4813f163c03783aa813b12bc1e4813d06fa0dfc002848c8117039c17d848908921a3a032c037005a019406480e704ae17f405e859d019617cc1a28ba10962116a032c037005a0d7403780651f0a00942c2808186ba3e0479a8e7313aa3c1a032c35d1f0200b47c280650b1e164c2d685a915562a8479a8f871a5e128c25781d50c82192c2fc886f1e0e11f40ed406586ba3e147c08cd117f6096c0248d2f1e0e075c5a2826d10bd01363ce8071070900de016859907960e0400282b4805b0954016830300de00dc12a802d01c20c0c086804d095e019412688f10a12164c1d2855f086a1cba032c42d0605013601b80e1093a01942c98b20806f0384086847706da0f24491849a800300040ae828b139d00b601b835d06b600b47b6803706ba0d6c016806f060601341b68eb701023dc4166808b1c0e000413780a104ca1ccc39b86ef0e12027427a84990c0239ac7b7815d05162564092409d860600dc1ae835b0252027a040c303009a0db4040806f006e0d74045835b005a381c04d80850a0e1f2c1ee84ef1a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c1224251a0260ca211ccd6f0472341209ac0631d26094409a8eb284a7017c4dc8dde826b3b1476c826d0776377c02f81350502080209acec51db209b41dd8ddf00be00940e581cf026a06420f6c1ed1681094674980631d8a0eec125ced31bb609b402f8249846e38da122cedb14ce38f211fc7a111d508de145820080c73a8c00dc0630112006a06dc4c90c02413424e84af046e2dfa03ec4c90c020ffc1d58fc7075a009c0b5807d0c46036a11cca7f1bb508de2a98026844f010481240c3839e080a05cc12f1391022630088ec80c73abc00d83070112006c76286010b2a010401c8e930172176403140b99db63b040618ed080c702e40aa817502d23e9c7e58fbb11c6003429f8a3a80731324300904d007212743c58b7f003e018a000c001047d088600082ce842f000448f42078002254a101c0010bb501a60008068840300043e841ff8002284a0fcc0010ea907a600089d683b700043de41d5800226ca0e6c0010c49070e00081e8836f00044cf41b38002135a0d2c001125d03fe00080fe833b00041f8419b80023eca0ccc00113e1064e0008fd2831f000453b418d80021ab20c0c0010d5105f60008fbe82f7000435a417780021e5a0bac0010f2505a60008b4c82cb00042c6415580021e3a001c001000504f600086b0824b0004388403d800200f2090c0011fa104760008fcc8237017c02d80cd0615022675788d11d2602241fe8ecb02423aea061c3b3024902e6000845f0235022600d88d11d260ff404489e51d5a275471740898bfe1324020849d09460b9403388e70eae06dc68240679d9a38d40618d0280a700043ae401b9d4600040338ec502ca006c76e8e970bb2014c0aa8ece80a700042d88edd1d8a176476c826d00a6342452684a301121e5c1f882a50dda03b403fc4dd0171014e00081d10c15006e749816500ce04f4762801b07be05a200dc00102ea08fc35f859902d200441568313051206cc0e785d30aee193c028805306760d0c00d807f05b604720bac0011db60a2458983f082d300040b485d90c7a341c14483f082d3342c144839d0a7902de4e280b70b822ac20b2c06702af180c47641398002289a033c0671d8a04e40ab8edc82c70ecc1f089e882af17640008e970f2e1f6476c415583a6254209cc1391d4501de2098076805f000413685d9169a3f5c0c9819104821e4c3e48283050a00bc0ec82eb0592183430b866a805f0004142828304da17645a68fd70326064412088eb0eae00bc80987950bc61e9425b8619094e10f4341860c827b3b1409e85d9158a3b4209cc0671d8a2c4c09e8138827f09840c982c7055d04f6144813b800214ba09ccec50512000474c85d907e23a52097c0010d7104b61078fa1023b2af410340ab882602ac5b08a70808b008c02283aa80cf019c08e8ebf1d2e3a9c75988d11d9e180c1d985951db2049611c826d0e2e242208ec0671d46234408e8ead158a3a2a08ec8d11d8a04747494121876608e4473411d87fa047409081d3076608e43908b5882430004766828904da14643e8805b1ad9047675c89451d79046e75c851f1d790446000854081ef000413682890af9019e13a80671d2e3a9c7678a2d1c75019e13a80671d5a3a2c5628e9a80cf09d474980671d423a9432086030b2a38b4136856914ce0ef43998cfd0f66007c30e84b5006d019e74980671d9a074c71c828f1fe62fbc38f820f1f962dbc5a140f5828a3772079c1d101610396012800a818709b44ca40bd825e1c541158fcb12b902c6000871c815f18042cd8af0813f0004394409d800215f2044c0010da902065768b4e808b01141d4406f843a293a036c6010a45019600081c2809f11bc466404d8d2a126c286866880930a241438e76808b12fc11b40318c02127c19f8914805b1aec000c00100ca02ba013c63513c218fa000c00106ba019432c400180ca0004016835d013a013402780270ed613243ce8107006215cc1e388fb124a076c049837f00da194c15582b706760d2c0bb823b013e0fbc4394031804e1804264802d013a00c4020904d02221272018c0270f3a13243b5802d013a0e141c080bd0161009e0378027005a00c41e383a7074a00142c78380806300b40658027054e0194026804f06ba00c40ed83af010100c6016804d00ca013c04e81070196192c01382a7006201940448227075e0ec2018c0010bfa0cf41a2834b04a2012414e827f10fa200c43a80f50061009e032802d004e15ec66e8623004614b403780cb006e011412b85f2808b00b40378065013a009c2588cdd004600dc1c2837d0af6030a013c06f005a027411b8065009a013c08380cb0c9601b409581390cda0d842af8045004a16b401386cd0b9a1a2413d80b3006203941fe845b01e6203440b88190ffe1f8c40e841b1026145c23684d1071903ce032835d03fe0912022c02d013a032c3258065009a013c08380010536011404f80170576306c5a28279067608ec43e880301e6210204fc06506ba09ec04481cd0d0e09bc784406d805a032c04e8065009a013c08383c708e6076c04982270111013607b802d00de032c03681fb004a00dc04f809d009a0de42e4837302da123c005404d81ee00b403780cb00da07ec2d68025009a066403282a7046a3372026c02d00de032c03680f703f6009404f83c7013a188402680b18962) (ReplayFast.packedGroup 6 0x49c16085a30782199c00688e905250b0602e8e8103f709ac0db40e3a0ca01740bd8fcb05763a04071853f096a150c7be412d80ce017409681fa844339cc3eb8f80825b01742d88297078228dc143822104d60b1c096429780ba0a1615d8f86849b09ac100412d831a04b40cd416b8c1212bc0b5403f803e413426484c3007e1272046c68d011907ee10b8f8080f7018402e8ab480cf1184285806703f608944fc80e1055e0934746807b1d15093628581fb044a102415789f900ce1034126807b1aee3bdc720805904de06da126cd791dde23dc78041fb83f6019c29d822483f70abc1268067044a07ec03d8e411df20b046f1424d855e019c2858603059206047dd8225008227dc20583fd081a0b3c1b584a3093212d41cf8de51c86038e14380fe8137155c1cf845880f7180c3d580fc80cf0b64033822500820ff4285840b089a27e463189f70c06026c0d5829701c616bc142824d0f6a01ea142c2851d59038e0718224852f019c28589f9013608940d580e30c721eac49a852681c701040d583c10ad21b8a033c46105b2019c04d850b01c63f3c6e940e38136019c16e829701c50b762858fcf1acd0a5e02b82af03f603c475940e38136019c14b80e31acd0a5e3018057044a010416e80f1042e279c3648ece80cf0b641af809b00ce0a5c0fd82e900ae2bbc6ef42e995de35ca033c09b0a16180c112840b0812010420682e90d920ff41cf849909460dac197875911c2019a175c36706d60ebc25184f285b3144456682d90cba19e42f484cb064e19ea071c2e905d6354c14380e3149e1bec6b642eb85d20bac6df80e3050e02046ec42eb85d2015c10b80e3039a38d2174cd691baa015c16ec1571d79071e5ba811f038e26220ddc98503750b3e04d8ef48593016402e8d4281fb03f41aa409b88c2026a160c28707161bd44d140cd819a0f02141d0130d89037e49388ce8137026c14182af01be24d46ae8a211ab1037e57782c101be0f02160c92d0dc50a0e157809b00b2085c1418157052e3d7a141c09b00b203c402c81570b2e0f04285860313ee102c206843b05063da215fc6c51a710aee13582b78512080215ac12f119d0abe21189f682af04bc39b826d02ae3f52155c355044900d60e887a5076a00d214bc50b0c0627dc205840d08760a0e52e8b51150907ee28585ff070e318c20580c308b106ce02c81cc81c71694071413984da04e20b8c015084a12a43d14149850e06ca093c05d01e1035606a81c70f9903c6097838a8137028c04d89f70a16164c2058c6301e20e7c224824d0931045e5d084c5097e10a2078c40d0b2616a4230850b03560a6c4fc85a5021e102c1cf8449093205c425185c7096613ac19781fb01e20da41fa856c81e32974078805904d6049a078c05d14b9026e2858fcf044a045c0048007013606ac2d7850b081627dc2c980c302920a0c24c84c101e10a0e20684a30b8e24e402784eb066e073c0e981d100a234a20a4cf4d1ea2275472e40c3898e1a9c24c409b88c2142c7e785a30a16164c0d5828308120a6c13d840b18c6045c226809b0af20a5c24c814909c6030c02c8d5b1b4a0a3c37140c38b46164c0bf85dd0186175214bc40b089a043c251833f09d62bf416382d7135e198c34386771cde1a0448e409b809e133404d42838a16102c63184590ae21a9c2ab809a84b712b40cc41fd84da08020ebc05d042d028e06f83fc80c705d40fe8124805f00bc141825b1d8a00bc0318e9304720a0c051829d052e16bc2c78ed51d5e09ac769827b0c82075c682801111e60aac11a8fb1041204141078ac285573b1403c8ddb08822b820ebc51503ae0edc2dd429d852e3aea051c0a304b716ac75140a3852e028c75d83b31daa096c08240a3852e3aec051813f07ee0fcc5d742978b5a3a8a141c23905063a4a142ca2d15450a0e76989d51c6d08e60318eca81470ecc2c9816501561c3c80984a30146127425a890d0471018e01785a700c63a8a0b4c16904d6119c0ba41fd9f962eca031c02f0b463b545778e92805f018c01781fd1d8a2c4c0b28ec5028a376a0abc10b033500be0ab802e84ff02dc5318a5508e62d8a03ec0250ed601f2139c0211fdd096e13588c484ab09b407a411b84da009407ac12f0c5500be757811b00c600bc76282551d26096c1c386010b2a0a4407a425b8c020c9401c8eba84af04bc39b4255860e00ba122c26b0c55029613580a4823700bc75783071d8a018c660804100da1f4c7498ebb01eb046c07a813f87661d940dd83ed082103d63e982451bb2007437e80ea805f00bc76a40a582ea05dc7e587190c4d01de3178180805f3abc762806300ee0294749813f16263b1401781fd02ca404c0ba8fcb01ea3aec3a88dbe805f3b4475c8c35186206ac766802f033909163e9824484a705dc38c81751f9618c209fcec5014a2c4c76280631d2605940ba8fcb077638dc07aca6701e9027e135809e814b01dc0318ec5027e3a5c7598ecf0c063b642ca826d014a3afc1d980eb0fa6377a052c025014a094c097424b80be00b209fc063027e3b12122cecd1d72376413687a1014904fe30185950fa6092c749413584da08da03bceaf026a234474980631daa3b1412285d90b6206ac75d88eb00021dbc38c8739187230f4769826d005e098409f82c7046a1c046ed80771add09167628b1302ea)) (q (ReplayFast.packedGroup 6 0x80e2d48baa80ef080c30085a9175601da113c40d18e1080e0a28f410e6e3cfc49887c480ef37dc773826104fe0fa4025802f00c201941428077028a1cdc38b84c90b52180c79f826d122214541018281039e18ec11e8f2305ce346a03bc5a91e7e09b41138076850b01840ab8f3c84ff37dc7738f41028a1cdc79f8931122101de30084c9093a128c03b42618276092c6fb41439a36290c79f406580ca050c0f6c02505521e740e4c02503da16940f181c9063e0a64158821d13f5050e1308e56802f005c0a1426180ca166c130805b00be1e12130c0650b4a09843008baa84c305ec7e5821d04160b1c5a1826504de3d12126c4b501fd01962d8827500c902de06480b6848b016c48d40c38c02030a050c4230141067e2d4819e80fb16b403e42398a1a0c4210fc08f165507fe300878c83f7016c18541ed8b4e160a0f5c39b162d00d60c5803480ff0a9403f4179858e05e410441c380be03d47238f131e220a2c0a7c26f040103d613580f4820f09b431540bf80be055a032c3e900ca02fc05bc76b0b4a02dc26281c2817f01941f4827b017e04ec3b9876b0536278c04b80cb029e00142b28e5b1dda09ac18981070d0d070e0e18005126629520e1c3cb0b320d1c55b414f879611fc1f48097019610ec23785650cda084c39784f90471019605f83e900ca08e46fb80610276053c3b28f28829f0b342358e5680cb16941f480e100ca1804089413b8bb23d0a032c0651b8637ec6f08df90bb20a2c09d406580be053c0328eec829f017c0ab8f3e826b0a2c12640bf87d202fc3b5814e817f0fa40248239017e37ac05f8f1b059a11ac72440bf80c2070c05f860103d638a46e781351c4d07ae03082cd03fe387a0e1c0250b4a051412240f984aa39fa036cfc70cda030c22b40498b4a408400cc0e100da199401285a50b2203e41e781ed01c2002c00c84c50a120ee200cc12b009200620a7c0250b5a09fa07cc64f158207ac39140ef84aa3a1a06ac12b01c2140424d853506350126070856f029e140418d40459e0e00d6054803501f2011403381c3005e035402482871ce1012613589a701de074402c804881ab001c738828704d6269c0e88d2d01de01646d3821f01a603543a7833b041e261c32341c3815203e40228067005e018409781c281df04bc07741c384d639ec14380ee8153038405440f9808a019c07c81d302c21c4c7d08220820309ac05c40bd83a209ac05e816081f3019c10b870500c200ba024cda714fe34b2022c0450092019c08081c301f104060248067050e04a4080802e8387018414b412980c2073207cc0e1005d0126022804100ce0f0402486e281df1c5c390873703f60982066cae30e6d0116054804480e70fdc1f98a8e808b019c01780450b320f0401a87c100e6018409787210e6e057c15f40738b320f04033807303a201244d34073806a1f0403380f8808b019c0178035008a01cc030812f0e421cdc2cb83c102be3d92039c0731a4207444d382871cbd01ce2d88a7f1b2a01641358157056e1eec1e08f5a808b0114033802f006a0334030812f0e6e1c842d8815702be01cc1e08f96819b180c06680ef15de0d9469940cd8d8a070c3ab80cc81f32bbc69940ef94fe165c1e0828500b22bbc6d6404580ce00bc01a80f9008a16941fe80610b62055c0394045808a019c01780f900c203ba022c035008a04a47a74179841e202a094c035008a00d4033802f01f229fc6d083eb1eed03e607c8067006a3dac011800b0f3a012416040f9806a019c01780f9008b169415183d50a86111c3018045099205e427f853302fd03e653f8d9f0c0604a414480f8825309ac3c48263041e1cdc10586eb0e120b1c7f48b6102510b06527820f0f0e2fbc0e88d308507055c7b141fb858e082c106820f04561d320e1c2830f2900d60338035005e038405a412d80be015c6ca410184d6098c3998fa111b103e68328f6e81d7051446740b580ce00d401780a9816a2d2a01ac067006a04b41608009000e02a4030812f0e6e03ac10b826b1b920a1c0e1895504c103ae0eb80eb075e01840c686ef035639ec143815d031e03e40e7810100a2114a054c1fb01510b0601a812d035a075c02e82bb1ee63e44149c04113cd07ee0eb8f80825b07ec1498061006a010416083c102590b06030812f0e6e0a5c3e78287045609ac4a48260852f010413582b7058107ee149803500c2010430181fb0d9239b2149c067006a010414b83c105250a5e02083c1052d0b061e08e80819b12d45a985e2806b00d406681ad9b9628b470b40cd806a033403081ac819b00d430180671b8e09ac0db807b019a37fc4e5829395de3852066c06715de033470a41ada0ca04b615d8e208153371c5168e0e807f09b46e64035806a00fc02e80a903a204bc56940a980ba085c69a4035807e180c033812d015201740c68fa10d9e064c3b08603050a34bc01a89cb1ead04b601f827500ba03be097871701dd044e264904d0f0612742c0866d16e103be69585f51eed038e35f873902bd00fe096860301c600fc054c441078a12d424e84a300ba04bc38b818d0dae05ec7e586e904d60584077820104ca044c0d680a8807f017430182bb052600fc10b8f72855b13d4826429380ba085c7c840e380ba05ec7e581930ee2180c2d880e308820f1425a849d094213d41fd840d055a) (ReplayFast.packedGroup 6 0xc6a034c05d059a01a2052c09f006e00ac05a80a51bee0acc6e58995035a33d42d282df0a85029607080d501fe24d4052810481ff029475140d59e8603fc76b40b5816a372c6fb82870016007c18e89a6808f37dc14382cd034a099c321873301ca011c7d08e21063a2d6205ac101016a045c0a1850d0016413400f80d51d0233ec4a0826d1cfd035658b840d0a1a0a1c2058c630742112406a849b063613a427582bd05d6082c3ac82c70e72099a0a1c1431c6e0174166817b1f963f6c0728e8082870a1c09e800b003e06bc682413d80ba0b340d24117822e3a8c286800b209a007c7a08e571e7e12445338a150285045e1668e5700ba01a40ea82ad1e8102d679180b51d5e1434005904d003e3d9469281d10c523d8a05ac0b51cc504067a180ff1dae1434005904d003e3e6c31e8d3a81ff3a0c02e817b1f9614fc7cc40f59f9605d2077c2cd020103962d484c90c024134186849d0a0a101c1d28b7102cd02d602e82cd034a01a40ea82ad1e4d027e05a809f1b9502d604f8e49013e00942d6802b01ca02d40278104816b038401285ad1c7a0174077409f8b5a00ac04f80b51be2378c07282df01260ebc6f6826f0ea612b40fc40b5813e16b470180e5056626743ac82df01260ebc3a98e1e813f00dc015809f016a039402080e11d260174166806902da180478c40b5805600dc04f85ad01ca010446480e1008200942d6804f1daa09ac124816d00ae2b646b7404f80ba0b34097804e814b09ac02e82cd0171027e07280e1013e3a6413e8185087608f204fc0410b5a23240708041013e3b74135823702da125c02b90491add027e01285ad00ba03d201bc02b003600dc070802f1c223c1c02e817b1f963e2401ec2cd07f100de038801b006e00f4708801b008b36a402b8044806f00dc038c01b1ce500de00d803d006e3e1c025c28b0a323cd2022c1cd1e6900f6015801b008a012c6bd8de71e1a015c07286f91c8a051c166815d0079012e022802b01ca0384017807b009601042d688c8809700942d6801b009604bc09a8f8d059a013e1358904809727bc05240458b5a00ac00d80e5008a27bc04f8e44808b03940129055005e006c12c82a70876384409e822b17ed00ae30180450096019c2858071016a0104070840b1f9227dc1fe89e70486112404d829b010a09ec25185c7009e054c275802b1aae38fc71681991cb100ae343802b1206051c1ce40b5844a012a038c50b0c0600940b68071008208b434a84c502fe0d0408b84430809012e301804b01fe01040b6404b80360394783801b016a3cd2022c461008a012c07fc01b01c200bc0fe805d025e1c8402086030d9203fa0fecdf5006a379a025c04500820e62022c461003603941108045209a012c27a81fd042e00ba022c01b08c2039411080a9008908866fa80b51bcd0116230802f003603940fe8045096a2a5c27a821783aa0b1c38041fd9c8a02d472a40ff9e6a0884783404581fe01141458f38836f09bc7744039858e0472013c6010b521dac01383250071009e2d484c90ed61804070904d093a142425780d5004e0f1c49285f706460cec32941138a3236e207bc00f06a1006e07b801b1b9500de30085a90225006e01b8139003506a6009821b035104e6143806e81ef04e407b85a90036180c1f490250526168408940f780be006c01b821701ee3a020c7c18f049606da09cc13903f9092e13488d2842f0a240374139806e006c02f80f7834a01b6163904e803700dc00d80351bd600dc00d803500da39240a287210b5200d4301828704ea165478782e51576344a036c037003600d478c8037028a0e2a01fc5d91f35006e00d85a90b4a00dc01f806d042e37ac35f8719006e074c0c8826d16b23892036ce1b1bd2386413b80f6807f16a401f806d049601de2ec8f1a80db017c01685d91f3625147cc403f8b4a09dc125401b80ee01b401b8139006e006c10b803f1bd5085e0ff8176807f074c38c86bf03221f5c01f401b806e372470e82870bb2006a09cc6010b2a0b9402f8145027205942ec81cd1c9d04e60a2873700be085c006853f027233e20fec3e913de092a036c0770ed618041f481130ed61804264800900da0eb203bc3e900ee27bc1258dca80ef00dc03b81fd03ff176471141fd806e0a1c016817700b61afc39c851902be354200dc03703560fa401681770162018435f801b01c207fc00f874919de2aec6f440db813a00b402d890280ef017c0e640659f2e07f478c40018b8a000201cc0db007100de03b802504a600dc0388cc0806f01dc12980370b5a221201bc07704a600dc032424d830a08f6115813c81f3093401740378b5a180c01b88ed07d20a5c25a8dcb1c3e37ac36f8e20806f16b41f480a907fa00bc0128037096a08f402f80250b5a03e4724423d804a16b40a280ff051608f20e1c28b01fd019603b80650386385a14bc0250b5a0a9c7e384570cda0a163538084838716b401281c284a701dc01285ad04a60986300826084ff16b4300802504c301c42ca425380ee019413081231c4600942d685d904fe37bc1298e2484ff00942d685d904fe37041298dcc84ff0a2c159809c84c301dc032826102470cb401285ad0b3e08742ca8cd10bda17bc29b8123181a116a130c1450e6e1c5c02f80250b5a00b42ec8f990c623c6a11ecf19020e3e5a03bc0771bed))) (q (q (ReplayFast.packedGroup 6 0x25e070850d006101367e783330846013427e8037095e0f6c08a409381c214345638b1718c611643a1855704720ee2046d049044610ac5fb824f0265022e72486b705223c62043c28b1345020e11a81e705a20bf40a04015802a10d41098223011a2fda040c5c3066601f6050810908b101de025802c80e305547d3838f16aa1bda035c5a711a101a63018a97093e05fc299872c80cb180453c81bd150900ce21d80c50182056c06380fb071200ca031c05902f501465e78bf70856088c035404f8846167400880dc809b0284084898a808b0974035403781a210a420340258bb234ea011c05b1a99006e2ec8f66802f005c011801b0b52098200dc01b006e009409c8e80804b00dc00d8025009e09d40228e4d13de0f940314045803600dc0128287008a3c2c30f8f8a808b006c01b804f04ea00fc02682870a320112026c01b006e013c13a803f0099013e74080251f0e0a1c28c8287039a016c6d980811b0501361ea8287002e02c40e787c701b50116143802d00b6360c0798cea806f006c00b80451e81006e01b82890036038c0128a4f041e08740bb8789009701dc7834037802e011401b8e56807309940858124806f005c00d828b0776009402480370072413a012c0170046112c5638024809304ec79a40458b5a2c5201bc28b002e0eec022401b806e0a240378037003600d4724401b806a0a24054801b149e012c0248ec48097293c10e81291d25012628c821d036635ea022c02b013900de00b83bb1cae005c1dd801b1e6a0a2c00b83bb01523a8c030814f1e7d00ae13581b6804b101c4fc8bcf083a141424480d9097e29ea00dc0170896270a00cc4130e55005e0128019003600ac00b80190a1a2c5c17180e1158e318c224831b0a72087409581f504e2082c25f8f9d0099006e00b8037004a006c00c402b843a009e104820b063204dc3344025802e006400fc2950449006e0e48122802f006c7088071003e0114013801b1f0e007c02280190056009400c81f5002d011600d801f0032168430180a907fa103c762816d0b520174022818f1e71011602e818f1b123cdc103828b0d81007e038801b0032007c2cd81ed00920a1c0d480448093007c00c81ed00363cd200fc01f00363e1c30082030031011e02b81cc803f007c00c807100570a3c037401f803e006c79a801b04fe3e1a00fc01f004b006c79a81230031007e00d8025003e3952012c01b004a39ca00fc61300363c7c14d828b0152006c7998f370c82180c30980191d8a01740ae801f1a3212b4355401f803e003c1218a2f05862e2c32681f300a1009600d8297096a070c0548ec480330064023802500363842012c019004a00ac02481eb1c92019c749813d1e350126024802b803200ac023c423011500ae01280350032006c0138f870036006402383cb08fe02dc06589e3012e00141a48565042619b4397802b005d011e012801b137d00ae02e802a804b0064012804f00ca0324045804b008e3baa032c01900363b8c785807d004d013e0128019009e07ac064808b008e0abc7768e8900d238fa027c0250093006c78340258032012401280c90116011c7a0804b8192022c157842101ce10cc0cf892506da0432024c019004a07ac064808b055e011c7518f4300d2395a023c093054e11240c44025808e006c79a80e10032006c2d680251fde3e146d4805704a9011e017805d00363cd47c285ad023500ae09a8e72803301246e580490056001c00d8e11044a388c3ce8e211bd6001414580191bee011c6ed82e3030e293c14f820f097e1e1c06a401980561e740248007003638441128deb1c060014025850d162e027c206801904fa387c70b844904da1b9418d8cf50a7209c4507404b8b5a388414581850466387c13687870aea083c0e7820b03960b6c1a18298809300ac3ce8007000a012478c8e4900363c1c1128f1b00d2033c749404980560124038804b009e16941718e7b03ae38da027c0070f3a00147408127030e38dc22184490169012e024804b0b5a395a025c02b0092001400380710096395c027850d162e09f463184490149013e002804f1c6d012e00382251d050126015879d000e0124112804b050e2bbc7cd813d1daa2b1c2868b1708920c6c041808700c9033e2868b17158e318c224831b0a7204ac25f849b05c60bb2025c0490056012c00382250f3a00147cd8f410b5a013c76a850d162e09f47cb8449020e0c6c0978083010f015c6db404b805601241c3804b00d2021c171829c810f001c00280871d46143458b818708920c6c79f808302ae015c6c64087800e001413e8443089202d413e84490886021c7698ad914ae055a025c02b000e012411280051e8616b4112827d0876110c224824d016a3b5a024c02b0f3a006c7c3804900960112024c02b0f3a006c7c38007019e3e24034802f0516006c0c28049198e3e0407285911f0a09b453387870e62083c3868b270bd90396145825f096a1a8c7c240cf8f3a3e1c14580ce81ab001c00283ab075a3f1c224835311aa3772067c0070c0602a407c825e816b143458b80a5863614e4176812b097e126a04fc6af02d9021e12f84bf019e27cc09540378b52180419280e48057027c01b802b014a3c6c7738e491bd6021c070813d1d25021e6f5828701ca3c64034838b149e076c7498d7f0a1a2c5c56380870892) (ReplayFast.packedGroup 6 0x1cdc3c88c70800300047c2826f000214a410e820b0bce0b1c13287370e621d5c3868e5f012612b4340822706d5000636c809900e2005c7bb85290002180c0c58db500b60044001894e8023016c301821d052a01bc1448f630826263c20f80111a7a0e8c7ca4001802e00040528f511efe006475e40a58002016c19a82f902ed00066b880011b7902660388529014a026400b82451e9d029613780a500b601b603680b8814b09bc6cc8d6f095a018436d833502f6080409f83b50f621ba403fc07f0c1d01c636c80a9002e01c40528da3018a3dfa052c071015209bc10e820b058e09947e581750bb2017a038c52901520384053859f043a0d441058209001e0b1c115807100b605ec6278fcb039e1e640d140719b3636f467483b50bb201c430080a4814f14a4054826f043a0d44105800f058e099405c8fcb00b605d42ec83f307ee36745478cec80a716847d48c4300a609e2052c3630222016c6dd409f8b22103a03fc07f01d902060f780130452020465982cb179e3f0c5824099802e3682049c4ad0c21022e211818281130d1417889a480bf005c7bd402380be008a03dc07b03f63b12043cadb0bfa2a742bd821118e1004620780a919163b4c6da80111f1d0206040822920da2f3c0568cb281032f3c6598cb72091010e10a81f1120d0036021800c80c70204006405d83160032008ca190021014e1688b3e8073051c031826f080500a600b801580623bfa008c7590ec2237a006c09300620054008800d005e05d47e582b30071005602986010b56003400a801d0126025c2ca835516be00a4053826b0c562b7c6ed4053812600340148011002a007401980530b4e08bc05d820f0066376c02e8e290f120a2c6e7405d859a0222029c033070e376c2e5826b0c561bac6a681e51c3d00460498011001a380c0358e171c3e09ac3db875911f100be0ff8e1080530044701800d801a024c008801500a600bc02f8029003a051409f8086805f022c02e802e8117055c7c2405380a60a0a043c17b0dd21c5c135843f02c2066c12087370e2e06ac313826504c6169c17082a1060a33140ec400d81260e1c2e58033010d000e0018759008200341d986f1086d00be01786a10169014e02e812d0d4200ba008c0930022005404c80531c2e388470f808b1b95004600a80c10126005400e80110196002c052808681130acc1464087856a017452b40538b56022200ac015013e031c70f8e1100a6176471180e1021e021a00ac015017e024c00a80c701c2043c04381451f3217644754015813e0334697815700ae09b404f80931b5200547ab8701058e099480187a8819b3e1404fc0c7013e024a065c0df005d03261f68920818f024c15a80c71bb6024c1c3816f0b96190a063c38700be015c02e8ec50b9635ba05bc6030555026e285840b18c6116404d8284812702dc04940c58bb223f205bc017016e3822060c0e1135502de05b801701d63daa05bc0170b9602da05dc20b154e0bd433440b7802e368402b82b4816b015c6d440b185e60242052c04102e1027602b805d1ad1024e00b8efe810f02a4112802e8103020411a8209041e08341638017010e3bfa040c0810061022e25c8246810f202c7bb4083876a06ec20f4081846a09ac25582c70b0e082203cc1730c6d01de066803c80cb02ec3974033802e024a018c03100f23b9a018c0651c9200cc0548e9300623c1c030818d0dde2b8c39b8041198201dc78c80871bd501e6724803301523a4c0188f0700c22b8c4f6407780ca39240208033198212ac5208f1880cb00cc0548e9300623c1c03080651bd6064c3b080771dea02041b2806b00f102060188f070ea23c3a03bc03301523a4c0188f0700c2180c03b8a35139601e60418ee680ef01946f5803301523a4c0c9876100623c1c22080610c063c3c3b1855b096a344c54b816b0939019601980a91d2600c478380610c06019477a80771dce0cd407887610eb23c641b288df1e1d01de77a803301523a4c0188f0700c22cbc09f8f0e80cb00cc0548e9300623c1c03086030f82344c0c6817b1f423f2c0328ee702be3c644e58f0f15760a1c7244065810212aa019cf1b0062012c783803301c23a4c5e38e4900c20b343ed8657034a37ac0bd843b1dce1c1c805863680670194773803300623c1c03b805b1afe3924143851880ef00c40258f071dea058c7878365010501960328deb0062012c11f8f0680cb00c478387af00b600c403b4033806637ac03c8ee700623c1c220805f00960194041c0f11e3101e60188f07006637ac220805f070e01e402589ab1a2639240c68a791f4e13d41948f190c0209ec7de81031256255a040c2c712560992019c03100963c1c0198e9300c20d8a019c031009600cc7738e49050e067478b40338f82344c0188f07046a09cc0108d7f00b63924081818d02fa1b3c377876d006610042ad88c309ea3c3c0418f1880630e1c0188603044a019c15789f706aa03f47738ef5081a16ac5d388da8063020478d803101c23a4c0528ee7011602746f540a59c92038474989ed050e2b7c058403180623b9c0528e931c9207341438059016314646bf40a5812e2b1c7248f19014310ec128838a80633c6c0458deb013e3a4c16689270e6e099c724828b03aa3c6427a8030813f0e1c04940819dea0e1c0268080813b249c39b892b01d1)) (q (ReplayFast.packedGroup 6 0xcc15485270766012c2568e7e8067038471640318062005c7364031806200cc7288041006a07a401b8d58806700c41c38041006a2b7c019803d1aad00ce004800700c60aa401a8adf008200cc2078d5c807b0044207803880630004033803f0e7200c40988e4e8063000401e803080930b34024405780ae068a001c0031e69015e1348045808a0992001c00311f9013e00180aa809b000c20b404b80061bda024c0030241011e001811c808b000c07a403f800605da01dc011007300c4770403580060592019c00311ad00be014802d800605a2015c05904ad006e0018148802b000c1e1400f805a000e00a80030bb2005c7bd8017002a00ec7968017002a000c007806300d61b647b98da10f7214a47a740158006005400d802b0006018c10e86790ebe01440ef8ca100ea08ac7318eaf0f9e380a00dc02b0006006c031832d03ea08742ce80950a9e23fc54e8ada8057000c01d813b00763c8c01d8529007d000e01d8045000600ac771859f081e08746c4802f00b200d4762402f808a000c015803b1dc600ec10e80490cf23b1401780391e3d00be10e803b001e39540c086e7031a1b3c2b1402b808a000c0158063043a1d7c2cf840f00f619e405a802e8057018c10e859f065a08241058233058e070401982f503ba068c13480b88007000c00fc02b003e018a001c0470006012c10e8209052a020401d8d8d00b2009c751404b80763b9a023c03b01163b9a001c00300763c8a001c03b1dce003c041821d04160b1c01d8003002e3cba022c0110077000401480bd001d005600a8073001d005600a800e80733cdc256859f081e00e46c44037881e018a01ac67900910096009821b0d260244218874e802b0ed4064841e801f00940078035002a0122012c00f00c608742cf803b0049003e01a800f00570114031400f806e00aa006c1e1011e087c00781a7001a0ac411a81c4808b0cb410e859f0412082c0e080330656077c04381a28067167c10e8aa518e100ae00a805b006a0a540458351043a167c00782090416009c18c82c705b60bdc17a81a318e2418c20e898b03c6013479140158002005200cc0450415005600a80290056018c00c80370c8603bc01a805f003200d400a8e2300b600ac01480351a76013c7b38a211f260d940938f9a803300a403180190056005402580331ade376c0238e36809700ac03180368087005c021402b80520ad40318035009200ac00a802f00ae36a411185e713dd00560318035002a01240258035126a27ba00ac017002a01740318011126a00dc0278e6300c2041471b82710a0614340328159028205e473f4061806a01846dc825b1f31018613582cd007a0c8414687330e6e1cc40e9820f1f421bac386820904562b7c6da81b5095a01fa02ec05d002e34aa02ec0631a36017468280971a722b1c0508cfa80bb00d4031803719ce34ec1668059069a02e2012c035004a34ba028c32d00a1016e00b8011002901360018d1c806b00d40268035065a016c028c05103ed016e01a81df065a07d410e82950b3e328410581a300ea070415c88c7154e19cc034405185a61622026c00101ee346a01ac035005100fe7738035806a0042015c02b000200d4014402b8bb2000478d802b007e0a2415d85d900b6044a015c36504ee00042ec8f1b145a3a0a008c01100320a4402e4019802e013479a80430022013479a8019006e00ac79640199e86013479a80371b1a3cb4008809700323a8a015c18b05b20d9428589f70816103421d802b018605442608085094613a427580510f6e1d641758d8503323a6a028cf251e7a363c7528059061d0136026813b02d10046008818b00c63cd4008818b00c605a4024804d81523cfc751806102ad010e2e18333055e013403e40118316018c008803797ee01442159049179e14b4099808d01a602ca008c18b00c6005c00880430146142c30189f70b5e0a6c2058427089a00dc13d802b15fa0b1c16b82650cc6071c39886770c923f5c2ee8191039e175427782c480870abc021809b016d010e16c8f311be6027409a8e528023062c03180171b1a3cb40088f4100323a8c13880e10a0614345638159028210ec0df8e568033016403b40118316018c00b8f2d1e92004413880e10a0614345638159028210ec0df8e5a80233634751805902ae3d1a000c0110002103c020821b04121a4c2cd89f5002606ac0368043003101b653f823b168a0682021c34305ee022200cc0410d5e08943344011802e004400c859b000202bc10e82950412082c112822b0632009c16382db05ee068c0e781b10e421c7c7e5804303d23f6c76c40439fb636ea00cc001035608741058209052a167c112802700321cf46528ae4804f019401940118022166c0218001043a08240d5820b063208ec1158295011602bc1128027095a019439e82f705ea068c63881cf081a0dac7dd871b036101962868b1700ca2b1a013c20b058e0824115826f0bce0d3c73340118022009c10e820b058e000e256826f0005009e000808b043a365c104820b04de08ac163806d069e01647b080971d590066205859f043a0824105802704ba08c461b4011802212b400080191b42035c7bc80971d76016435580f71a55006625687ab11f20ecc2b5843b158e09bc0fc86db1b72016476b40118002022c10e85e71cc5000e31682650d02) (q (ReplayFast.packedGroup 4 0x1c00980551f5209a400581b900460812003c003002e0014196801900f600540034017801a0014001801906760d0c62182db095601ea006c00500060064028833b03be004402a800d00f600843af823513b23f742b9847500f100460018343000a0cb400c87d3011e009403d400580060cb400b875f0036001400e80110122053400f81dd17bd008e1638044803f08cc27b40118006005c3af80108037000c00b801b0b1e0b5410581df058e015a00dc003002e007c1a181950502006c105401f80060b5400bc003002e08d40038197038a0a04106801b858e011a00bc21b0023006401180b51c21000e00b803b00223c8c00c8f3500063634029803f0b8a3a8a001c0190005004600c8f350022027c01a81191b19004600c8f3500221b646c64007800e323a005c0070015006600c801f1e7e00fc38c801b20a6005c01c4019803e3cfc013820f005210242038019041100a6206804c804f007c0218f228037001c00f821d01160204104820b058e006c79f80270e7a0bd4638840d009a361474d802b1341006e0038224802b00843af819704320cc408f4011800e013a004c1f700c5001e003801b0011001e008800706a200a2004c0091ce6038400a8e36801339fc0048e8300920412004c2af1cc600c400b814b0012001c01689990002) (ReplayFast.packedGroup 1 0x18001005d000e007805b000600641968005001a001c3e9808f0022002403d821b002602c439e40078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31119 : (runProg 6 (evenMask 217) (s31119,get4 s31119 0) p31119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h55 h57 h69 h74 h75 h85 h89 h105 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s31119 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4059,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1041,Z5196,Z1041,Z1041⟩,⟨Z1897,Z6162,Z1897,Z1897⟩,⟨(R u113 (R u105 Z2933 105) 113),Z7131,(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨Z290,Z4411,Z290,Z290⟩,⟨Z1360,Z5355,Z1360,Z1360⟩,⟨(R u112 Z2076 112),Z6533,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3158,(R (R (R Z7393 u55 55) u75 75) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z565,Z4848,Z565,Z565⟩,⟨(R u96 Z1561 96),Z5681,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2328 105),Z6785,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3441,(R Z7536 u122 122),Z3441,Z3441⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5046,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1761 u97 97),Z5875,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2481 112),(R Z6956 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3759,(R (R Z7804 u55 55) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5241,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1955,(R Z6286 u75 75),Z1955,Z1955⟩,⟨Z3028,(R (R Z7168 u55 55) u119 119),Z3028,Z3028⟩⟩,⟨⟨Z320,Z4555,Z320,Z320⟩,⟨(R u32 Z1418 32),Z5394,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 (R Z2135 u97 97) 105),Z6572,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7417,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z634,Z4911,Z634,Z634⟩,⟨(R u96 Z1604 96),Z5716,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z6840,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3505,Z7591,Z3505,Z3505⟩⟩,⟨⟨(R Z930 u81 81),Z5067,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1809,Z5996,Z1809,Z1809⟩,⟨(R u113 Z2558 113),(R (R Z7005 u55 55) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3827⟩⟩,⟨⟨⟨Z179,Z4199,Z179,Z179⟩,⟨(R u32 Z1212 32),Z5265,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,(R Z6338 u122 122),Z1990,Z1990⟩,⟨Z3054,(R Z7310 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R Z349 u69 69),Z4727,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1457 96),Z5548,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2218 105),Z6628,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3331,Z7460,Z3331,Z3331⟩⟩,⟨⟨(R Z669 u69 69),Z4940,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1647 96),Z5782,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6886,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3614,(R (R Z7628 u55 55) u119 119),Z3614,Z3614⟩⟩,⟨⟨Z980,Z5115,Z980,Z980⟩,⟨Z1840,Z6050,Z1840,Z1840⟩,⟨Z2668,(R Z7054 u75 75),Z2668,Z2668⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4267,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5306,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u48 Z2039 48),Z6396,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3115,(R Z7356 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4773,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1521 32),Z5629,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),Z6713,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3395,Z7492,Z3395,Z3395⟩⟩,⟨⟨Z737,Z4996,Z737,Z737⟩,⟨Z1723,Z5836,Z1723,Z1723⟩,⟨(R u112 Z2437 112),(R Z6930 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3651,Z7757,Z3651,Z3651⟩⟩,⟨⟨Z1018,Z5146,Z1018,Z1018⟩,⟨Z1865,(R Z6106 u75 75),Z1865,Z1865⟩,⟨(R u118 Z2776 118),Z7082,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5202,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6240 u75 75),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2962,(R (R Z7141 u55 55) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R Z294 u69 69),Z4459,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u25 Z1375 25),Z5362,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u105 Z2113 105),Z6538,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R Z3207 u122 122),Z7398,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4863,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1575 32),Z5695,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2334 105),Z6791,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3447,(R Z7543 u122 122),Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5053,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u112 Z2485 112),Z6963,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3763,(R (R Z7814 u55 55) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,⟨(R u118 Z1140 118),Z5250,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1959,Z6298,Z1959,Z1959⟩,⟨Z3032,Z7172,Z3032,Z3032⟩⟩,⟨⟨(R Z326 u3 3),Z4599,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1426 32),Z5413,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2154 10),(R (R Z6588 u55 55) u119 119),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3317,Z7444,Z3317,Z3317⟩⟩,⟨⟨(R Z643 u9 9),Z4921,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1608 96),Z5744,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),Z6850,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3528,Z7596,Z3528,Z3528⟩⟩,⟨⟨(R Z934 u81 81),Z5071,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1814 u97 97),(R (R Z6014 u55 55) u119 119),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2615 113),(R (R Z7012 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3831⟩⟩,⟨⟨⟨Z187,Z4215,Z187,Z187⟩,⟨(R u32 Z1221 32),Z5271,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,Z6350,Z2014,Z2014⟩,⟨Z3098,(R (R (R Z7316 u55 55) u75 75) u119 119),Z3098,Z3098⟩⟩,⟨⟨Z354,Z4741,Z354,Z354⟩,⟨(R u25 Z1473 25),Z5581,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u105 Z2229 105),(R Z6662 u122 122),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3339,Z7466,Z3339,Z3339⟩⟩,⟨⟨(R u10 Z690 10),Z4950,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u96 Z1651 96),Z5787,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6893,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3618,Z7632,Z3618,Z3618⟩⟩,⟨⟨(R Z985 u81 81),Z5122,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,Z6066,Z1846,Z1846⟩,⟨Z2673,(R Z7062 u75 75),Z2673,Z2673⟩,Z3870⟩⟩,⟨⟨⟨Z261,Z4287,Z261,Z261⟩,⟨Z1307,Z5332,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6412,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3125,(R Z7361 u75 75),Z3125,Z3125⟩⟩,⟨⟨(R u10 Z478 10),Z4780,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1533 32),Z5640,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R Z6728 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3417,(R Z7498 u122 122),Z3417,Z3417⟩⟩,⟨⟨Z742,Z5002,Z742,Z742⟩,⟨(R (R Z1736 u2 2) u50 50),Z5857,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2462 48),Z6937,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3660,(R Z7766 u122 122),Z3660,Z3660⟩⟩,⟨⟨Z1023,Z5167,Z1023,Z1023⟩,⟨Z1871,Z6116,Z1871,Z1871⟩,⟨(R u118 Z2780 118),Z7089,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4095,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1116 u21 21),Z5222,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1929,(R Z6258 u75 75),Z1929,Z1929⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7148 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4487,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1395,Z5370,Z1395,Z1395⟩,⟨(R u105 Z2121 105),(R (R Z6554 u55 55) u119 119),(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨(R Z3258 u119 119),Z7405,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z620,Z4882,Z620,Z620⟩,⟨(R u32 Z1580 32),Z5704,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z6798,Z2341,Z2341⟩,⟨Z3488,(R Z7554 u122 122),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5058,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5966 u75 75),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),Z6969,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3769,(R (R Z7838 u55 55) u119 119),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z161,Z4163,Z161,Z161⟩,⟨(R u85 Z1177 85),Z5257,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 Z1966 118),Z6325,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3043,(R Z7298 u75 75),Z3043,Z3043⟩⟩,⟨⟨Z335,Z4627,Z335,Z335⟩,⟨(R u96 Z1440 96),Z5417,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2167 105),Z6598,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3321,(R Z7450 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z651,Z4927,Z651,Z651⟩,⟨(R u32 Z1632 32),Z5748,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),(R Z6860 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3553,Z7603,Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5078,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z6022,Z1820,Z1820⟩,⟨Z2628,(R Z7024 u122 122),Z2628,Z2628⟩,Z3849⟩⟩,⟨⟨⟨Z191,Z4231,Z191,Z191⟩,⟨(R u96 Z1236 96),Z5286,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2024 u119 119),Z6372,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3103,(R Z7322 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z379,Z4752,Z379,Z379⟩,⟨(R u85 Z1500 85),Z5592,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2248 48),Z6672,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3357,Z7478,Z3357,Z3357⟩⟩,⟨⟨(R Z718 u74 74),Z4971,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1655 96),Z5816,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6899,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3633,(R Z7738 u122 122),Z3633,Z3633⟩⟩,⟨⟨Z992,Z5135,Z992,Z992⟩,⟨Z1852,(R (R Z6086 u55 55) u119 119),Z1852,Z1852⟩,⟨Z2677,Z7068,Z2677,Z2677⟩,Z3875⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4347,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u10 Z1324 10),Z5342,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u112 Z2061 112),Z6428,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3138,(R Z7371 u75 75),Z3138,Z3138⟩⟩,⟨⟨Z518,Z4814,Z518,Z518⟩,⟨(R u96 Z1547 96),Z5649,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z6740,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3425,Z7523,Z3425,Z3425⟩⟩,⟨⟨(R Z772 u75 75),Z5015,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1751,Z5864,Z1751,Z1751⟩,⟨(R u112 Z2473 112),(R Z6943 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3670,Z7775,Z3670,Z3670⟩⟩,⟨⟨Z1028,Z5184,Z1028,Z1028⟩,⟨Z1880,Z6134,Z1880,Z1880⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7094,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4111,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1126 85),Z5230,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1950 u54 54),(R (R (R Z6278 u55 55) u75 75) u119 119),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3009,(R Z7160 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z303,Z4519,Z303,Z303⟩,⟨(R (R Z1409 u75 75) u89 89),Z5377,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6562,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7410,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z627,Z4905,Z627,Z627⟩,⟨(R u96 Z1600 96),Z5712,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z6810,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3496,(R (R Z7562 u55 55) u119 119),Z3496,Z3496⟩⟩,⟨⟨Z922,Z5063,Z922,Z922⟩,⟨Z1799,Z5980,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R (R Z6997 u55 55) u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3794,(R (R (R Z7850 u55 55) u119 119) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z172,Z4179,Z172,Z172⟩,⟨Z1191,Z5261,Z1191,Z1191⟩,⟨Z1972,(R (R Z6333 u55 55) u119 119),Z1972,Z1972⟩,⟨Z3048,(R (R Z7304 u75 75) u122 122),Z3048,Z3048⟩⟩,⟨⟨Z345,Z4679,Z345,Z345⟩,⟨(R u96 Z1450 96),Z5524,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,(R Z6618 u122 122),Z2209,Z2209⟩,⟨Z3325,Z7455,Z3325,Z3325⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R u96 Z1643 96),Z5760,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),(R (R Z6879 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3561,Z7610,Z3561,Z3561⟩⟩,⟨⟨Z968,Z5097,Z968,Z968⟩,⟨Z1830,(R Z6038 u75 75),Z1830,Z1830⟩,⟨Z2648,(R (R Z7033 u55 55) u119 119),Z2648,Z2648⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4247,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1244 96),Z5298,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2028 u119 119),(R (R Z6388 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3108,(R (R Z7329 u75 75) u122 122),Z3108,Z3108⟩⟩,⟨⟨Z400,Z4763,Z400,Z400⟩,⟨(R u85 Z1512 85),Z5611,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2259 48),(R (R Z6696 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,(R Z7486 u122 122),Z3385,Z3385⟩⟩,⟨⟨(R Z723 u74 74),Z4984,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5826,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2433 112),(R Z6922 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3641,(R Z7745 u122 122),Z3641,Z3641⟩⟩,⟨⟨Z1014,Z5141,Z1014,Z1014⟩,⟨Z1857,Z6094,Z1857,Z1857⟩,⟨(R u49 Z2698 49),Z7076,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3879⟩⟩,⟨⟨⟨Z285,Z4387,Z285,Z285⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5347,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2070 112),(R Z6440 u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3153 u117 117),(R Z7376 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4828,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5661,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,(R Z6773 u75 75),Z2315,Z2315⟩,⟨Z3433,Z7529,Z3433,Z3433⟩⟩,⟨⟨Z777,Z5037,Z777,Z777⟩,⟨Z1756,Z5869,Z1756,Z1756⟩,⟨(R u112 Z2477 112),Z6950,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3719,(R (R Z7792 u55 55) u119 119),Z3719,Z3719⟩⟩,⟨⟨Z1037,Z5189,Z1037,Z1037⟩,⟨Z1892,(R (R Z6154 u55 55) u119 119),Z1892,Z1892⟩,⟨(R Z2866 u54 54),Z7105,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4067,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u85 Z1070 85),Z5197,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1899,Z6166,Z1899,Z1899⟩,⟨(R u113 (R u105 Z2936 105) 113),(R (R Z7133 u55 55) u119 119),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨Z291,Z4419,Z291,Z291⟩,⟨(R u25 Z1364 25),Z5357,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨Z2079,Z6534,Z2079,Z2079⟩,⟨Z3165,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3165,Z3165⟩⟩,⟨⟨(R u10 Z567 10),Z4853,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1572,Z5684,Z1572,Z1572⟩,⟨Z2330,Z6787,Z2330,Z2330⟩,⟨Z3443,Z7537,Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5047,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1762 u97 97),Z5879,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2482 112),Z6957,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3760,(R Z7805 u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5242,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u118 Z1956 118),(R Z6288 u75 75),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3029,(R (R Z7169 u55 55) u119 119),Z3029,Z3029⟩⟩,⟨⟨(R Z321 u3 3),Z4567,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1419 32),Z5407,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6578,Z2136,Z2136⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7419 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z638,Z4912,Z638,Z638⟩,⟨(R u96 Z1605 96),Z5720,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z6842,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3506,(R (R Z7593 u55 55) u119 119),Z3506,Z3506⟩⟩,⟨⟨(R Z931 u81 81),Z5068,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1810,Z5998,Z1810,Z1810⟩,⟨(R u113 Z2603 113),(R Z7006 u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3828⟩⟩,⟨⟨⟨Z183,Z4203,Z183,Z183⟩,⟨(R u32 Z1215 32),Z5266,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,(R Z6340 u122 122),Z2004,Z2004⟩,⟨Z3077,(R Z7311 u75 75),Z3077,Z3077⟩⟩,⟨⟨(R Z350 u69 69),Z4734,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1458 96),Z5562,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,(R (R Z6658 u55 55) u119 119),Z2223,Z2223⟩,⟨Z3333,Z7462,Z3333,Z3333⟩⟩,⟨⟨(R Z670 u69 69),Z4942,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1648 96),Z5784,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6887,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3615,(R (R Z7629 u55 55) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z981,Z5116,Z981,Z981⟩,⟨Z1843,Z6052,Z1843,Z1843⟩,⟨Z2670,(R Z7055 u75 75),Z2670,Z2670⟩,Z3863⟩⟩,⟨⟨⟨Z247,Z4275,Z247,Z247⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5309,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2041 48),Z6398,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3119,(R (R (R Z7358 u55 55) u75 75) u119 119),Z3119,Z3119⟩⟩,⟨⟨(R u10 Z471 10),Z4774,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1522 32),Z5633,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6718,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3397,Z7493,Z3397,Z3397⟩⟩,⟨⟨Z738,Z4997,Z738,Z738⟩,⟨(R Z1733 u50 50),Z5837,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2456 48),Z6932,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3654,(R (R (R Z7763 u55 55) u119 119) u122 122),Z3654,Z3654⟩⟩,⟨⟨Z1019,Z5147,Z1019,Z1019⟩,⟨Z1866,(R Z6108 u75 75),Z1866,Z1866⟩,⟨(R u118 Z2777 118),Z7085,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4083,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5203,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6242 u75 75),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2965,(R Z7142 u122 122),Z2965,Z2965⟩⟩,⟨⟨(R Z295 u69 69),Z4475,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u25 Z1376 25),Z5363,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u105 Z2115 105),Z6540,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z3224,Z7401,Z3224,Z3224⟩⟩,⟨⟨(R Z616 u75 75),Z4865,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1576 32),Z5696,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2338 105),Z6792,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3452,Z7544,Z3452,Z3452⟩⟩,⟨⟨Z883,Z5054,Z883,Z883⟩,⟨(R Z1787 u3 3),Z5956,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2487 112),Z6965,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3764,(R Z7815 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,Z4151,Z158,Z158⟩,⟨Z1148,Z5252,Z1148,Z1148⟩,⟨(R u118 Z1960 118),Z6310,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3035,(R Z7293 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z331,Z4603,Z331,Z331⟩,⟨(R u32 Z1430 32),Z5414,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u10 Z2155 10),(R Z6590 u122 122),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3318,Z7445,Z3318,Z3318⟩⟩,⟨⟨(R Z644 u9 9),Z4924,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1627 32),Z5745,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),(R (R Z6852 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3533,Z7597,Z3533,Z3533⟩⟩,⟨⟨Z936,Z5072,Z936,Z936⟩,⟨(R Z1815 u97 97),(R (R Z6016 u55 55) u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),(R Z7013 u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3832⟩⟩,⟨⟨⟨Z188,Z4219,Z188,Z188⟩,⟨(R u96 Z1229 96),Z5272,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z6362,Z2016,Z2016⟩,⟨(R Z3099 u122 122),(R (R Z7317 u75 75) u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z374,Z4742,Z374,Z374⟩,⟨Z1482,Z5583,Z1482,Z1482⟩,⟨Z2232,(R Z6664 u122 122),Z2232,Z2232⟩,⟨Z3341,(R (R Z7475 u55 55) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z695,Z4957,Z695,Z695⟩,⟨(R u96 Z1652 96),Z5788,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6895,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3619,Z7733,Z3619,Z3619⟩⟩,⟨⟨(R Z986 u81 81),Z5128,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,Z6070,Z1847,Z1847⟩,⟨Z2674,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2674,Z2674⟩,Z3871⟩⟩,⟨⟨⟨Z262,Z4291,Z262,Z262⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5336,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u48 Z2048 48),Z6414,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3127 u57 57),(R Z7362 u75 75),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4786,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1534 32),Z5643,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),Z6729,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3418,Z7499,Z3418,Z3418⟩⟩,⟨⟨Z748,Z5007,Z748,Z748⟩,⟨(R (R Z1737 u2 2) u50 50),Z5859,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2468 48),Z6938,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3663,(R (R Z7772 u55 55) u119 119),Z3663,Z3663⟩⟩,⟨⟨Z1024,Z5173,Z1024,Z1024⟩,⟨Z1873,Z6118,Z1873,Z1873⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7091 u55 55) u119 119),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5223,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1931,(R Z6262 u75 75),Z1931,Z1931⟩,⟨Z2999,(R Z7149 u122 122),Z2999,Z2999⟩⟩,⟨⟨Z299,Z4491,Z299,Z299⟩,⟨Z1404,Z5371,Z1404,Z1404⟩,⟨(R u105 Z2122 105),(R (R Z6556 u55 55) u119 119),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R Z3261 u119 119),(R (R Z7407 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z621,Z4900,Z621,Z621⟩,⟨(R u32 Z1581 32),Z5705,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,(R (R Z6802 u55 55) u119 119),Z2345,Z2345⟩,⟨Z3489,Z7555,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5060,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R u113 Z2512 113),Z6992,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3771,(R (R Z7839 u55 55) u119 119),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4167,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1185 85),Z5258,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1967 118),Z6326,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3044,(R Z7299 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z336,Z4651,Z336,Z336⟩,⟨(R u96 Z1444 96),Z5451,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6608,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3322,Z7451,Z3322,Z3322⟩⟩,⟨⟨Z654,Z4928,Z654,Z654⟩,⟨(R u32 Z1633 32),Z5750,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z6861,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3555,Z7606,Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5083,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z6026,Z1821,Z1821⟩,⟨Z2645,Z7025,Z2645,Z2645⟩,Z3852⟩⟩,⟨⟨⟨Z192,Z4235,Z192,Z192⟩,⟨(R u96 Z1238 96),Z5288,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6378,Z2025,Z2025⟩,⟨(R Z3104 u122 122),(R Z7323 u75 75),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z380,Z4756,Z380,Z380⟩,⟨(R u85 Z1501 85),Z5597,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2249 48),(R (R (R Z6690 u55 55) u119 119) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,(R (R (R Z7483 u55 55) u119 119) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R Z719 u74 74),Z4979,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1656 96),Z5823,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R Z6917 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3635,Z7740,Z3635,Z3635⟩⟩,⟨⟨Z993,Z5137,Z993,Z993⟩,⟨Z1853,(R (R Z6088 u55 55) u119 119),Z1853,Z1853⟩,⟨Z2678,Z7072,Z2678,Z2678⟩,Z3876⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4371,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u10 Z1327 10),Z5343,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2064 112),(R (R Z6434 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3141,(R (R (R Z7373 u55 55) u75 75) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z519,Z4816,Z519,Z519⟩,⟨(R u96 Z1548 96),Z5650,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2292,Z6742,Z2292,Z2292⟩,⟨Z3427,Z7525,Z3427,Z3427⟩⟩,⟨⟨(R Z773 u75 75),Z5016,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1753,Z5866,Z1753,Z1753⟩,⟨(R u112 Z2474 112),Z6944,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3672,(R (R Z7783 u55 55) u119 119),Z3672,Z3672⟩⟩,⟨⟨Z1029,Z5185,Z1029,Z1029⟩,⟨Z1881,Z6138,Z1881,Z1881⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7098,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1127 85),Z5235,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1951,(R (R (R Z6280 u55 55) u75 75) u119 119),Z1951,Z1951⟩,⟨Z3018,Z7161,Z3018,Z3018⟩⟩,⟨⟨Z308,Z4531,Z308,Z308⟩,⟨(R (R Z1410 u75 75) u89 89),Z5381,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6564,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7413,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z628,Z4908,Z628,Z628⟩,⟨(R u96 Z1601 96),Z5713,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R (R Z6814 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3498,(R (R Z7563 u55 55) u119 119),Z3498,Z3498⟩⟩,⟨⟨Z923,Z5064,Z923,Z923⟩,⟨Z1800,Z5990,Z1800,Z1800⟩,⟨(R u113 Z2552 113),(R Z6998 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3800,(R (R Z7851 u55 55) u119 119),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z173,Z4183,Z173,Z173⟩,⟨(R Z1199 u119 119),Z5262,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1977,(R (R Z6334 u55 55) u119 119),Z1977,Z1977⟩,⟨Z3049,(R Z7305 u75 75),Z3049,Z3049⟩⟩,⟨⟨Z346,Z4683,Z346,Z346⟩,⟨(R u96 Z1451 96),Z5526,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2210 u41 41),(R Z6620 u122 122),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3326,(R (R Z7457 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R Z665 u69 69),Z4932,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1644 96),Z5764,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),(R (R Z6880 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3589,(R (R Z7619 u55 55) u119 119),Z3589,Z3589⟩⟩,⟨⟨Z969,Z5100,Z969,Z969⟩,⟨Z1832,Z6042,Z1832,Z1832⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7034 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4251,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1245 96),Z5303,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2029 u119 119),(R Z6390 u122 122),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3109,(R Z7331 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z403,Z4768,Z403,Z403⟩,⟨(R Z1515 u89 89),Z5614,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z6698 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3392,(R Z7487 u122 122),Z3392,Z3392⟩⟩,⟨⟨Z724,Z4985,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5827,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2434 112),(R Z6923 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3642,Z7746,Z3642,Z3642⟩⟩,⟨⟨Z1015,Z5143,Z1015,Z1015⟩,⟨Z1858,Z6096,Z1858,Z1858⟩,⟨(R u118 Z2771 118),(R (R Z7078 u55 55) u119 119),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3880⟩⟩,⟨⟨⟨Z287,Z4391,Z287,Z287⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5348,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2071 112),Z6442,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3155 u117 117),(R (R (R Z7384 u55 55) u75 75) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4839,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5666,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2316 u41 41),(R (R (R Z6775 u55 55) u75 75) u119 119),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3434,Z7531,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5043,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1758,Z5870,Z1758,Z1758⟩,⟨(R u112 Z2478 112),Z6951,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3739,(R (R Z7793 u55 55) u119 119),Z3739,Z3739⟩⟩,⟨⟨Z1038,Z5190,Z1038,Z1038⟩,⟨Z1893,(R (R Z6156 u55 55) u119 119),Z1893,Z1893⟩,⟨(R u118 Z2882 118),Z7106,(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5198,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6234 u75 75),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2958,Z7136,Z2958,Z2958⟩⟩,⟨⟨Z292,Z4423,Z292,Z292⟩,⟨(R u25 Z1373 25),Z5359,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u105 Z2110 105),Z6535,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3182 u54 54),(R (R Z7395 u75 75) u122 122),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z590,Z4860,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5692,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2332 105),(R (R Z6789 u55 55) u119 119),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3445,Z7540,Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5048,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1763 u97 97),Z5930,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2483 112),Z6961,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3761,(R (R (R Z7812 u55 55) u119 119) u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1134 118),Z5247,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1957,(R Z6290 u75 75),Z1957,Z1957⟩,⟨Z3030,(R Z7170 u122 122),Z3030,Z3030⟩⟩,⟨⟨(R Z322 u3 3),Z4575,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1420 32),Z5410,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2150,Z6580,Z2150,Z2150⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7420 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z639 u9 9),Z4915,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1606 96),Z5726,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R (R Z6844 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3510,(R Z7594 u122 122),Z3510,Z3510⟩⟩,⟨⟨(R Z932 u81 81),Z5069,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1812 u97 97),Z6006,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2604 113),Z7007,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3829⟩⟩,⟨⟨⟨Z185,Z4207,Z185,Z185⟩,⟨(R u32 Z1218 32),Z5267,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z6342,Z2007,Z2007⟩,⟨Z3078,(R Z7312 u75 75),Z3078,Z3078⟩⟩,⟨⟨(R Z352 u69 69),Z4735,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1463,Z5563,Z1463,Z1463⟩,⟨(R u105 Z2226 105),(R (R Z6659 u55 55) u119 119),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3335,(R (R Z7464 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z671,Z4946,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5785,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6888,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3616,(R Z7630 u122 122),Z3616,Z3616⟩⟩,⟨⟨(R Z983 u81 81),Z5117,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1844,Z6062,Z1844,Z1844⟩,⟨Z2671,(R Z7058 u75 75),Z2671,Z2671⟩,Z3866⟩⟩,⟨⟨⟨Z249,Z4279,Z249,Z249⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5312,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2044 48),Z6400,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3120,(R (R Z7359 u75 75) u122 122),Z3120,Z3120⟩⟩,⟨⟨(R u10 Z472 10),Z4778,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1523 32),Z5634,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6722,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3399,Z7495,Z3399,Z3399⟩⟩,⟨⟨Z739,Z4999,Z739,Z739⟩,⟨(R Z1734 u2 2),Z5849,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2457 48),Z6933,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3656,(R (R Z7764 u55 55) u119 119),Z3656,Z3656⟩⟩,⟨⟨Z1021,Z5152,Z1021,Z1021⟩,⟨Z1869,Z6110,Z1869,Z1869⟩,⟨(R u118 Z2778 118),Z7086,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4087,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5211,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,(R Z6244 u75 75),Z1924,Z1924⟩,⟨(R (R Z2968 u50 50) u57 57),Z7143,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4479,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1377,Z5368,Z1377,Z1377⟩,⟨(R u105 Z2116 105),Z6546,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩,⟨⟨(R Z617 u74 74),Z4879,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1577 32),Z5700,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u105 Z2339 105),Z6793,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3460,Z7545,Z3460,Z3460⟩⟩,⟨⟨Z894,Z5056,Z894,Z894⟩,⟨(R (R Z1788 u3 3) u51 51),Z5958,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6967 u55 55) u119 119),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3765,Z7817,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z159,Z4155,Z159,Z159⟩,⟨(R (R Z1172 u21 21) u55 55),Z5253,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u118 Z1962 118),Z6314,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3037,(R Z7294 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z333,Z4615,Z333,Z333⟩,⟨(R u32 Z1431 32),Z5415,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u10 Z2156 10),(R Z6592 u122 122),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3319,Z7447,Z3319,Z3319⟩⟩,⟨⟨Z645,Z4925,Z645,Z645⟩,⟨(R u32 Z1628 32),Z5746,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z6857,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3534,(R (R Z7601 u55 55) u119 119),Z3534,Z3534⟩⟩,⟨⟨Z941,Z5075,Z941,Z941⟩,⟨(R Z1817 u97 97),(R Z6018 u122 122),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2617 113),Z7014,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3842⟩⟩,⟨⟨⟨Z189,Z4223,Z189,Z189⟩,⟨(R u96 Z1232 96),Z5274,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z6366,Z2018,Z2018⟩,⟨(R Z3100 u122 122),(R Z7318 u75 75),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z377,Z4745,Z377,Z377⟩,⟨(R u25 Z1485 25),Z5586,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R Z2240 u75 75),Z6666,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3351,(R Z7476 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z705,Z4969,Z705,Z705⟩,⟨(R u96 Z1653 96),Z5813,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3620,Z7735,Z3620,Z3620⟩⟩,⟨⟨(R Z988 u81 81),Z5132,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z6078,Z1848,Z1848⟩,⟨Z2675,(R (R Z7065 u75 75) u122 122),Z2675,Z2675⟩,Z3873⟩⟩,⟨⟨⟨Z263,Z4299,Z263,Z263⟩,⟨(R u25 Z1316 25),Z5337,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u48 Z2050 48),Z6418,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3130 u57 57),(R (R (R Z7366 u55 55) u75 75) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4787,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1535 32),Z5644,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),Z6730,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3420,Z7500,Z3420,Z3420⟩⟩,⟨⟨Z749,Z5012,Z749,Z749⟩,⟨Z1749,Z5861,Z1749,Z1749⟩,⟨(R u48 Z2471 48),Z6940,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3665,(R Z7773 u122 122),Z3665,Z3665⟩⟩,⟨⟨Z1025,Z5178,Z1025,Z1025⟩,⟨Z1874,Z6130,Z1874,Z1874⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7092 u122 122),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1122 85),Z5224,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1945 u54 54),(R Z6270 u75 75),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z3005,Z7150,Z3005,Z3005⟩⟩,⟨⟨Z300,Z4503,Z300,Z300⟩,⟨(R (R Z1407 u75 75) u89 89),Z5372,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u105 Z2125 105),(R Z6558 u122 122),(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨(R Z3262 u119 119),(R Z7408 u122 122),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z622,Z4903,Z622,Z622⟩,⟨(R u32 Z1582 32),Z5706,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),(R Z6803 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3493,Z7556,Z3493,Z3493⟩⟩,⟨⟨Z920,Z5061,Z920,Z920⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6993,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3773,(R Z7840 u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4171,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1186 85),Z5259,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1969 118),Z6327,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3046,(R Z7301 u75 75),Z3046,Z3046⟩⟩,⟨⟨Z343,Z4671,Z343,Z343⟩,⟨(R u96 Z1445 96),Z5505,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,(R (R Z6614 u55 55) u119 119),Z2189,Z2189⟩,⟨Z3323,Z7452,Z3323,Z3323⟩⟩,⟨⟨Z657,Z4929,Z657,Z657⟩,⟨(R u32 Z1636 32),Z5751,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),(R (R Z6870 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3559,(R (R Z7608 u55 55) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5086,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨Z2646,(R (R (R Z7031 u55 55) u119 119) u122 122),Z2646,Z2646⟩,Z3854⟩⟩,⟨⟨⟨Z193,Z4239,Z193,Z193⟩,⟨(R u96 Z1241 96),Z5289,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2026 u119 119),Z6380,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3105,(R Z7324 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z385,Z4757,Z385,Z385⟩,⟨(R u85 Z1506 85),Z5601,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2253 48),(R (R (R Z6692 u55 55) u119 119) u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,(R (R Z7484 u55 55) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R Z720 u74 74),Z4981,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1657 96),Z5824,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R Z6918 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3637,Z7742,Z3637,Z3637⟩⟩,⟨⟨Z999,Z5138,Z999,Z999⟩,⟨Z1854,(R Z6090 u122 122),Z1854,Z1854⟩,⟨Z2679,Z7073,Z2679,Z2679⟩,Z3877⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4375,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5344,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2065 112),(R (R Z6436 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3147,(R (R Z7374 u75 75) u122 122),Z3147,Z3147⟩⟩,⟨⟨Z522,Z4818,Z522,Z522⟩,⟨(R u96 Z1549 96),Z5652,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R (R Z6744 u55 55) u119 119),Z2295,Z2295⟩,⟨Z3428,(R (R Z7527 u55 55) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z774,Z5023,Z774,Z774⟩,⟨Z1754,Z5867,Z1754,Z1754⟩,⟨(R u112 Z2475 112),Z6946,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3675,(R Z7784 u122 122),Z3675,Z3675⟩⟩,⟨⟨Z1031,Z5186,Z1031,Z1031⟩,⟨Z1885,Z6146,Z1885,Z1885⟩,⟨(R (R Z2864 u54 54) u55 55),Z7099,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5237,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u118 Z1953 118),(R (R Z6282 u75 75) u122 122),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7162,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z309,Z4543,Z309,Z309⟩,⟨(R Z1411 u75 75),Z5391,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u105 (R Z2133 u97 97) 105),Z6566,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7414,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z632,Z4909,Z632,Z632⟩,⟨(R u96 Z1602 96),Z5714,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),(R Z6815 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3500,Z7588,Z3500,Z3500⟩⟩,⟨⟨Z924,Z5065,Z924,Z924⟩,⟨Z1801,Z5992,Z1801,Z1801⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7000,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3823⟩⟩,⟨⟨⟨Z174,Z4187,Z174,Z174⟩,⟨(R u32 Z1209 32),Z5263,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1978,(R (R Z6335 u55 55) u119 119),Z1978,Z1978⟩,⟨Z3050,(R Z7306 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R Z347 u69 69),Z4691,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1452 96),Z5543,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2211 u41 41),Z6622,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3327,(R Z7458 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z666 u69 69),Z4937,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1645 96),Z5765,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R Z6881 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3596,(R Z7620 u122 122),Z3596,Z3596⟩⟩,⟨⟨Z971,Z5105,Z971,Z971⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨Z2661,(R Z7035 u122 122),Z2661,Z2661⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4259,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1247 96),Z5304,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R Z6392 u122 122),Z2030,Z2030⟩,⟨Z3113,(R Z7353 u75 75),Z3113,Z3113⟩⟩,⟨⟨Z404,Z4771,Z404,Z404⟩,⟨Z1519,Z5624,Z1519,Z1519⟩,⟨(R u48 Z2261 48),(R (R Z6700 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3393,Z7488,Z3393,Z3393⟩⟩,⟨⟨Z735,Z4992,Z735,Z735⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5832,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2435 112),(R Z6926 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3644,(R (R Z7755 u55 55) u119 119),Z3644,Z3644⟩⟩,⟨⟨Z1016,Z5144,Z1016,Z1016⟩,⟨Z1859,Z6098,Z1859,Z1859⟩,⟨(R u118 Z2774 118),(R Z7079 u122 122),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3881⟩⟩,⟨⟨⟨Z288,Z4399,Z288,Z288⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5350,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2073 112),Z6444,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3156 u117 117),(R (R Z7385 u75 75) u122 122),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4843,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z5668,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2326 105),Z6780,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3436,Z7533,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5044,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),Z5871,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2479 112),Z6953,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3756,(R Z7794 u122 122),Z3756,Z3756⟩⟩,⟨⟨Z1039,Z5192,Z1039,Z1039⟩,⟨Z1894,(R Z6158 u122 122),Z1894,Z1894⟩,⟨(R Z2891 u119 119),Z7128,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4075,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5200,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6238 u75 75),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2959,Z7137,Z2959,Z2959⟩⟩,⟨⟨Z293,Z4443,Z293,Z293⟩,⟨(R u25 Z1374 25),Z5360,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u105 Z2112 105),Z6536,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨(R Z3184 u54 54),(R (R Z7396 u75 75) u122 122),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4861,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1574 32),Z5694,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2333 105),(R Z6790 u122 122),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3446,(R (R Z7542 u55 55) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5052,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5951,Z1765,Z1765⟩,⟨(R u112 Z2484 112),Z6962,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3762,(R (R Z7813 u55 55) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4143,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u118 Z1137 118),Z5248,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1958 118),Z6294,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3031,(R Z7171 u122 122),Z3031,Z3031⟩⟩,⟨⟨(R Z323 u3 3),Z4579,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1425 32),Z5411,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2153,(R (R Z6586 u55 55) u119 119),Z2153,Z2153⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7421,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z640 u9 9),Z4916,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1607 96),Z5743,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z6848,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3515,Z7595,Z3515,Z3515⟩⟩,⟨⟨(R Z933 u81 81),Z5070,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1813 u97 97),Z6008,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2605 113),Z7010,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3830⟩⟩,⟨⟨⟨Z186,Z4211,Z186,Z186⟩,⟨(R u32 Z1219 32),Z5269,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,Z6344,Z2010,Z2010⟩,⟨Z3086,(R Z7314 u75 75),Z3086,Z3086⟩⟩,⟨⟨Z353,Z4738,Z353,Z353⟩,⟨Z1466,Z5565,Z1466,Z1466⟩,⟨(R u105 Z2227 105),(R (R Z6660 u55 55) u119 119),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3337,(R Z7465 u122 122),Z3337,Z3337⟩⟩,⟨⟨(R u10 Z676 10),Z4947,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1650 96),Z5786,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6892,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3617,(R Z7631 u122 122),Z3617,Z3617⟩⟩,⟨⟨(R Z984 u81 81),Z5120,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z6064,Z1845,Z1845⟩,⟨Z2672,(R Z7060 u75 75),Z2672,Z2672⟩,Z3868⟩⟩,⟨⟨⟨Z256,Z4283,Z256,Z256⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5330,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2045 48),Z6410,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R Z7360 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u10 Z475 10),Z4779,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1532 32),Z5635,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),(R (R Z6727 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3412,(R (R Z7497 u55 55) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z741,Z5001,Z741,Z741⟩,⟨(R (R Z1735 u2 2) u50 50),Z5852,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2458 48),Z6936,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3658,(R (R Z7765 u55 55) u119 119),Z3658,Z3658⟩⟩,⟨⟨Z1022,Z5160,Z1022,Z1022⟩,⟨Z1870,Z6114,Z1870,Z1870⟩,⟨(R u118 Z2779 118),Z7087,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4091,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨Z1925,(R Z6254 u75 75),Z1925,Z1925⟩,⟨(R (R Z2970 u50 50) u57 57),Z7146,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4483,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1380,Z5369,Z1380,Z1380⟩,⟨(R u105 Z2119 105),Z6548,(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨(R Z3235 u55 55),Z7403,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z618,Z4880,Z618,Z618⟩,⟨(R u32 Z1578 32),Z5702,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2340 105),Z6796,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3465,(R (R Z7553 u55 55) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5057,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5960,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2506 113),(R Z6968 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3767,(R (R (R Z7837 u55 55) u119 119) u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z160,Z4159,Z160,Z160⟩,⟨(R u85 Z1175 85),Z5255,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1963,Z6318,Z1963,Z1963⟩,⟨Z3042,(R Z7297 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z334,Z4619,Z334,Z334⟩,⟨(R u32 Z1432 32),Z5416,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2164 105),Z6594,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3320,(R (R Z7449 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨Z650,Z4926,Z650,Z650⟩,⟨(R u32 Z1629 32),Z5747,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R (R Z6859 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3536,(R Z7602 u122 122),Z3536,Z3536⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5077,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,(R Z6020 u122 122),Z1818,Z1818⟩,⟨(R Z2626 u119 119),(R (R Z7023 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3847⟩⟩,⟨⟨⟨Z190,Z4227,Z190,Z190⟩,⟨(R u96 Z1235 96),Z5280,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6370,Z2021,Z2021⟩,⟨(R Z3101 u122 122),(R Z7319 u75 75),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z378,Z4751,Z378,Z378⟩,⟨(R Z1490 u21 21),Z5590,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2242,Z6670,Z2242,Z2242⟩,⟨Z3352,Z7477,Z3352,Z3352⟩⟩,⟨⟨Z706,Z4970,Z706,Z706⟩,⟨(R u96 Z1654 96),Z5815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R Z6898 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3632,(R (R Z7737 u55 55) u119 119),Z3632,Z3632⟩⟩,⟨⟨Z989,Z5133,Z989,Z989⟩,⟨Z1850,Z6080,Z1850,Z1850⟩,⟨Z2676,(R Z7067 u75 75),Z2676,Z2676⟩,Z3874⟩⟩,⟨⟨⟨Z267,Z4303,Z267,Z267⟩,⟨(R u25 (R u10 Z1317 10) 25),Z5340,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,⟨(R u112 Z2058 112),Z6426,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3132,(R (R Z7367 u75 75) u122 122),Z3132,Z3132⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4791,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1546 96),Z5648,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),Z6734,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3424,Z7522,Z3424,Z3424⟩⟩,⟨⟨(R Z771 u75 75),Z5014,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨(R u112 Z2472 112),(R (R Z6942 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3668,Z7774,Z3668,Z3668⟩⟩,⟨⟨Z1027,Z5183,Z1027,Z1027⟩,⟨Z1875,Z6132,Z1875,Z1875⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7093,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5225,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R Z1948 u54 54),(R Z6272 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3006,(R (R Z7159 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z302,Z4511,Z302,Z302⟩,⟨(R Z1408 u89 89),Z5374,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2128 105),(R Z6560 u122 122),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3264,Z7409,Z3264,Z3264⟩⟩,⟨⟨Z626,Z4904,Z626,Z626⟩,⟨(R u96 Z1599 96),Z5707,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),Z6808,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3495,(R (R (R Z7561 u55 55) u119 119) u122 122),Z3495,Z3495⟩⟩,⟨⟨Z921,Z5062,Z921,Z921⟩,⟨Z1798,Z5978,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6995,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3774,(R (R (R Z7849 u55 55) u119 119) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4175,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1188 85),Z5260,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u118 Z1970 118),Z6328,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3047,(R (R (R Z7303 u55 55) u75 75) u119 119),Z3047,Z3047⟩⟩,⟨⟨Z344,Z4675,Z344,Z344⟩,⟨(R u96 Z1446 96),Z5508,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,(R (R Z6616 u55 55) u119 119),Z2206,Z2206⟩,⟨Z3324,Z7453,Z3324,Z3324⟩⟩,⟨⟨Z660,Z4930,Z660,Z660⟩,⟨(R u32 Z1642 32),Z5752,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),(R Z6871 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3560,(R Z7609 u122 122),Z3560,Z3560⟩⟩,⟨⟨Z967,Z5091,Z967,Z967⟩,⟨Z1828,Z6032,Z1828,Z1828⟩,⟨Z2647,(R (R Z7032 u55 55) u119 119),Z2647,Z2647⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4243,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1242 96),Z5291,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2027 u119 119),(R (R Z6386 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3107,(R (R (R Z7328 u55 55) u75 75) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z391,Z4758,Z391,Z391⟩,⟨(R u85 Z1507 85),Z5603,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2254 48),(R (R Z6694 u55 55) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3384,(R (R Z7485 u55 55) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z721,Z4983,Z721,Z721⟩,⟨(R u96 Z1658 96),Z5825,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R Z6919 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3639,(R (R Z7744 u55 55) u119 119),Z3639,Z3639⟩⟩,⟨⟨Z1005,Z5139,Z1005,Z1005⟩,⟨Z1856,(R Z6092 u122 122),Z1856,Z1856⟩,⟨Z2680,Z7074,Z2680,Z2680⟩,Z3878⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4383,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5345,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2067 112),(R Z6438 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3152 u117 117),(R Z7375 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z531,Z4826,Z531,Z531⟩,⟨(R u96 Z1556 96),Z5658,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,(R Z6771 u75 75),Z2311,Z2311⟩,⟨Z3432,(R Z7528 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R Z775 u75 75),Z5030,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1755,Z5868,Z1755,Z1755⟩,⟨(R u112 Z2476 112),Z6949,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3716,(R (R (R Z7791 u55 55) u119 119) u122 122),Z3716,Z3716⟩⟩,⟨⟨Z1036,Z5188,Z1036,Z1036⟩,⟨Z1887,Z6148,Z1887,Z1887⟩,⟨(R Z2865 u55 55),(R (R Z7103 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1129 85),Z5239,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1954,(R (R Z6284 u75 75) u122 122),Z1954,Z1954⟩,⟨Z3026,(R (R (R Z7167 u55 55) u119 119) u122 122),Z3026,Z3026⟩⟩,⟨⟨Z310,Z4551,Z310,Z310⟩,⟨(R (R Z1412 u75 75) u89 89),Z5393,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6570,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7415,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z633,Z4910,Z633,Z633⟩,⟨(R u96 Z1603 96),Z5715,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z6839,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3503,Z7589,Z3503,Z3503⟩⟩,⟨⟨Z927,Z5066,Z927,Z927⟩,⟨Z1808,Z5994,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7001,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3826⟩⟩,⟨⟨⟨Z177,Z4191,Z177,Z177⟩,⟨(R u32 Z1210 32),Z5264,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1988,(R (R Z6336 u55 55) u119 119),Z1988,Z1988⟩,⟨Z3051,(R Z7307 u75 75),Z3051,Z3051⟩⟩,⟨⟨(R Z348 u69 69),Z4711,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1456 96),Z5547,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2217 105),Z6624,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3328,Z7459,Z3328,Z3328⟩⟩,⟨⟨(R Z668 u69 69),Z4939,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1646 96),Z5781,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R Z6885 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3613,(R (R (R Z7627 u55 55) u119 119) u122 122),Z3613,Z3613⟩⟩,⟨⟨Z972,Z5110,Z972,Z972⟩,⟨Z1839,Z6048,Z1839,Z1839⟩,⟨Z2664,(R Z7053 u75 75),Z2664,Z2664⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4263,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u25 Z1255 25),Z5305,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2038 48),Z6394,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3114,(R Z7354 u75 75),Z3114,Z3114⟩⟩,⟨⟨Z405,Z4772,Z405,Z405⟩,⟨(R u32 Z1520 32),Z5625,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R Z6706 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3394,Z7491,Z3394,Z3394⟩⟩,⟨⟨Z736,Z4994,Z736,Z736⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R (R Z6929 u75 75) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3649,(R Z7756 u122 122),Z3649,Z3649⟩⟩,⟨⟨Z1017,Z5145,Z1017,Z1017⟩,⟨Z1860,Z6100,Z1860,Z1860⟩,⟨(R u118 Z2775 118),Z7080,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3885⟩⟩,⟨⟨⟨Z289,Z4407,Z289,Z289⟩,⟨(R (R Z1359 u74 74) u122 122),Z5353,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2074 112),Z6446,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3157 u117 117),(R (R (R (R Z7392 u55 55) u75 75) u119 119) u122 122),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4846,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z5669,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2327 105),Z6784,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3437,(R (R Z7535 u55 55) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5045,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1760 u97 97),Z5872,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z6955 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3758,(R Z7795 u122 122),Z3758,Z3758⟩⟩,⟨⟨Z1040,Z5195,Z1040,Z1040⟩,⟨Z1896,(R Z6160 u122 122),Z1896,Z1896⟩,⟨(R u113 Z2930 113),Z7129,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31119 ok31119)
