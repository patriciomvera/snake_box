import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s22407 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783718705078321192) (lf 90117) (lf 90117)) (node (lf 65424633258007) (lf 1157555959674814538) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901657) (lf 134148203528228) (lf 8120901657) (lf 8120901657)) (lf 2105473)) (node (node (lf 936836693155233928) (lf 1117002669690388552) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8523341883) (lf 74770146443272) (lf 8523341883) (lf 8523341883)) (node (lf 2089183) (lf 945864778902454322) (lf 2089183) (lf 2089183)) (lf 3326247)) (node (node (lf 12819095703) (lf 9150548925446248644652) (lf 12819095703) (lf 12819095703)) (node (lf 15638077641) (lf 137447141064716) (lf 15638077641) (lf 15638077641)) (lf 62129856946281) (lf 3440993)) (node (node (lf 15839232173) (lf 1157552657113350158) (lf 15839232173) (lf 15839232173)) (node (lf 50033618231379) (lf 8707773007988211138574) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955258445950943320) (lf 734170311808974864))) (node (node (node (lf 92919001391241) (lf 918828892922937388) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825639465) (lf 1157560360137310318) (lf 3825639465) (lf 3825639465)) (node (lf 12765570287955625001034) (lf 1107994367903711268) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3285391)) (node (node (lf 47832447000599) (lf 1135024764781297750) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 9224263824355973709832) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 1108013059601662002) (lf 2105553) (lf 2105553)) (lf 3424565)) (node (node (lf 29140078338053) (lf 9150666024534118629430) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928820162635) (lf 1098989367538040844) (lf 59928820162635) (lf 59928820162635)) (lf 9445818463007429755056) (lf 3342697)) (node (node (lf 1450033) (lf 141301337702436) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 82466727821334) (lf 14832804051) (lf 14832804051)) (lf 69827377979483) (lf 963859940119330832))) (node (node (node (lf 13624270987) (lf 1080959575597277230) (lf 13624270987) (lf 13624270987)) (node (lf 9150418326558640242840) (lf 1107960283042775048) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9224371956933029675210) (lf 1099008059235991588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 10268893321) (lf 9372080975723843518480) (lf 10268893321) (lf 10268893321)) (node (lf 1515681) (lf 891790796242665484) (lf 1515681) (lf 1515681)) (node (lf 132506789159081) (lf 9076861042636729712710) (lf 132506789159081) (lf 132506789159081)) (lf 3211591)) (node (node (lf 57727112241161) (lf 9150666042126304673878) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040681671) (lf 78068681310222) (lf 16040681671) (lf 16040681671)) (lf 1675407238955171892) (lf 3178869)) (node (node (lf 11879686289) (lf 141300800765990) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907539) (lf 1107967979624382486) (lf 65427317907539) (lf 65427317907539)) (lf 2072701) (lf 954852741401444376))) (node (node (node (lf 11745239183) (lf 981884785264377910) (lf 11745239183) (lf 11745239183)) (node (lf 4094009373) (lf 675614714251886600) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1071965570347876390) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 119859250954378) (lf 9150404808059149271080) (lf 119859250954378) (lf 119859250954378)) (node (lf 179226167271490) (lf 115454224138252) (lf 179226167271490) (lf 179226167271490)) (node (lf 139104127393965) (lf 9224435001823744327762) (lf 139104127393965) (lf 139104127393965)) (lf 3277139)) (node (node (lf 163831125229612) (lf 1157554855733985288) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436448841) (lf 1071934784022036494) (lf 5436448841) (lf 5436448841)) (lf 1684415537923153974) (lf 3375485)) (node (node (lf 64324987412517) (lf 141302814277682) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976631447) (lf 8560235088593331830806) (lf 122609976631447) (lf 122609976631447)) (lf 69827243729007) (lf 1144003926019784732)))) (node (node (node (node (lf 1335435) (lf 900812295390167080) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855638) (lf 1157559258746617938) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 111055640870948) (lf 14564384921) (lf 14564384921)) (lf 1056881)) (node (node (lf 12147990681) (lf 1080976068271767619) (lf 12147990681) (lf 12147990681)) (node (lf 4228243487) (lf 1062924286098194440) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 1107994367903711282) (lf 778329) (lf 778329)) (lf 3195179)) (node (node (lf 8191210140627843072142) (lf 9372080991117006307372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15638012041) (lf 127550328553484) (lf 15638012041) (lf 15638012041)) (lf 111225898279994892218925104) (lf 3539297)) (node (node (lf 3288719375) (lf 141297310908438) (lf 3288719375) (lf 3288719375)) (node (lf 119861130461395) (lf 8781596013080202592270) (lf 119861130461395) (lf 119861130461395)) (lf 136905775554793) (lf 756694357259911184))) (node (node (node (lf 92369178460297) (lf 1080958479508570156) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639529) (lf 1157562559563251828) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 1062960569982205988) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 100615985504407) (lf 1144034163059310682) (lf 100615985504407) (lf 100615985504407)) (node (lf 499769) (lf 8560235080896750436360) (lf 499769) (lf 499769)) (node (lf 1982626) (lf 7748542346939895201862) (lf 1982626) (lf 1982626)) (lf 3391803)) (node (node (lf 1315079681447600132) (lf 9372026955618059157562) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14832738507) (lf 1071972167417741324) (lf 14832738507) (lf 14832738507)) (lf 16846348531) (lf 3211631)) (node (node (lf 7583703087) (lf 141302814277668) (lf 7583703087) (lf 7583703087)) (node (lf 16443449557) (lf 1062931982679572502) (lf 16443449557) (lf 16443449557)) (lf 1702428837122097210) (lf 1116982327450206224))) (node (node (node (lf 42334217707533) (lf 837768497676632116) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873651) (lf 639585916427550728) (lf 8254873651) (lf 8254873651)) (node (lf 8389369947) (lf 1108019656671526948) (lf 8389369947) (lf 8389369947)) (lf 3244303)) (node (node (lf 14563877001) (lf 9371765728147973521432) (lf 14563877001) (lf 14563877001)) (node (lf 9445588753034933305504) (lf 1062927584632881164) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 131957033337000) (lf 8560235117180634153034) (lf 131957033337000) (lf 131957033337000)) (lf 3375433)) (node (node (lf 89464347826477860678582280) (lf 9372081028500401651824) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16040681615) (lf 1044913185855143950) (lf 16040681615) (lf 16040681615)) (lf 136905641074869) (lf 3277175)) (node (node (lf 16174686353) (lf 141302814277670) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907527) (lf 945838390623223830) (lf 65427317907527) (lf 65427317907527)) (lf 114852675792889672121417788) (lf 1116982327987077144))) (node (node (node (lf 9346855575561) (lf 1144014371850010678) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 9002686722688942260232) (lf 12685107373) (lf 12685107373)) (node (lf 6376087639) (lf 1071972167417741350) (lf 6376087639) (lf 6376087639)) (lf 3408159)) (node (node (lf 10478164998020239958028) (lf 8855401018067335692328) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 44535120453641) (lf 134148203511820) (lf 44535120453641) (lf 44535120453641)) (node (lf 138554371571884) (lf 9224480037820018114642) (lf 138554371571884) (lf 138554371571884)) (lf 3391829)) (node (node (lf 1417261) (lf 10804822028) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 891790796242960398) (lf 7583965201) (lf 7583965201)) (lf 136905775308983) (lf 3506557)) (node (node (lf 11363716799950966136868) (lf 135247849472033) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116066455) (lf 9076861016248450646038) (lf 135804116066455) (lf 135804116066455)) (lf 140204578889967) (lf 810737553727979550)))) (node (node (node (node (lf 2483134469) (lf 1080956277062393896) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974287310998) (lf 1157559260223012968) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885001) (lf 130849266090020) (lf 16711885001) (lf 16711885001)) (lf 2105585)) (node (node (lf 12080873624) (lf 963886879429279828) (lf 12080873624) (lf 12080873624)) (node (lf 12819325103) (lf 909801896485994504) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1071967769371164722) (lf 1827033) (lf 1827033)) (lf 3326251)) (node (node (lf 270353) (lf 9372080995515052818484) (lf 270353) (lf 270353)) (node (lf 12175256454401242972170) (lf 945864778902454284) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 132507192074417) (lf 3260771)) (node (node (lf 7449600047) (lf 1107967979624341526) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8781695092272004923406) (lf 1744981) (lf 1744981)) (lf 136905641238745) (lf 783715955024183312))) (node (node (node (lf 1138699) (lf 1135001672419401772) (lf 1138699) (lf 1138699)) (node (lf 12416639129) (lf 74769340923912) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 1062964968028782628) (lf 138003676356819) (lf 138003676356819)) (lf 3514795)) (node (node (lf 100066162573463) (lf 1135039055815114819) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564857) (lf 9076842994153359736840) (lf 1564857) (lf 1564857)) (node (lf 62129453998121) (lf 9002920943954426413126) (lf 62129453998121) (lf 62129453998121)) (lf 3350935)) (node (node (lf 161631833489447) (lf 9150548940839411433544) (lf 161631833489447) (lf 161631833489447)) (node (lf 1062970472298815690) (lf 1108015258624950284) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2007157) (lf 3309935)) (node (node (lf 3288670225) (lf 141303619682340) (lf 3288670225) (lf 3288670225)) (node (lf 1810645) (lf 82466727837718) (lf 1810645) (lf 1810645)) (lf 140204713140411) (lf 734173610880778264))) (node (node (node (lf 81000834017446539126980612) (lf 1116991674574110772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 137451705696443) (lf 8559928836122088685576) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820701) (lf 127550328553510) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 12550660253) (lf 9372026939125384740892) (lf 12550660253) (lf 12550660253)) (node (lf 14295867593) (lf 1125977980355592204) (lf 14295867593) (lf 14295867593)) (node (lf 68727060930605) (lf 9076743951245441122378) (lf 68727060930605) (lf 68727060930605)) (lf 3490121)) (node (node (lf 127555698294953) (lf 639585916092006408) (lf 127555698294953) (lf 127555698294953)) (node (lf 16040845455) (lf 1107963581577854990) (lf 16040845455) (lf 16040845455)) (lf 1135041812513849524) (lf 3449251)) (node (node (lf 168228903354419) (lf 141303082745894) (lf 168228903354419) (lf 168228903354419)) (node (lf 103367511432038939215052822) (lf 1107967979624480790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067245757) (lf 774708756574732316))) (node (node (node (lf 44531361898505) (lf 1116994973108994106) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058205) (lf 74770146426888) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1108013059601661990) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 34636696838159) (lf 9372080988917983051816) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485877768) (lf 108856349081612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 201218144985134) (lf 3424599)) (node (node (lf 3020201997) (lf 141303619682316) (lf 3020201997) (lf 3020201997)) (node (lf 1712273) (lf 1071934784022134798) (lf 1712273) (lf 1712273)) (lf 1117028513516011702) (lf 3408255)) (node (node (lf 1499191) (lf 1157540566243360838) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9224480004834669281302) (lf 1777753) (lf 1777753)) (lf 140204578824383) (lf 954852741804097566)))) (node (node (node (node (lf 40133852274697) (lf 783720904101576748) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655861) (lf 1157559260491448428) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 909835981346619428) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 116560313417880) (lf 1144030864524427348) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819292319) (lf 1107960283043086344) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 1062964968028782642) (lf 1810641) (lf 1810641)) (lf 3277107)) (node (node (lf 1319057) (lf 9371846809433940754486) (lf 1319057) (lf 1319057)) (node (lf 14698520779) (lf 1098987168514752524) (lf 14698520779) (lf 14698520779)) (lf 9445818464107210014928) (lf 3211625)) (node (node (lf 130854635831471) (lf 17247289380) (lf 130854635831471) (lf 130854635831471)) (node (lf 14564368595) (lf 9076861011850404134926) (lf 14564368595) (lf 14564368595)) (lf 9445854497302812229816) (lf 900809545336029200))) (node (node (node (lf 122891) (lf 837765199141748782) (lf 122891) (lf 122891)) (node (lf 16711622837) (lf 945830694041518088) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 1062977062656868388) (lf 138003407855819) (lf 138003407855819)) (lf 3227913)) (node (node (lf 1253401) (lf 1144052854756982908) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 675618010907656204) (lf 1548465) (lf 1548465)) (node (lf 1621357445551554600) (lf 8707809067571555745862) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473729)) (node (node (lf 31338833174565) (lf 9372026965513663807564) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040730823) (lf 8781325797102559870990) (lf 16040730823) (lf 16040730823)) (lf 68727329169461) (lf 3441009)) (node (node (lf 11879702697) (lf 137449758998564) (lf 11879702697) (lf 11879702697)) (node (lf 65426915254355) (lf 1044917583901671446) (lf 65426915254355) (lf 65426915254355)) (lf 1144052860663513274) (lf 810737553325326360))) (node (node (node (lf 1215988393138315274) (lf 900819991971561526) (lf 1215988393138315274) (lf 1215988393138315274)) (node (lf 4094124061) (lf 9076437670186895654920) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 135247849472038) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 14698373277) (lf 9372026940224896368670) (lf 14698373277) (lf 14698373277)) (node (lf 1736908) (lf 2550431756) (lf 1736908) (lf 1736908)) (node (lf 1639371844329504812) (lf 9224416983027188301898) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3260747)) (node (node (lf 3959808045) (lf 141296371384328) (lf 3959808045) (lf 3959808045)) (node (lf 1071978771065159822) (lf 909805195020779534) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 69827109511223) (lf 3187075)) (node (node (lf 31339638579237) (lf 135247849373729) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 9002902903167637831702) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513900345000124) (lf 918823944650850332))) (node (node (node (lf 114908697059465) (lf 1144016568389754938) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091037) (lf 1062924286098178056) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 1099009158747635750) (lf 17114587355) (lf 17114587355)) (lf 3211559)) (node (node (lf 10551960982613844549654) (lf 9297969755648862617644) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 13490512009) (lf 129749620146188) (lf 13490512009) (lf 13490512009)) (lf 16175194287) (lf 3539291)) (node (node (lf 12617908397) (lf 88520215789582) (lf 12617908397) (lf 12617908397)) (node (lf 16174948553) (lf 8707754993589701623822) (lf 16174948553) (lf 16174948553)) (lf 66528440393833) (lf 94568939282476)) (node (node (lf 34638307680295) (lf 945866977925742625) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 115454224154660) (lf 5973385289) (lf 5973385289)) (lf 9445881521099734106334) (lf 1116982328389730334))))) (node (node (node (node (node (lf 548869) (lf 810740302842593320) (lf 548869) (lf 548869)) (node (lf 65425170161703) (lf 1157552661676752978) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 135247849373732) (lf 14564384981) (lf 14564384981)) (lf 1056895)) (node (node (lf 936845490254913678) (lf 1135017065582231619) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309039) (lf 891787497707978760) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 1044943972181000242) (lf 1826975) (lf 1826975)) (lf 3424553)) (node (node (lf 14966579351) (lf 9371909854331165917228) (lf 14966579351) (lf 14966579351)) (node (lf 14027399305) (lf 108856349179916) (lf 14027399305) (lf 14027399305)) (lf 111225898279995991999184944) (lf 3473761)) (node (node (lf 129754989985965) (lf 1157560353694859278) (lf 129754989985965) (lf 129754989985965)) (node (lf 1522263958689046594) (lf 9002920913168100835342) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 113643749955258445950812216) (lf 734172510832263184))) (node (node (node (lf 110511187435657) (lf 918828887084392492) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639449) (lf 1157562559160598638) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844770185298) (lf 1126008766681628708) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3293443)) (node (node (lf 47832447049751) (lf 1144031964036055126) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371806279240076607646) (lf 7748542312855034740744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9445732885817342951584) (lf 1108016358136594482) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424567)) (node (node (lf 1315079681447624741) (lf 9372026953419035902006) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59929625469003) (lf 1107996566926999564) (lf 59929625469003) (lf 59929625469003)) (lf 16577896691) (lf 3178861)) (node (node (lf 3288719405) (lf 127550328438817) (lf 3288719405) (lf 3288719405)) (node (lf 16443416787) (lf 891795194289356822) (lf 16443416787) (lf 16443416787)) (lf 69827377979451) (lf 963849490866397200))) (node (node (node (lf 1663115) (lf 1116988376039227438) (lf 1663115) (lf 1663115)) (node (lf 1531963) (lf 1125974681820692488) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1108015258624950308) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 14563877015) (lf 6641539518842936737816) (lf 14563877015) (lf 14563877015)) (node (lf 2105529) (lf 909805195020582924) (lf 2105529) (lf 2105529)) (node (lf 136904835670185) (lf 9224434995226674561094) (lf 136904835670185) (lf 136904835670185)) (lf 3260743)) (node (node (lf 57728185999397) (lf 9372026971011221946454) (lf 57728185999397) (lf 57728185999397)) (node (lf 13624729743) (lf 891790796242845710) (lf 13624729743) (lf 13624729743)) (lf 139104933028083) (lf 3277173)) (node (node (lf 16174686381) (lf 127550328455201) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 1125982378402299926) (lf 65426781003847) (lf 65426781003847)) (lf 68727732084845) (lf 963859940656201752))) (node (node (node (lf 11745353871) (lf 1080963977066709046) (lf 11745353871) (lf 11745353871)) (node (lf 8389107757) (lf 7305586267904576503816) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1098987168514752550) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 119859250970762) (lf 9371765736944066543656) (lf 119859250970762) (lf 119859250970762)) (node (lf 14430052551) (lf 127550328438796) (lf 14430052551) (lf 14430052551)) (node (lf 138554573168844) (lf 9003083080138081812562) (lf 138554573168844) (lf 138554573168844)) (lf 3293523)) (node (node (lf 163830319906826) (lf 1157559253780561928) (lf 163830319906826) (lf 163830319906826)) (node (lf 7583965261) (lf 1098956382188912654) (lf 7583965261) (lf 7583965261)) (lf 1684412239320891446) (lf 3391869)) (node (node (lf 64325255864357) (lf 141303082745906) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 8781596017478249103382) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711704186634616894) (lf 756694358199435294)))) (node (node (node (node (lf 1327242) (lf 918826693899681832) (lf 1327242) (lf 1327242)) (node (lf 135802505322647) (lf 1157560358258262098) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368585) (lf 115454224252964) (lf 14564368585) (lf 14564368585)) (lf 2105599)) (node (node (lf 14295474329) (lf 1135019267223158860) (lf 14295474329) (lf 14295474329)) (node (lf 8523341871) (lf 1071931485487153160) (lf 8523341871) (lf 8523341871)) (node (lf 761889) (lf 945866977925742642) (lf 761889) (lf 761889)) (lf 3244331)) (node (node (lf 270367) (lf 7896026217641687826484) (lf 270367) (lf 270367)) (node (lf 128107668906121) (lf 129749620244492) (lf 128107668906121) (lf 128107668906121)) (lf 132507192107241) (lf 3162467)) (node (node (lf 4228243495) (lf 1157552657650221078) (lf 4228243495) (lf 4228243495)) (node (lf 133055269994707) (lf 9002956941965119864846) (lf 133055269994707) (lf 133055269994707)) (lf 136905775554777) (lf 756683906732064784))) (node (node (node (lf 109961364504713) (lf 1080958476085649452) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639513) (lf 1157562559697469558) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 1071967769371164708) (lf 14832853203) (lf 14832853203)) (lf 3416479)) (node (node (lf 118208171548823) (lf 1117024659922944112) (lf 118208171548823) (lf 118208171548823)) (node (lf 466993) (lf 8781596009781667708936) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 8560199086184591867974) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 30239724216359) (lf 8855355999663247949896) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480331) (lf 1126015363751493644) (lf 15906480331) (lf 15906480331)) (lf 16577880275) (lf 3244399)) (node (node (lf 3288703017) (lf 141303082745892) (lf 3288703017) (lf 3288703017)) (node (lf 1777877) (lf 1071939182068531222) (lf 1777877) (lf 1777877)) (lf 1702429936633724986) (lf 1134996725959720976))) (node (node (node (lf 42334217674757) (lf 900818892459933748) (lf 42334217674757) (lf 42334217674757)) (node (lf 11585104751533025091634) (lf 639585917232857096) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869853) (lf 1126035154961088548) (lf 6241869853) (lf 6241869853)) (lf 3293455)) (node (node (lf 14564139161) (lf 9372026936926361485336) (lf 14564139161) (lf 14564139161)) (node (lf 581699) (lf 1071934784021839884) (lf 581699) (lf 581699)) (node (lf 136355079848104) (lf 8707809069770579001418) (lf 136355079848104) (lf 136355079848104)) (lf 3408201)) (node (node (lf 89464347826477860678565896) (lf 9372081032898448162936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16040845511) (lf 1062927584633061390) (lf 16040845511) (lf 16040845511)) (lf 1135043461982863572) (lf 3375481)) (node (node (lf 8855234388183685070992) (lf 129749620146209) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65427317907479) (lf 1062931982679687190) (lf 65427317907479) (lf 65427317907479)) (lf 114852675792886373586534460) (lf 1144003925751349272))) (node (node (node (lf 26939175854093) (lf 900822190994817082) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107357) (lf 9076473698983914684424) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 1108000964973576230) (lf 8523604059) (lf 8523604059)) (lf 3440927)) (node (node (lf 1548445) (lf 9150548923247225389096) (lf 1548445) (lf 1548445)) (node (lf 57729259986953) (lf 135247849357324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399170220) (lf 9003074085033454960744) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3424597)) (node (node (lf 3288703013) (lf 17247272972) (lf 3288703013) (lf 3288703013)) (node (lf 1712333) (lf 909805195020877838) (lf 1712333) (lf 1712333)) (lf 140204310192311) (lf 3539325)) (node (node (lf 16443187381) (lf 141303753916466) (lf 16443187381) (lf 16443187381)) (node (lf 9076798002144061571270) (lf 9003083047152732979222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204578889951) (lf 819744752982736926)))) (node (node (node (node (lf 1122313) (lf 1116985077504344104) (lf 1122313) (lf 1122313)) (node (lf 135252279746710) (lf 1157560359734657128) (lf 135252279746710) (lf 135252279746710)) (node (lf 14564270233) (lf 134148203626532) (lf 14564270233) (lf 14564270233)) (lf 3162371)) (node (node (lf 14228357272) (lf 1080980466318344259) (lf 14228357272) (lf 14228357272)) (node (lf 12819325087) (lf 945830694041829384) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 1107996566926999602) (lf 1827025) (lf 1827025)) (lf 3162419)) (node (node (lf 1319071) (lf 9371783759039157452854) (lf 1319071) (lf 1319071)) (node (lf 1486229663507824650) (lf 1044943972181000204) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 132507057856721) (lf 3309923)) (node (node (lf 7449468943) (lf 1107967980363235350) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262711230546) (lf 9076842997451894620174) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905641107641) (lf 810737552788455440))) (node (node (node (lf 1006739467) (lf 1144008874291871788) (lf 1006739467) (lf 1006739467)) (node (lf 16711622839) (lf 74770146230280) (lf 16711622839) (lf 16711622839)) (node (lf 14967070931) (lf 1071972167417741348) (lf 14967070931) (lf 14967070931)) (lf 3547567)) (node (node (lf 117658348617879) (lf 1144046257687216240) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564849) (lf 9224416946743304585224) (lf 1564849) (lf 1564849)) (node (lf 66527500509225) (lf 9076707920249398837318) (lf 66527500509225) (lf 66527500509225)) (lf 3375425)) (node (node (lf 161631833538599) (lf 9372026963314640552008) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027415751) (lf 1126029657402867724) (lf 14027415751) (lf 14027415751)) (lf 68727597867093) (lf 3342703)) (node (node (lf 7583703081) (lf 135247849357345) (lf 7583703081) (lf 7583703081)) (node (lf 2007253) (lf 891795194289373206) (lf 2007253) (lf 2007253)) (lf 139105067032763) (lf 756694357796782104))) (node (node (node (lf 81000834017453136196747268) (lf 1135006070465912884) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548349) (lf 8707502788712033533960) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 129749620244518) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 14698143901) (lf 9372080982320913285148) (lf 14698143901) (lf 14698143901)) (node (lf 14228750536) (lf 891795194289242124) (lf 14228750536) (lf 14228750536)) (node (lf 62129722466349) (lf 9224317903835385970762) (lf 62129722466349) (lf 62129722466349)) (lf 3539273)) (node (node (lf 127555161366664) (lf 74769341095944) (lf 127555161366664) (lf 127555161366664)) (node (lf 1071978771065159878) (lf 1125977980355772430) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1135043461982617780) (lf 3473785)) (node (node (lf 168229171789875) (lf 130849265991713) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311441748167) (lf 7748524306153106620438) (lf 119311441748167) (lf 119311441748167)) (lf 139104664527069) (lf 774704902311346204))) (node (node (node (lf 44531361882121) (lf 1135009371618508858) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091061) (lf 909801896485879816) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1071986461069115430) (lf 8523603999) (lf 8523603999)) (lf 3178789)) (node (node (lf 52228882882575) (lf 7527082324569524437036) (lf 52228882882575) (lf 52228882882575)) (node (lf 14027399367) (lf 111055640772620) (lf 14027399367) (lf 14027399367)) (lf 201219084509230) (lf 3359067)) (node (node (lf 7315234853) (lf 141303753916428) (lf 7315234853) (lf 7315234853)) (node (lf 14027432137) (lf 1107963581577969678) (lf 14027432137) (lf 14027432137)) (lf 1144050661371592886) (lf 3441023)) (node (node (lf 31339772796967) (lf 1157554859894734918) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 3355754532) (lf 5973401685) (lf 5973401685)) (lf 140204578693311) (lf 963859941058854942)))) (node (node (node (node (lf 40134926016521) (lf 810742501865848876) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655849) (lf 1157560360003092588) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278219) (lf 945864778902454308) (lf 51133398278219) (lf 51133398278219)) (lf 3227907)) (node (node (lf 1237015) (lf 981902377450422358) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 7453376393276635529224) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 1071972167417741362) (lf 2105565) (lf 2105565)) (lf 3309875)) (node (node (lf 29140078370853) (lf 9371864823832450269238) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 1126008766681628684) (lf 13758980235) (lf 13758980235)) (lf 9445818464107210014896) (lf 3228009)) (node (node (lf 130853696299150) (lf 3355738145) (lf 130853696299150) (lf 130853696299150)) (node (lf 134704738771155) (lf 9224434964440348983310) (lf 134704738771155) (lf 134704738771155)) (lf 9445854497302006923448) (lf 918823943845543952))) (node (node (node (lf 5033287691) (lf 900815593925050414) (lf 5033287691) (lf 5033287691)) (node (lf 12416524441) (lf 1044909887320064008) (lf 12416524441) (lf 12416524441)) (node (lf 14698569931) (lf 1071984262045827108) (lf 14698569931) (lf 14698569931)) (lf 3293449)) (node (node (lf 10330573028833030774806) (lf 8043555114444149587984) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548449) (lf 78067741605900) (lf 1548449) (lf 1548449)) (node (lf 1621361843598065704) (lf 8781596043866528170054) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506497)) (node (node (lf 22542605918217) (lf 9372081008709192351820) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382927) (lf 9076473702282449567758) (lf 14027382927) (lf 14027382927)) (lf 1675407239156768852) (lf 3457393)) (node (node (lf 11879702673) (lf 141304022384676) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254343) (lf 1062931982679588886) (lf 65426915254343) (lf 65426915254343)) (lf 1144052860663316666) (lf 819744752580083736))) (node (node (node (lf 1215997189231337482) (lf 918834390481076278) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 8389107771) (lf 9224011622776840503304) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 945864778902454310) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 14698373279) (lf 9372080983420424912926) (lf 14698373279) (lf 14698373279)) (node (lf 1630279) (lf 3355738124) (lf 1630279) (lf 1630279)) (node (lf 1639378441399271468) (lf 9003074068540780544074) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3293515)) (node (node (lf 3154485259) (lf 1157540562082611208) (lf 3154485259) (lf 3154485259)) (node (lf 1071978771065127054) (lf 945833992576614414) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 66528440148023) (lf 3219847)) (node (node (lf 64325255864371) (lf 141303753916454) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415255) (lf 9076689879462610255894) (lf 135804250415255) (lf 135804250415255)) (lf 9445872513899808129212) (lf 918820090991370268))) (node (node (node (lf 114910844559503) (lf 954873077803057219) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564735) (lf 1071931485487136776) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1108019656671526950) (lf 1827031) (lf 1827031)) (lf 3227943)) (node (node (lf 10551960982613844549646) (lf 9371765739143089799212) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128107668906183) (lf 130849265991692) (lf 128107668906183) (lf 128107668906183)) (lf 17114718383) (lf 3318163)) (node (node (lf 129754989985965) (lf 88520215805966) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027399313) (lf 9076689875064563744782) (lf 14027399313) (lf 14027399313)) (lf 66528440295513) (lf 95668450910254)) (node (node (lf 65425170161715) (lf 945866981079924810) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901717) (lf 127550328455204) (lf 8120901717) (lf 8120901717)) (lf 9445881521099733975230) (lf 1134996726899245086))))) (node (node (node (node (node (lf 548875) (lf 819747502097350696) (lf 548875) (lf 548875)) (node (lf 65424633159703) (lf 1157554860700041298) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 137447141064740) (lf 14564384969) (lf 14564384969)) (lf 1056893)) (node (node (lf 7674638256168252850312) (lf 963882481382768716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 945830694041731080) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1062958370958917682) (lf 17114587295) (lf 17114587295)) (lf 3522857)) (node (node (lf 12819095695) (lf 9150666019036560490540) (lf 12819095695) (lf 12819095695)) (node (lf 15638143177) (lf 111055640870924) (lf 15638143177) (lf 15638143177)) (lf 111225898279995991998988336) (lf 3490145)) (node (node (lf 1433647) (lf 1157562552718147598) (lf 1433647) (lf 1433647)) (node (lf 1522266157712302146) (lf 9224281842053018107918) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 113643749955258445145505848) (lf 702640711203520528))) (node (node (node (lf 110512261177481) (lf 963864889196724268) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 1108019657409740916) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844770185290) (lf 945866977925742628) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3318163)) (node (node (lf 1252030385236410391) (lf 1117012565295038554) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 516153) (lf 8707773004689676255240) (lf 516153) (lf 516153)) (node (lf 2900034) (lf 1108019656671526962) (lf 2900034) (lf 2900034)) (lf 3506487)) (node (node (lf 1315075283132653572) (lf 9372062982216054931510) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 59928551710733) (lf 1126010965704917004) (lf 59928551710733) (lf 59928551710733)) (lf 16846332147) (lf 3244397)) (node (node (lf 3288719401) (lf 127554154201124) (lf 3288719401) (lf 3288719401)) (node (lf 1745107) (lf 945838390623109142) (lf 1745107) (lf 1745107)) (lf 68727731871803) (lf 981863889644314640))) (node (node (node (lf 24740957921293) (lf 1144009973803499566) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124083) (lf 5534662808028219293704) (lf 4094124083) (lf 4094124083)) (node (lf 6241869909) (lf 1126029657402867748) (lf 6241869909) (lf 6241869909)) (lf 3162383)) (node (node (lf 119307280507017) (lf 6715425574329711493144) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105521) (lf 945833992576417804) (lf 2105521) (lf 2105521)) (node (lf 136355549880520) (lf 9076870049835984470086) (lf 136355549880520) (lf 136355549880520)) (lf 3293511)) (node (node (lf 57727112224777) (lf 9372026973210245202010) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845515) (lf 909805195020763150) (lf 16040845515) (lf 16040845515)) (lf 139104933028053) (lf 3211639)) (node (node (lf 11879653521) (lf 127554154201126) (lf 11879653521) (lf 11879653521)) (node (lf 47834326425623) (lf 891795194289471510) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658419804) (lf 981874339165716504))) (node (node (node (lf 783713206245908618) (lf 1116992774085738550) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107741) (lf 8559964864919107715080) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1107994367903711270) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 1286173) (lf 7896107275837910876200) (lf 1286173) (lf 1286173)) (node (lf 14362935495) (lf 129749620129804) (lf 14362935495) (lf 14362935495)) (node (lf 138554573168812) (lf 9076870056433054236754) (lf 138554573168812) (lf 138554573168812)) (lf 3342675)) (node (node (lf 163831125213194) (lf 1157562552315494408) (lf 163831125213194) (lf 163831125213194)) (node (lf 7583965257) (lf 1107963581577871374) (lf 7583965257) (lf 7583965257)) (lf 1684415537855774774) (lf 3416479)) (node (node (lf 64325524299813) (lf 141303216980018) (lf 64325524299813) (lf 64325524299813)) (node (lf 118211661586583) (lf 9076743922658138800150) (lf 118211661586583) (lf 118211661586583)) (lf 115457138711704186097745982) (lf 774708756708950046)))) (node (node (node (node (lf 872488965) (lf 963862690173468712) (lf 872488965) (lf 872488965)) (node (lf 104465954168982) (lf 1157562557281550418) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711885013) (lf 127550328553508) (lf 16711885013) (lf 16711885013)) (lf 2105597)) (node (node (lf 14295670937) (lf 1135019264605519939) (lf 14295670937) (lf 14295670937)) (node (lf 8523341855) (lf 1098953083654029320) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 1044946171204288562) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260715)) (node (node (lf 270365) (lf 9371765743541136310324) (lf 270365) (lf 270365)) (node (lf 8560262142083443769480) (lf 135247849472012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192107185) (lf 3195235)) (node (node (lf 3154436111) (lf 1157554856673509398) (lf 3154436111) (lf 3154436111)) (node (lf 133055538430163) (lf 9076743918260092289038) (lf 133055538430163) (lf 133055538430163)) (lf 136905775456473) (lf 774708755769425936))) (node (node (node (lf 109962438246537) (lf 1116987276527599660) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639157) (lf 639585914816921608) (lf 12416639157) (lf 12416639157)) (node (lf 16846135515) (lf 1107996566926999588) (lf 16846135515) (lf 16846135515)) (lf 3449251)) (node (node (lf 118209782161559) (lf 1117024657037197379) (lf 118209782161559) (lf 118209782161559)) (node (lf 96718788214909369626001440) (lf 8781695088973470040072) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642313) (lf 8707773038774536716358) (lf 66528037642313) (lf 66528037642313)) (lf 3506491)) (node (node (lf 1324087980348211239) (lf 9298077857433082495048) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15906513101) (lf 1062977062656868364) (lf 15906513101) (lf 15906513101)) (lf 16846315731) (lf 3260783)) (node (node (lf 3288702993) (lf 130852689133604) (lf 3288702993) (lf 3288702993)) (node (lf 16443449557) (lf 1098960780235407382) (lf 16443449557) (lf 16443449557)) (lf 140204713140467) (lf 1134986279256612880))) (node (node (node (lf 42334217805837) (lf 963869287243235380) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845873339) (lf 7305550239107557474312) (lf 16845873339) (lf 16845873339)) (node (lf 6241820749) (lf 108856349179942) (lf 6241820749) (lf 6241820749)) (lf 3440913)) (node (node (lf 7969822190145161576584) (lf 9372080980121890029592) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 614467) (lf 1098956382188716044) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 8781596046065551425610) (lf 1941613) (lf 1941613)) (lf 3424585)) (node (node (lf 128105521160329) (lf 141302814277665) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966907023) (lf 1071934784022020110) (lf 14966907023) (lf 14966907023)) (lf 1135043461982863540) (lf 3408249)) (node (node (lf 32439284441139) (lf 129753177489446) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 1071939182068645910) (lf 65426780905495) (lf 65426780905495)) (lf 139105067245805) (lf 734173611149213724))) (node (node (node (lf 44531361898509) (lf 963872585778118714) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091067) (lf 9224047651573859532808) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 1062977062656868390) (lf 6376087583) (lf 6376087583)) (lf 3473695)) (node (node (lf 1810589) (lf 9372026945722454507560) (lf 1810589) (lf 1810589)) (node (lf 12101532535098593321030) (lf 137447141048332) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1957999) (lf 9224435013918372233320) (lf 1957999) (lf 1957999)) (lf 3359063)) (node (node (lf 7315267629) (lf 141301337702412) (lf 7315267629) (lf 7315267629)) (node (lf 1712329) (lf 1044913185855258638) (lf 1712329) (lf 1712329)) (lf 1144050661371822294) (lf 3359103)) (node (node (lf 16443220149) (lf 141304022384690) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061571222) (lf 9076870023447705403414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578889919) (lf 837759151492251678)))) (node (node (node (node (lf 22541129293829) (lf 1134999476013858856) (lf 22541129293829) (lf 22541129293829)) (node (lf 135252682399894) (lf 1157562558757945448) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711884953) (lf 135247849472036) (lf 16711884953) (lf 16711884953)) (lf 3187075)) (node (node (lf 14228553880) (lf 1117009266760155220) (lf 14228553880) (lf 14228553880)) (node (lf 17114325179) (lf 1044909887320375304) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 1126010965704917042) (lf 2105567) (lf 2105567)) (lf 3195187)) (node (node (lf 1319069) (lf 8855337975369133785142) (lf 1319069) (lf 1319069)) (node (lf 12175256454401242972170) (lf 1062958370958917644) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 132507057856689) (lf 3342691)) (node (node (lf 61026049777679) (lf 1157560354231730198) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262711230546) (lf 9224416950041839468558) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445854497302812360920) (lf 819744752043212816))) (node (node (node (lf 106507) (lf 810743601377476654) (lf 106507) (lf 106507)) (node (lf 12416622761) (lf 891787497707765768) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 1108000964973576228) (lf 138003676356811) (lf 138003676356811)) (lf 3178761)) (node (node (lf 117659959230615) (lf 1135043453861691459) (lf 117659959230615) (lf 117659959230615)) (node (lf 2105535) (lf 9224443968341068857352) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098120) (lf 9224281872839343685702) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408193)) (node (node (lf 1384489) (lf 9372062992111659581512) (lf 1384489) (lf 1384489)) (node (lf 16040730827) (lf 1108019656671526924) (lf 16040730827) (lf 16040730827)) (lf 68727597867061) (lf 3375473)) (node (node (lf 7583703057) (lf 135248588226596) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 909809593067290646) (lf 1761367) (lf 1761367)) (lf 140204578660539) (lf 774708756306296856))) (node (node (node (lf 1171471) (lf 1144013272338382900) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 8781289765007005958152) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 130849266090022) (lf 8389369885) (lf 8389369885)) (lf 3211543)) (node (node (lf 12550643851) (lf 6715425577628246376478) (lf 12550643851) (lf 12550643851)) (node (lf 1671368) (lf 909809593067159564) (lf 1671368) (lf 1671368)) (node (lf 68726792233005) (lf 8707908148962381332554) (lf 68726792233005) (lf 68726792233005)) (lf 3195211)) (node (node (lf 127555698237576) (lf 88519813152776) (lf 127555698237576) (lf 127555698237576)) (node (lf 999913480043151502) (lf 78068681326606) (lf 999913480043151502) (lf 999913480043151502)) (lf 2023543) (lf 3506553)) (node (node (lf 168229171806259) (lf 130850541649958) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804250415315) (lf 8560181045397803286550) (lf 135804250415315) (lf 135804250415315)) (lf 9445872513900345131228) (lf 783715955829489692))) (node (node (node (lf 82209907429036952849072136) (lf 1135009369000796218) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 945830694041714696) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 1099008059235991590) (lf 14967070935) (lf 14967070935)) (lf 3326245)) (node (node (lf 10551816850933027094542) (lf 8855247897879028072492) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 14564270279) (lf 115454224154636) (lf 14564270279) (lf 14564270279)) (lf 17114734831) (lf 3391835)) (node (node (lf 7315365933) (lf 141304022384652) (lf 7315365933) (lf 7315365933)) (node (lf 16174948557) (lf 7453376396575170412558) (lf 16174948557) (lf 16174948557)) (lf 1144050111280234678) (lf 3506559)) (node (node (lf 65424767508531) (lf 1157559257941311558) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901719) (lf 108856349081636) (lf 8120901719) (lf 8120901719)) (lf 140204310388959) (lf 981874339568369694)))) (node (node (node (node (lf 40134926082057) (lf 819749701120606252) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655833) (lf 1157562559026380908) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 1062958370958917668) (lf 52232909905995) (lf 52232909905995)) (lf 3252619)) (node (node (lf 30238650343447) (lf 1080981569252753494) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 8560181037701221892104) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 1108000964973576242) (lf 1777873) (lf 1777873)) (lf 3326259)) (node (node (lf 24741763391493) (lf 9371900852629469298742) (lf 24741763391493) (lf 24741763391493)) (node (lf 119860459298954) (lf 945866977925742604) (lf 119860459298954) (lf 119860459298954)) (lf 9445818464107209818288) (lf 3260777)) (node (node (lf 1071961176731410574) (lf 8657453092) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14564368595) (lf 9076870019049658892302) (lf 14564368595) (lf 14564368595)) (lf 9445854496202495295672) (lf 918813493921603600))) (node (node (node (lf 614411) (lf 963865988708352046) (lf 614411) (lf 614411)) (node (lf 16711622825) (lf 1062924286097981448) (lf 16711622825) (lf 16711622825)) (node (lf 16846119123) (lf 1108013059601661988) (lf 16846119123) (lf 16846119123)) (lf 3326217)) (node (node (lf 84628054252200188107210760) (lf 9371765723749927010320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105533) (lf 78067875823628) (lf 2105533) (lf 2105533)) (node (lf 136905372803273) (lf 9003056051943247773766) (lf 136905372803273) (lf 136905372803273)) (lf 3522881)) (node (node (lf 57727112241189) (lf 9372026969911710318676) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040730767) (lf 9224047654872394416142) (lf 16040730767) (lf 16040730767)) (lf 1675407239156768820) (lf 3482023)) (node (node (lf 16174686383) (lf 3355754529) (lf 16174686383) (lf 16174686383)) (node (lf 65426915254295) (lf 1071939182068547606) (lf 65426915254295) (lf 65426915254295)) (lf 1135045111048782010) (lf 837759151089598488))) (node (node (node (lf 1215997190170861578) (lf 954863187500105782) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 4094074925) (lf 675614713312362504) (lf 4094074925) (lf 4094074925)) (node (lf 14832853149) (lf 1044943972181000230) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 102265185861770) (lf 7379517376979811090472) (lf 102265185861770) (lf 102265185861770)) (node (lf 179225227747394) (lf 108856349065228) (lf 179225227747394) (lf 179225227747394)) (node (lf 139104396091597) (lf 9076861044835752968266) (lf 139104396091597) (lf 139104396091597)) (lf 3342667)) (node (node (lf 3959808011) (lf 1044909887320236040) (lf 3959808011) (lf 3959808011)) (node (lf 1071978770662473870) (lf 1044913185855160334) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 69826975031351) (lf 3244411)) (node (node (lf 33538661834789) (lf 141304022384678) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631495) (lf 8781559988681230073878) (lf 122609976631495) (lf 122609976631495)) (lf 9445872510601273245884) (lf 963859940924637212))) (node (node (node (lf 114910844559497) (lf 963880282359513160) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228341807) (lf 1107960283042971656) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 1126035154961088550) (lf 17114587351) (lf 17114587351)) (lf 3260711)) (node (node (lf 86441664369572614550765582) (lf 7527172396562072010796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119310502125705) (lf 134148203528204) (lf 119310502125705) (lf 119310502125705)) (lf 139654084812974) (lf 3375457)) (node (node (lf 15839133869) (lf 1157533965415399438) (lf 15839133869) (lf 15839133869)) (node (lf 16174948497) (lf 7748542316153569624078) (lf 16174948497) (lf 16174948497)) (lf 66528440295481) (lf 117658683621443)) (node (node (lf 30239992635415) (lf 1157552661139882058) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 129749620146212) (lf 8120901705) (lf 8120901705)) (lf 9445881521099197104318) (lf 1144003926154002462))))) (node (node (node (node (node (lf 141841429250052) (lf 837761900606865448) (lf 141841429250052) (lf 141841429250052)) (node (lf 93694038668630720082395158) (lf 1157555960211685458) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885015) (lf 108856349179940) (lf 16711885015) (lf 16711885015)) (lf 1056889)) (node (node (lf 936845490254913672) (lf 1080976071694614604) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8523341879) (lf 1044909887320277000) (lf 8523341879) (lf 8523341879)) (node (lf 778333) (lf 1071965570347876402) (lf 778333) (lf 778333)) (lf 3162411)) (node (node (lf 14966579343) (lf 9372026947921477763116) (lf 14966579343) (lf 14966579343)) (node (lf 14564270217) (lf 115454224252940) (lf 14564270217) (lf 14564270217)) (lf 111225898279995991730552880) (lf 3514795)) (node (node (lf 3288719399) (lf 141297310810134) (lf 3288719399) (lf 3288719399)) (node (lf 1522266157846519874) (lf 8707809036785230168078) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 113643749955257345633878072) (lf 734173610343907344))) (node (node (node (lf 110512261243017) (lf 981879287706239020) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 1157560360539963508) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 1044946171204288548) (lf 121510733439179) (lf 121510733439179)) (lf 3326211)) (node (node (lf 1252047979033116695) (lf 1135026961187029059) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516145) (lf 8781559980984648679432) (lf 516145) (lf 516145)) (node (lf 1990819) (lf 1126035154961088562) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 1315079681179164676) (lf 9372080996614564446262) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14027432139) (lf 1062964968028782604) (lf 14027432139) (lf 14027432139)) (lf 16443662547) (lf 3309933)) (node (node (lf 3288719377) (lf 127552006717476) (lf 3288719377) (lf 3288719377)) (node (lf 16443416787) (lf 1044917583901655062) (lf 16443416787) (lf 16443416787)) (lf 69827243499579) (lf 1080943082922860560))) (node (node (node (lf 42333143965709) (lf 819754099167117364) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341811) (lf 639585916293333000) (lf 4228341811) (lf 4228341811)) (node (lf 6241869901) (lf 1108016358136594468) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 119309428007063) (lf 7896017195049270280216) (lf 119309428007063) (lf 119309428007063)) (node (lf 2105505) (lf 1044913185854963724) (lf 2105505) (lf 2105505)) (node (lf 136355549880488) (lf 9224444002425929318470) (lf 136355549880488) (lf 136355549880488)) (lf 3342663)) (node (node (lf 57727649128457) (lf 9372063014101892137072) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966939791) (lf 945833992576598030) (lf 14966939791) (lf 14966939791)) (lf 139104933028021) (lf 3252619)) (node (node (lf 16174686377) (lf 127552006717478) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 909809593067388950) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658288700) (lf 1080953530968047640))) (node (node (node (lf 1187857) (lf 1135007172595253302) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 8781325793804024987656) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 945866977925742630) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 1279072875734892573) (lf 9371846801737359360040) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1646665) (lf 130849265975308) (lf 1646665) (lf 1646665)) (node (lf 131957301805228) (lf 9224444009022999085138) (lf 131957301805228) (lf 131957301805228)) (lf 3375445)) (node (node (lf 163831125229578) (lf 141297310679052) (lf 163831125229578) (lf 163831125229578)) (node (lf 5436416017) (lf 1125977980355788814) (lf 5436416017) (lf 5436416017)) (lf 140204444672183) (lf 3441021)) (node (node (lf 11363716799950966136882) (lf 141303619682354) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804653068487) (lf 9076843001849941131286) (lf 135804653068487) (lf 135804653068487)) (lf 115457138711701987074490430) (lf 783715955963707422)))) (node (node (node (node (lf 2483101701) (lf 1080956280485314600) (lf 2483101701) (lf 2483101701)) (node (lf 135252682408119) (lf 1157554862176436328) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368537) (lf 129749620244516) (lf 14564368537) (lf 14564368537)) (lf 2105593)) (node (node (lf 14295670941) (lf 1144026466477916236) (lf 14295670941) (lf 14295670941)) (node (lf 12819325111) (lf 1107960283042988040) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 1062960569982206002) (lf 1827037) (lf 1827037)) (lf 3309867)) (node (node (lf 270361) (lf 9372026952319524274228) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 909835981346619404) (lf 1663051) (lf 1663051)) (lf 132507192074449) (lf 3228003)) (node (node (lf 7449468967) (lf 1157559254720086038) (lf 7449468967) (lf 7449468967)) (node (lf 133055538446547) (lf 9224317870850037137422) (lf 133055538446547) (lf 133055538446547)) (lf 136905775325369) (lf 774698305241579536))) (node (node (node (lf 109962438312073) (lf 1135001675037114412) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639145) (lf 74769206706184) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 1126010965704917028) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 118209782210711) (lf 1135039058432458864) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9003056017858387312648) (lf 1564861) (lf 1564861)) (node (lf 66528037642281) (lf 8781560015069509140550) (lf 66528037642281) (lf 66528037642281)) (lf 3522875)) (node (node (lf 161631296618535) (lf 8855401035659521736776) (lf 161631296618535) (lf 161631296618535)) (node (lf 15906611405) (lf 1099008059235991564) (lf 15906611405) (lf 15906611405)) (lf 1126035163149394130) (lf 3285391)) (node (node (lf 7583703085) (lf 141303216980004) (lf 7583703085) (lf 7583703085)) (node (lf 16443482325) (lf 1107967979624366102) (lf 16443482325) (lf 16443482325)) (lf 140204713140443) (lf 1144003925214478352))) (node (node (node (lf 81000833945388945089052676) (lf 1080962874132160564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16845889723) (lf 7453124191697502322696) (lf 16845889723) (lf 16845889723)) (node (lf 8389369941) (lf 115454224252966) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 10671595659) (lf 9371765730346996776988) (lf 10671595659) (lf 10671595659)) (node (lf 680003) (lf 1107963581577674764) (lf 680003) (lf 680003)) (node (lf 68727060930637) (lf 9002956974950468698186) (lf 68727060930637) (lf 68727060930637)) (lf 3457353)) (node (node (lf 101166882300040) (lf 141296371073032) (lf 101166882300040) (lf 101166882300040)) (node (lf 16040648847) (lf 1098956382188896270) (lf 16040648847) (lf 16040648847)) (lf 1117027414004367540) (lf 3424633)) (node (node (lf 1378133375436881971) (lf 129751030005798) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 103367511432038939215151126) (lf 1098960780235522070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067245789) (lf 756694358065217564))) (node (node (node (lf 26939175854089) (lf 1080966176089964602) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058221) (lf 74769341120520) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1071984262045827110) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 1302559) (lf 9372062974519473537064) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039095304) (lf 3355754508) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69826572574767) (lf 3408215)) (node (node (lf 4094009381) (lf 141303082745868) (lf 4094009381) (lf 4094009381)) (node (lf 1974481) (lf 1062927584633176078) (lf 1974481) (lf 1974481)) (lf 1144050661371822262) (lf 3383707)) (node (node (lf 134153036562613) (lf 1157536168196784198) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061472918) (lf 9076897045045469675542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204578824415) (lf 918823944785068062)))) (node (node (node (node (lf 22541666230281) (lf 1144006675268616232) (lf 22541666230281) (lf 22541666230281)) (node (lf 1515577) (lf 1157555961956515948) (lf 1515577) (lf 1515577)) (node (lf 9150562459341049888920) (lf 137447141163044) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3195139)) (node (node (lf 14228553884) (lf 1135023662652096579) (lf 14228553884) (lf 14228553884)) (node (lf 12819292335) (lf 1062924286098292744) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 1044950569250865202) (lf 1810649) (lf 1810649)) (lf 3227955)) (node (node (lf 1319065) (lf 9150485880549023481910) (lf 1319065) (lf 1319065)) (node (lf 1486237360089219082) (lf 1071965570347876364) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 132506789224625) (lf 3178857)) (node (node (lf 104465417232526) (lf 1157562553255018518) (lf 104465417232526) (lf 104465417232526)) (node (lf 1531287651155116117) (lf 9003074035555431710734) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 9445854497302812360888) (lf 837759150552727568))) (node (node (node (lf 5033271307) (lf 819750800632234030) (lf 5033271307) (lf 5033271307)) (node (lf 12416622745) (lf 909801896485683208) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 1126015363751493668) (lf 16846151899) (lf 16846151899)) (lf 3211529)) (node (node (lf 117659959279767) (lf 1144050655733727352) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548473) (lf 9224479997138087886856) (lf 1548473) (lf 1548473)) (node (lf 1621361844068098088) (lf 8560235114981610897478) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3440961)) (node (node (lf 26940786663461) (lf 9372081006510169096264) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027415695) (lf 675618011981463566) (lf 14027415695) (lf 14027415695)) (lf 66528305913909) (lf 3408241)) (node (node (lf 11879702701) (lf 141303753916452) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587207) (lf 945838390623125526) (lf 48934106587207) (lf 48934106587207)) (lf 1144052860663513306) (lf 783715955561054232))) (node (node (node (lf 25840603766799) (lf 837769597188259894) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124077) (lf 9002650693891923230728) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 134148203626534) (lf 14832853205) (lf 14832853205)) (lf 3375385)) (node (node (lf 14698127499) (lf 7896017198347805163550) (lf 14698127499) (lf 14698127499)) (node (lf 1736904) (lf 1107967979624251404) (lf 1736904) (lf 1736904)) (node (lf 1639378441600868396) (lf 9003056054142271029322) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3244363)) (node (node (lf 1044936280432255112) (lf 141296371286024) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1071971074081079438) (lf 891790796242862094) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 69827109511255) (lf 3539321)) (node (node (lf 1482805) (lf 134148203528225) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8781541974282720559126) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513900345131196) (lf 819744752848519196))) (node (node (node (lf 82209907429036952849055752) (lf 1144016570873266234) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 1044909887320260616) (lf 16980091053) (lf 16980091053)) (node (lf 1827035) (lf 1108015258624950310) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 10551960966121102950414) (lf 9150395803058917769260) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 15638012103) (lf 127550328455180) (lf 15638012103) (lf 15638012103)) (lf 140203907735727) (lf 3440987)) (node (node (lf 7315234829) (lf 78067741761550) (lf 7315234829) (lf 7315234829)) (node (lf 14027432081) (lf 7748524301755060109326) (lf 14027432081) (lf 14027432081)) (lf 2039929) (lf 3539327)) (node (node (lf 65424767508519) (lf 1157562556476244038) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 111055640772644) (lf 5973401625) (lf 5973401625)) (lf 140204310257855) (lf 1080953531370700830)))) (node (node (node (node (lf 9740205152083120300036) (lf 837764099630121004) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8120639543) (lf 1157559260625666158) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694859) (lf 1098987168514752548) (lf 67626072694859) (lf 67626072694859)) (lf 3260675)) (node (node (lf 47830836387863) (lf 1117010366271782998) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 8781541966586139164680) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 1062977062656868402) (lf 2105561) (lf 2105561)) (lf 3375413)) (node (node (lf 29139809902597) (lf 9371909859828724056118) (lf 29139809902597) (lf 29139809902597)) (node (lf 1679437) (lf 1062960569982205964) (lf 1679437) (lf 1679437)) (lf 9445818464106941382832) (lf 3309929)) (node (node (lf 130854635823246) (lf 17247387684) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832804051) (lf 82465922514966) (lf 14832804051) (lf 14832804051)) (lf 2056315) (lf 954842291477438480))) (node (node (node (lf 1171595) (lf 1080959579020197934) (lf 1171595) (lf 1171595)) (node (lf 16711622809) (lf 1098953083653816328) (lf 16711622809) (lf 16711622809)) (node (lf 16846119115) (lf 1126027458379579428) (lf 16846119115) (lf 16846119115)) (lf 3195149)) (node (node (lf 10330573028833030774792) (lf 9372026932528314974224) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515697) (lf 78068681129996) (lf 1515697) (lf 1515697)) (node (lf 136905372803241) (lf 9224416980828165046342) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 57727649128487) (lf 9372081013107238862932) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966939847) (lf 78067876003854) (lf 14966939847) (lf 14966939847)) (lf 1675405039931916340) (lf 3506545)) (node (node (lf 11879686313) (lf 17247387686) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470535) (lf 1098960780235423766) (lf 52232641470535) (lf 52232641470535)) (lf 1144052310303523002) (lf 900809545872900120))) (node (node (node (lf 10671497359) (lf 963870386754863158) (lf 10671497359) (lf 10671497359)) (node (lf 8389107765) (lf 675614713446580232) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1062958370958917670) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 119857371906186) (lf 8855256902879259574312) (lf 119857371906186) (lf 119857371906186)) (node (lf 1468220762355195970) (lf 111055640756236) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 139104396091565) (lf 9224416987425234813010) (lf 139104396091565) (lf 139104396091565)) (lf 3195219)) (node (node (lf 1342104577880981514) (lf 1157552656710696968) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1712209) (lf 1062927584633077774) (lf 1712209) (lf 1712209)) (lf 1684415537923154006) (lf 3277179)) (node (node (lf 64325524299827) (lf 141301337702450) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804653068499) (lf 9076707893861119770646) (lf 135804653068499) (lf 135804653068499)) (lf 2089087) (lf 1080949679992627228))) (node (node (node (lf 792721505079378056) (lf 1080973872671359048) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4228341791) (lf 1125974681820889096) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 909835981346619442) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 10671546511) (lf 9371864818334892130348) (lf 10671546511) (lf 10671546511)) (node (lf 128106595147913) (lf 135247849373708) (lf 128106595147913) (lf 128106595147913)) (lf 1974385) (lf 3408225)) (node (node (lf 129754989985965) (lf 1157540562485264398) (lf 129754989985965) (lf 129754989985965)) (node (lf 1728595) (lf 8560199055398266290190) (lf 1728595) (lf 1728595)) (lf 66528306077753) (lf 138549404860483)) (node (node (lf 65424633258023) (lf 1157554860163170378) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 130849265991716) (lf 5973286937) (lf 5973286937)) (lf 9445881518900173848766) (lf 774711505823563816))))))
set_option maxRecDepth 524288 in
private def p22407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cea316c2c5057a05e2155c6110c1e18343058601124e248c49286cb12320d941fe84ad05562324087822b0e9e23ec0d784d10a121ce4316865b0ece02fa342c6330d091d9e30582ab11921b2c48c80130032376c45e42ab85560b1415e818311c61d9c30586111246183c49282ab0c1a249c47d84d1143214d4046890c91c70ecc3b3c6cb05ad1ba6308860f09891b2e30586e912361b2c00984a1058e0b14043896111791ba6168860b0c22248c30789250ece238c25782290c1a249c300891d0a660fec22785870e9a18ac37483968ecf1b2c00982c50586369c3b382ab1226286450782d10556182c307860d093e12542a585230a4e286c50282f713e60fac1e1891e9227182c30789250c1a249c29982d112391b2e305860f124a184449182c505861b2c25584af11c6055c30586111246183c49286cb095e238c01288bd1226246c4b0c60b0c22248c3068927099e0aac16282bd12de01240bf88fa9227182c15588690942126c19888cf8086002a3b3c60b0c22248c3068767124d1b2e305860d124e184449186cb0ecf134447d874f85561cde16282bd03051b2e15589610612283a176c0bf0d961962155c60b0c1e2494308860d09c60aac1fd83fd123a0b4448c42ab9226184430684e30ece182c3078925124e0aac2998535123a2434046808f05a223244678919021e115413282ed0d9718ac33080e685db182c308892306ca183c492822b021e180424f84950cb21b2c3a680bb05da161404d83cd0aaa0fb448f42ab8ece1334305860f124a1844491860d124e180425082c7058a1d3c467845504ca377c2e582ab045208ac3b188e3119218ac39b850906ca0da448c88bd004e021a3a7c6110ece1334305860f124a248c3008de10b0e1d343a787550c5618b431887630e72197c6f188c9021e02fc0098ddb117a37960da83690a11378e306860b124e18040458089123a2434227825f0b9537861158225119202244864ddf84ca11542c385cb0e9a37763b287629bb7128416382c5010d34962938d249ac7358c09849138c221834272860b0c1e2494493886905860af415a8ddb095214b46c2890d0a6a37644894ddb8a4e12a23b3c60b0c22248c3078925095a246425788e30956183416282c309ca138c1688ddb02ad1a8635087510ecd376e305860f124a184449184ad123212bc47180271b1a0252489c25112253766514824913cd375e4b78171135535662968d589bab0b3401d83129ba7285c0c789d09a7f092469f4dd1807e038a6e7c6110c1a138a6e6c25101c51b861c380070dc21cbc30f46358eb218d26e5cd4502653566306860b087a16da340c6811ab20b7a687c1fd1a691876345861d0e1e343a6e4c03f0015371e3058481094537161fa8607043e0a0c2ad8dc3855a16146e0cd9f0d6d035606a800a9b3b12346ce83969b6b045422e8db49b7f0a5c0dc81969b7b102c04a4dbb857e36e615881969b6f14942544db588ee128a6d9c36d08ee115c6d284a3063236c620582d88a431844290445788ae116416c4daf86320d526d6c6b5055933ee2528cfb02c536ae28084f09b4b0db46d284a29b530c641984d959b2a0ab26d3c4ab02ad369617a83549b4714a42b64da18c661c226cfc62d0e9d367637f8d9b8eca1ba2382c6310e0a12326cccc21078a30d26cbc49106a936563598d938ede1db26c8c75b0ca9363e208859a9b1b06fc1378178937326e44dd82c89b17045c6bf849f059107a607481e90cc636263a886a09b0f14a42544d8584de07ba6c1c23501213606397868c819b045c20980cc9aff045c0664d7d99ea1b5233dc67b0c931d1c3244d7b8bd215d26bcc76f0d4d179e30185e69aef1d943304d758c12141c6b9c2ad0e761cf435c4d718c0a182426b4d6f874a0e326b6c7470eb91bb63b786ec8e471d643914d6b9a8a04ba6b4c70d0949359e6aa82dc8d8b1bec362461b8c36001a6b2c039031a059a6b1cd2d0ced2506308860f12811a4636381670c5318a43484d618d1e357e00386258c4a188a6aec6290d01356e34082e11ab318a436346198c320b2c36082e09aa70b3c6a946478eb6191a6abc2cb1a2534d669a81329aab1b1437d867e9243184430784b1096624824a0c4b1096625026a9c2e1070e3546360875b0dbd1b5e3a386d69a9f004409446758c5219d21c2c2cf07091a1e69686868c27001c30981289a9b1bec3714d4b8e5e1b826a4c2f70989351e0968d45894a19e43ad870c9a870cac2714d41870a1886370862111f134fe167838703aa34f637186fb0d3534ee0ca81329a7304f40984d3783fe34862528d2103a934d633c86190d2a0752699ccf50d2934c60fe899491f31c4425248f383c223cc47a84cf11f134be3498d2d8eb219ca695cd291a421292694c1e103a5345e1668d169a4f33e436b4d258c1e18341d3854a9a4712940e98d218e22347e39786989a3b33f40b24d1b874a0b6218ac2cd007a0c52689cd13062d346637d86da9a2f344c18a4d158d12186433c812e9a27340436b4d119a0e1b521f1c60f0c160f8c2b64d0f859a1292309c6730eb2184a686c173135d342e25282e11a131c34683c75b0d8134162528cfb02cd340e3a3868a9a03187467fc70f094933f62528cfb8d1633e63a3870e99ef1a2467ac75b0cf133ce16582cd13dd33c616282b5032d33be16282c302a1) (ReplayFast.packedGroup 6 0x1ac307894b126e12b432986e9129a257c1b283fd0b960b6c17886cd0ea21c0430082c7092a0ad4060808d011204244c5893f11a6236c0798451091901be329806b0c1a182c307894b126e12b4374895f129a01bc50889a906ca0ff42e582db05e21b3c39e865d0da21c1c35d8601058e128424a82c5056a08940f280bf119a0304084898b11b603c404182ad036a2302329c60d0c1624dc3078611058e128416282c300260214460801b11e213140ab465185ee1ba2319cd45026118c638a84a487c714ac1f1462b8ca61afc36945cb8c1a182c24a88b90942002c02183548b0f1cfc383865089d70ecc16b44898c1a182c45c800a80df183c306806f0766152c1f6c4a700150f2e17c82d485db043c1158401017624ec2c342ab88aa099449c42a78ed20a96383866483d3148c25441b185f200ba0c1c6330ce103566b9850881570be4016406f808601ba039c9c9142607fc4f0406f8942126c16282bd00e62322035c49b0c16184403588c911661284005804312460cc2035c60b0c2201ac468806f116618344a4800b01aa035c49489450b4a16ec5144073866205e4473406f8c16184403588d10c1a252430789470a6614d44ed406b8c1a182c30889490c1e251c25082c7058a0b0c15e82b500d6026c05580871b1622fc465806f0306011c4a7801711da23244b88535121e363427588e312dd01be305860f0c22251c16282b5057a0b0c035809b0156362c465822b080212841638087117e18344a4826508aa01bc299893d05a224cc00c821080df01cc25081b109360cc4266860b0c1e18444a382c5056a0af4161806b013602ac6c588cb045610041638087117e18344a4860112c6377c00b806e80e712840d8849b06621334305860f0c22251c16282b5057a0b0c035809b0156362c465822b08020b1c04388bf0c1a25241328455021a180424f84950a6234942e587630c561bfc3a685830aaa0fb44a183c7079625b44ad8073091902ae306860b0c22252413284550c1e251c00980ab119610040f44211821a0bb2055c1b10c1a182c308894904ca115408686010942126c16282bd12c2039c33286310ed2172c26680aa83d3043411582ec8363182c30880431a6102ae0bf833111c6060a035c06b0c56198430586110c1a2524132845500e30434073406d821a03a2035c60b0c22043430789470cb201ac4658401045602ea035c60b0c2201ac487874d0c1e251c30682c3056a01b44b0808d131e24f41fd8071043e0aac10885230a9501c61618961131e0ad4305860f0c22251c30085830aaa08441558d25122501b6305861109420b1c162806d117e0304043406d8c16183c30889470156250c1fa86ff0cd218344a48455021a18040d882a5043e0aac05480c111b211c424680fd00e201b44a741b18e9a182c308860f128e02ac4a183f50dfe19a4306894908aa043430089610182160c2ad82ab01522364238848d123603dc038894e8157182c308806b121e1d3435a860d12920994086860f128e180425082c7058a02ac05688d90556087c14282ad12c203040468087127a22fc1fd81b10b0e01be47684ab123101ae35a86690cb21834305861112920994086860f128e180425082c7058a14d41128995119607a424483f507f60ff44a1893d12660a9c05580ad11b20aac14282ad01fa015404188bf00d601ba153c3b3131d01ae308860b093e0b0c15381b100d623b407e802711b202ac6bf406f8c161844307894703d20ff449983f51286122432c89951196089435a86690c1a2524132810d0c02259c05580ad11b20aac14282ad01fa06c403788ed004e253a48dc6ff0cd21834305861112921154086860f128e180425082c7058a156c15580a911b211c424680f700aa01b404188be83d3182c3078611128e089430689490a6a18043a685870cb2265446581e90c1a182c30889490c1e251c29a81d71236263c1d98552923712ac305860f0c22251c0eb80e509420b1c16282c30182021c45f80470306246c168809683d312ac305860f0c22251c112860d129214d41328455058a0b0c4b381e90182253c0ab814511d92656112810d080202ea489c60b0c1e18444a3849f092a26541f689128cb71d4432d4d319166002a693c6b70559283e6e082ac93b724f4047890e92c3183430586111292183c4a385330a6a24f4046890e92771d5432fc7070cbd246e0ab86fc91cf184430684e48dfb184430586fd095a246a37ec6110c16239c499464f8cce1bf2317c62f0c9d24e62e587690c62199407349278e6a199e3b78666924b018427e49238c22183416282bd02f2139230ac6150ce5247e3ad87448e6f184430684e30e6e060a48ec60f0c1a182c291856d0ade15341da81f103ae0e0c69e81d08c2b185439d49098c1e182c484461f8c3e001a350c6a103cd24261f4856c91ff27cc50283c31435238e308860d0c16238c47f89488e6f1834305891d099e134c39b8908923b1844306860b12921cdc471491b896623b248cc2c50586055a473c4af11cd244e2ad8942921b1534483c08f0a9523fe269890891c7184430588e291f727ac69889da91c7133c26a890691930ecc16c48bd86120b520c1c2c50c16373c306893b0c2224e415e818311fe13446eb4767827627223a7cd09094907a608681e88e771c2c2524739894a349c18946cb8c5e)) (q (ReplayFast.packedGroup 6 0x12346d086bc85df23244eb420396c625ec5ab852505ca07de2de85cf1b49057647d8419122a0d3c5d9414b97fa0b3425287130df61b6c01e8313064a2b62053c0a70296322c6468c09191e0b3c09e8173094a1c34389870b0eb61bec3ac86790dc619cc69c8125024607c4102800f03ae2f1c54880c1016a02541da83910705052e0ff814b02ba232c6658cc902e604f4497812d0006234c33b415d829607fc4658c24829707fc0a5815d199633240b9813d1256000c6b1812482bb07fc16784a51a6e057447e414b831a06140ff8c2b184a30a45a282cf1a6e129412181590e1a1c4c387875b0df61d1c3a286e30e4a052c0b6c565070e177c20c891a82970f0c1a78c18814f0b34053814b193e303c09e8d6b059a129438986fb0c461c343ad8679007a06345b7813103e208145e582cd000e003c54b80c101fe02c20a5c2cd0296325c605813d02e6129438587590ce604940088b06829700f4166814b02da05cc67d416d807a0b344cd899d094a1c3c3a3868b02c6059c0b6817505de080c0fb86b285df0b346e5414b807a0b340c5814b02e6129438687130e1e1c2c3ad86fb0e8e1d6433c87190e8a188c371868b0ce605943b681f7025604940918011001e2c2412a82cd05de0e1c20e824b0d5e1a9c35f876f0eee1a7c0f38579096e157c30485e485df0f0c1dc855b097612dc1b282ef0d921dbc353824a8edb34e43b680068d670ab41258d790d651db60088b08829706340c58187059a30346088b41094a1c4c37d86e3029624cc3b681f1040a2e8407f88c10162102423d834f07d51db616684a50e1e1d1c345870d0eb61d144ce899b0aca158c2be85790eda14946094933859a0e1a3b6c5df007a106420e85bf0bca090c3b681650ede05d4498c6b30559052e1e1834f180d029e053890f029524be09e8d46921f0b340ff803d121d24b615686bf0d7924ae0ff813d0c65052e0ff82cd187230c40a58dca925307540b389119b021a620a5c18d169607fc01e82cd094a34dc386871304861d6c37d87450db61cac20c891517520f1c2b285630bbe15e42df85251881029e0ff82cd1222052c252870d0eb619e40538c331a6e04cc12182cd094a1c3c3a387250e261bec36d870d0eb61d140c28159031a2d1c4948419122a246c5d285df0aca0f341a78c1a92530c54490c32515c1029e16684a50e1a1d6c33c81ff1a6e029c32ac1590265029e1668d37048607fc252870f0e8e1a2c38986fb0db61c343ad8655122200f40b1818d12422d3401f872b083224545d583c7014e03bc0714921807a0b34252870f0e8e1a2c0b1818d030a1c94386875b0e8a19e448984191236177c2b28561078615e409884af09ae17042de8525183e0d3c5a7491b8b76170426b84ff09f924661a789179746245607f8dd092270b3425287130df61b6c01e8316829707fc48882cd094a34dc38687130e220914123875b0df61cbc33c86230d320744099803d059a061c09889a3134e088400382ad0d6e1d44341814b001a2b8a488c03d059a243e25288fd8e1a1c4c388875b0df61cbc33c86230d3204c40e8811f000d23ee01e872b859a0c5a1aec4a519f21caa1abcc5d0a02317a0cfc35d09260d5a0cdc19b0566067a478c03b1aad03c616580f091df023c06e48ed85961d3a3aec5e10eb923ae2f0806a91d31834305843f0a5216da473cd070d291c560f081228c971bec32546fd8e2a1bf2468c2cb059e27c23b1c8d113b91c563b1871491c7183430584390b6d1b0e16582e10ac61b0c3a4c72f0e911d7e397875e8ec715743b148e1887e16da3a6c9f70e9a28aa46fccfd1ac91c56307871511bd1d361e18a0c8e2b183c3a689410e291b063ad86c105bb0b2c16e48df8e9a24c425788e48c2b185409448dd8b8612942d48d6d0e1d1cc6165873091b70b2c6b3813291b31d1c39548d38eb219cc092475d8b5634043ae4625800e189433f48d193da07f44cb48cd894a001c31287128e9b18443a648bf878a22fa3b3c767130e23ec10089be8e9b23a44a0892e8dfb183c305806b0dfa1d34258893491970b3c6e548c181fe02da45fc2cb05c2001c360875b0c2d188631083868ec7184430787631242245425789168ecf23ec0ff820513111d8e308860f11be238425688dc8e9b183c30586fd11dd1cfe2f084f28e7b35840b347298eb61ca2398cd5b02651c5625688ea8dd3289c6928a0a8da7274450d81ff13c51b462d385a500dd1b3e4ba832514391b362528d0905b91ad649688fd09a224aa340c4f106263464398467188f217fa0b0c1ff049204cc67b81608ccb0df40e480848cc309e42ed465d86d636ba329c37308b2128a283c6090a0d122e1bd8082890f122c243809f08a603e4327c6670cad180624784930661172e202847b06da128a244c48d0c9e03f2073c10d04b2039a229c3f7013e02ea074c111008e114c07442c7804201920abc18f140101be037803f091103ce0c58d7481e31a04098406f8c1a182c307894b00d60b1416185cb00de19444c084ad095e24dc47882f902ad01be2e5806f05ee1834305860f129601ac07884af19de23c2078c60d0c160b1416189a901e2257c0ab876711e103c603782f90b9501be2e582db0c1a182c307894b00d624dc1b284ad07fa194c17886cf0e7a1974374894d00de233411580be80df182c306806f1222) (q (ReplayFast.packedGroup 6 0x1c5c1738173099a00f4166830f061235a467f873b1a0e340c69681650836149416f8a83189a318c00781e10251106e17382df08363132389c2030e261bca38bc03d0e130b3438484a48e270b342528d4d07060e44388c2f705ad1c3e16b82d50806117c251470d880e1662385c419070d1c2668c8d4d0e070c4c18f86a58d4a0b4a101c6f3059a0f0c3848bf502e6129467f873b1a9a340c3538d2d064614946268c6303c2080c094432382e600f40b284cd061e313420d82d705aa0e4418f838508320c8a20dc3090e062a0c0e6841a8e130ed4383c2f705c91c0e18483011506003c28281d703c2318c1d982d90aa2118c1984701846202ca37fc5bf0b7a0384305811508ce128a379c4ed099a1bcc0a146fb85ce0e4416b46f5827635aa379c4ed099a0c3c1bf86f18aaa167c05346eb8d4a0b5a188c03d02ee0c94191841906211b8e0c681628db70304017432382ca136c12183228d930c7c35fc39105b11ac618f86a505b107d60fa84a48d5f0b5416c82e707220b7c355cd5107051a961c88382849b093412782c88d27105404a46838d321a4a33bc3b105b118560b9855e8afb0b9c16f457b87860f1c5d1456582ee2b722afc1450a7f003c092453b8a4a173c2de450583a2111e69781288837003c09443c1802204921dcc5791ad20c5e48f856285df03040494283864a2bc2103c177064a136a0a5c5790a76133c25a41438286052a0fdc15d15b107d66a6838283cf0c4c17381b1863e0b520aec3250625050e0ae8c5302ba00f41678173036235a42528cff0e76247c68c8d4d1a061a9c696869902c605946b882830286314462a8243030a167c18b81e70bbe157a0f3c5790afa079c2be8123034a0e1c20e81fa83cf095412586ab1b12079a0a1c3b9078e0f042ad8c5103ea1cac189812308360e0418f8321028614fc17787050d4a081a0d8c17302ba00f41678d69094a33fc48f8d4d1a061a9c0b18165030a090c0d8816d18a90c5e48d84190e5506c61e181b11899080e0088af083630f041e383b902e600f41678cff1a06058c0b2827d0d4e35c439d8d2d094a34640fa86150246003c09a81b083f7080c257825b09ad06c65d881b1150107d62cf8255137a1cac189841b0642092c357848c82bb00f4167815d18e631b467f8d0303ea09141008bbb059e1cec6968cff1a06129468c8d690d3e341c01e831703f6111c1708c5e83f707ec0b24447839a05640918135028a06c454443179396273c639803d076a0f0c1dc83c10ab6317c1a782e50e560c4c5af82e7088e062425a83630a0a1b2c34141f5859e23e468f84a51a9a34646b4891f1a42074412181e118ea14940fa81f6848b058c0fdc17115f107de2b283870bbe10642df41f58a4a27344e8803d061e0ed41e18c5f05ca0d2c1a7872b083207da0aec03d059e05cc0ae8cfa836303040d8415d82ba07d40fd8173007a0b3c0c28d69094a33fc39d891f1a32353468186a71a5a1a640b28d71048607341228123025206940078677062e0e1c20c841d0af6080c2af457b9ae2167c2ef85e512361ddc4e9892c840735c425785790af6080c26c431787720f042ad831682bb05cc01e830f059e167c0ae8cfa8d030b3434042ab859e2472086c10d05550bb630382ec88a7043c22945858c0e16122c0c6070b01178e30185e28bcb180c2f245838c0e160a16fc2cb05bd01de08880768a07182428145098c12142205fc10f017d02ee08780ba817b043c05e45c78c0a171a2e2c6050b89172630285c886270b341894311859a0c42282c6090a091abe35f86ae8cdf1c1c33740078d62001a34ec6b10d39190e35886428c7b1ac431e463b8df618ea35ec7510de11aee3a886ea8d471d4435146b98eca1bd2354c7650d511ade3b786f28d671cbc3a146a78e8e1c92320c7470c811a7e3ad87188c6f1d6c31b46998eb21d02345c7590e2d129638984a4891b1c2424646838e06123233cc701091919c637f848c855b1aec15646278d720ab2003c627000d185e30b800687070b3c1c14387859e0e1a07bc10b01ed03e608580f881f7042c07d40f5821603d203ac11100e90b8616582e081fb042c07e465d88ee1972330c60b0ce1122e3078d8e8897183433041198232122a073c44b01cd044e3048de4810f046404340818232020203fc11900fd021608c80848107046404141098226042228fc6110a3d1476308851c8a37184428d45198c2214622eec60d0bb91676307859c8bff182c2ff459b8c1e166a2ccc60f0b31165e30785968b2b183c2ca45fd8c1617f22fdc60b0bf517e630585f88bb718342ed45d98c1a17622ebc60d0bad175630685d48ccb04643324317859a0c5c18983810a7e080a33bc9c3138e052415686b70ea21a0a339c1d512220592191c5c10b79080e191867282bb05cc16684a51a421c4412282470e5e1a640e881d903c2057416684a50e221cbc34c81d103ae1c3c3a387250e261bec37186db0e1a1d6c3a28d21048e09141218c790a4a080c1c18563072215dc2a7420393aa274c1e083b9078e2ef447d8419083624545b08189055a19cc35e84db0d7e1dac2e3415d859a129438787470e4a1c4c37d86e30db61c343ad8745048606140b9803d02da0ed41e083c307720f1c0ae89130832106c48d860b0bbe17bc2b08607040606241898673863e0c841778623855a) (ReplayFast.packedGroup 6 0x25c668c831492df07844dc4945928a074a0d8c03d036125b60978d5d0e4106c60d8831292d30b1415a8cf1069e06624b3c6ab05c1258616282b503320d240cb48e38a5a238a4afc6c505b9256e0ca812e92af203c40b84ef10010aae2a5839105552556250849506b115862b0874911f1253e39586d102c925366bf80949297277451581ff13d9252618c84408ce7092401a8672928f0fa42b949459a7a0e124a1c66701f11b0618986c10da925060c78cfa8c9b106412185ba817f193432d80be927f00d40b143c182e218c433a83c0927b0104005493989f617fa49bc1bb010524d60de851c92670bd416b492f8a021cbc26c492b8326050a490c2e70991050e01e82cd19fe340c36b88d90285247614b891b8462083a48cc3c305c1239e47381d0922f12041a9491585ce0b92488c25b0b8e37746d648fd86de148229ec5790a791dbe1ba85208d630304015441b87860b7a0fdcd950bc906c635886dc8287058c20d831280cf0b3467f86d7007a0c4c03382cd19fe340c01e814302c6236420d414380ce0b3467f86d7028600f40c781fa8287050c03381b1059a33fc36b84a50d8a05cc01e8d0302c600f41898325031e2bc439584190e4a084e1da82e08363050c033803d059a33fc36b81731a06058c189831f031e1cec696803d036200f43b78615074a14b41c6838b04260b4c21483d312ae255417988fc8edf27244e2876e828700f403382cd19fe1b5c0b98d0302c60c4c192818f02862bd2487c30905ad23f621884a307ba1c92465c5bf0b6e09b42ee47598466166210ac52d0715084e17c8313063e0b4a0f3c1651222074a0aec2f905c9052e10a82b10425029e0f382dc80cf1d6405380671ab20b3467f86d702ba1cec34c8d690d3e129436288cb12d214b417382df076a0e2c392839107320e8c20c843115d20c54180814b15c5232e16a831f0dfd019e03380a7059a33fc36b815d15b91d661668cff0dae029c0a1815d15c10c4621e872480cf0c4405388fd007a0b3467f86d700ce26bc4d68313063e1dba033c2cd19fe1b5c01e8313007a0b3467f86d7036235646b48cf50c920c7c487875905ca0f94465818d1ad604cc02d81350282081403380ab14b9232e1a7897911951d66166803d19fe1b5c17187590e55243e6ac89a50edd23f601e82cd19fe1b5c189814312410c46053814317f214b41668cff0dae340c353831115b1232e1a582d3073e0e6419c84a28edf14b41d2838b071a0b4c1e982f308611db60ff8a608ecb10646b7475b874a0b5a3acc4190e491d4611e8598814f050c05387510a5a0b341d28cff0dae0e3420c8315063e0b623a8c2cd0e7634b40b982cd0ea2187467f86d70dfe0c7c45e890f15251d4601e82cd19fe129436b86ff063e22f41018a84814f029c3a2c43d0e891d1e0bd87e48e8b14b46b74743880a0e2a218c4290862128a3a0c39f0719029e0a184cd061e167c2aa80a7059a33fc36b86ff064a2bd239cc2f705a91cbe391873a8e4b14b41c747179b920d62389c1eb0a9d1c3e01e870b859a2332379c36f0a3915f60078a3486ff140425c416d8c961a3a0a1c16d028615f41bf46f1807a1bae16687388d6318a40b146af85f20b5a311c22b0c4515f601e82cd094a3464189818f007a0b3467f8d0302c635a4394841b89a613c21bfc37f059a129468c8ae702bb00f40ae437f86fe00f416681731ad2129467f873b1a0e35346818d2d02c6063c2be861d0d5e106c1708a9f06121baa357c173059a1cec696861d0afa00f467f8d0302c6063c2528d1906fe0f0c20d8a9f117a0c7c189461d827614fa2bec03d059a129468c837f083606c617b81b10625106e0b9803d059a33fc6818163031e133418786f086af064c0b1414382da00f40a182cd094a34640fd432386d60b520a1c143007a0b342528d1906260b342528d4d0d61080e0078d5e82870f0c0b9803d059a050c63084a519fe1cec6a68d030d4e34b40b1819316ae080c1918283894e3722101c173059a33fc35384cd06ae0a0c26c4143878e0ed40b984cd007a0b3438382e502860be42528cff0e7634646818d2d0e5605940b184190486064c10189151772185452f420396ba185452441758cde0ab20b6c6f3040605b40ba857d083618741668d0a8c3b0b3460381ff180e35a46908cf50ca905b6379820302ea15f420d816c883b3444395416d807a0b346b484a519fe247c68c8d4d1a061a9c0b281630dfe090c0c2818d063e05b43578b430e16245a0bac41b007a167c17b86510e0e11ec19c834f0e1e063430e816702c605d41668d69094a191c67a8d1900ba04cc395828503fe081420e824b01f219bc356470f92f21c3a352c18d026515f61da870708360f0c1e382cd094a33fc68c8d030aca00f40b28163048606345a1872b0832246220dc2cd094a33fc39d8d191a061a9c696857d059a129468c86ff063e353435282cd02e635a448f84a51a9a33fc353803d1a0605941218163030a05b468c873b1a5a341c17382f705be106a0b6c20502d915f61da83c3078e1bfc18f857d05a91bfe01e83128afb1c1c0b9803d02c606140b2841b86020c241218173007a0c3c3958419123617bc1aa841b0a4a24545ec8a63178a04ec38a441b86020c1425480090dfd080e38986f30406106c5fa87250afa1c5a392c2cd0e9d1c663a782de8837)))) (q (q (ReplayFast.packedGroup 6 0x1834305861109fa061403782cf19fe340c1ac406f80d6055c47186110c1a182c1ae8cff1a0601bc27e8349030a25fc01c835982ce0ad6121843f0b7501be0ab806b11c60f8c24a849f11d20fac155852514120d746b4869f14160d64501857905860ad403784b7096a04d4173820f0df90f8e0ab806b11c6248c502835d1ad21ca41ac8a031316281c1a18dab032625fa1aec15700d6238c4748a0b055614945048359140615e4308860f11a222b44c5806e86b3055c03588e306b2194446843598c1e184426381351246055c03588e3140a0aac2928a0913be18c433a89a1063305cc38a42ab82ae1c64035c06b02ae04b602183ec80df248c2508a04806700cc6af406b82ae1844305806b12c213f2035c92300de01ac15e82b513c609441248923058a0ad40cc8dd3107212a2057c35d09e501be037806b1246183430582c5057a0ad412880af095205ec40f88330b4620ba057c1570c22182c4b084fd1a1901be03589230c22183416282bd056a01bc36884a902f6094440f886f09a221ca037c06b015e170c03785e1057a0ad412881570c1e183430582ab049227ac2b783190a0213bc4f0812d059e229c21d89de825b184430784c7026a01ac12481f10c62357409689be863301ac2e186110c1a22bc25442ab8b86183443a88dc815f0af415a825100d6183c306860b015e15b4155854d03ae0c644f5824907c6348a18cc60b02ae178439b8319115212a2057c2bd056a0944307860d015e0aac2a681d700d6126c12483e306b1126e24f849513d623ac69289e10ca20faa1f1c60b059e21e42f086e886b301ac3ae863113d61a740e942ab857a0ad4128806b0c16289c6ec85e110f21d72057c3b500d6183c305856f03e202bc6ec89e71a7e28241f189f505963482057c60f0c1615bc15e82b504a21834161854b0a9a08340578157008623ba035c6110c1e01ac4fb82cb0c6219d41558a15098e1314184813512ca26ec4c4853e85570b1416182bd056a26e41ac8923143a0aac51486110c1a0b1416182bd02e605ec4f681ef11e50d6603589f70596248c50e86310c521844305831f12ea00d40bb8163125e061427e8a228557349415e82c5124605ec4c4806b13ee0b2c2528d4d0c621a744f68a0d0c1e182c24f849506b20aac2b183eb145624042ac890286b32834155874c80d701ac3288a1480d70b1416182bd056a27b403583e3141a0b3c155863114521a744b789ed03a207c44a3876280d727b44918a1d02ae0d04511850100d628ac1ac849b0aae15646928a0d059e18c4252869d1a9a158e307860d070623840e8449b86b2248c50e81570682288c28086110c1e22b44558d6909521a7c29384b5141a0b9c4a5856286b328ac4918a1d02ae0d0451185010c22183c5148579115a33fc46c83431b56064c4c2415786b2244c24d815712461b3a24dc6f102ad0d661ac849b02ae248c16282bd0c5a260438b84a702f624244b58821064a25ca38bc717093525ce0ab835900ce25ca460c177127d1d9e14685e48c5b2304307860d0c160b0c15a862d0016129c10688670ade1d9a4c6cd690d3e0dfa4aacd930bc9230624d803f1316255206dc4a70b6e036c2dc462d86b21844307860b05860ad4005862d094e08342b78767103a134443146d38ed219361528070894314045034359924626944898a1d0936055c1ac8a05007a248c4c5860d0c16374c21e85bb13c61b4c121892886b3126c4c58913124628741ac81571246285c4e882cd007a063c4c743599246244c50e81570c22182c3268923134a286c1e3898d076a128424a82c3056a0d6410788c0934b248c24d83e3140a244c50e852902ae00f4305860f0ada0ed44c582cd1ba6263a4d1c22b0802161428386cb0ea523ae28088ea933b050409742ab8c1e183429182aa9227055c48986d1007a0b3467f8d0302ca248c4b549139226055a4cdc2cd1a25265e0d484ef06d2141c2c3807492d307f40e8494f9246253a420c62902c9055e24d89690936265c42089c1069e055a420c99b1402128424a8353108219444fe4841924627fc30885011b5621041ae499b932e0d3c24d4997858a0ad40cb86110c16128424a84fd06b1251e307860b128d18ae01c8d0485e318ac178499591f2347c0e8497b859a12924bcc03900b5253e50d8173136d23fe021831c91c3075c1c885528e33183430588e08d9b010c21d831c82db05b402e4573874e0e2a24dc97b09361b3437886110c160c942b989750c9b193427e4573924625ac4a7449b924633cc4bc860f0c16278c38c83b5093623fc2b685290ae628740f8891e8937248c250849b074a0cc416c471992461c644f946cd92f227bc67986cc923f0924690456393da23e46a586310d3a35a448f81d1132a265c17283b507d2158c515499583ae183c30689951452154c2a683910a460e0c1e38a2a932b27b40f089ba8e5705cc482464d830a00f4166860d0c1618c425286291a32059c326872a931f1834305863111f218a46a581670c9a0e1a38bc4a1092a1c5c4c5c6110c160b1415a834f032e13f24c4c923058a0b0c15e82b5143a05cc4dc493780c224da4b5cdd702e605dc4b54987863e1baa4c0c9230942126c198497b894212541a9448d81f2060c246497985ce248c250849b06620b52397c72f09b5253e01e82cd0c6233fc31486d7129d) (q (ReplayFast.packedGroup 6 0x27d628584c49243341c67a82dd124204ba4f9c4030ae1147626581c70a3927c61e18382938f148c68f875f03a6271c2d449ef838a02124f6c2b30cc127ae28584c8924304d449049e7845e083a4f2c02f005607140a849e389fe13c24f0c6251a7527362e689cd114d277e2e6855093bb00d456149db847635fa0b3c19302cd26de0fe8249136d275e0c78d049397092401c89ca93ab283c2c149b3936615b24e9c72309ad00de01d80371579273e29189ce93a3130c245418383061dda4e7c5890a9d27362db82950bfd0a9e2a8854b04720a9a4e3c5c103ae154227dc13d138d0a7e14f84fb0a7d272e6b08d64939305cc0b149c78c4a256a19dc34d067601ca4e2cd450d49270e01d88cc938310fc18e49bf887e16fa4c4c0391abe26224dec2fd05c926ee14b81969373063469a49b7831e34d24d9c571053614fa20ec41d05c124ee49d80bc9363367c36749af82ee05924d6c011006a05c430949ab806a23324d4c5e90b7d049609e8124934f00d44c74947838a251a08cc029023200ba4d2c1711a39268601a8d5e933f0b2c252498392c234cc4c14999831a343a4b6c501028225b425c498f859623324c5c13b1ac6049a4c4c68f0dc52616324805c930704f44c143879a7a0e1a476c8ed0e2d260e0fe8130930330340a08bf292ff06ec0374717878a0b82305c3c50e2e182a4bec5c10b6d25d609e813b14a125ce0f7896f84e2024a485c26703dd235e11b809291ab0a3c03748c784922cf2462c90b11aa027c46248c39186235c04e88c69187028c05088c292d70a74084496983760212341c6830a81259611e859c92c70f4c172439d873a0e2a31ec63d0e410bfe17f82e492c307844b4495d849205cc094844692b316342b64953863e0c72053c03b014d188e087862280a30034028494f859e07d206ac11101a90a9608782a482db00e40b6449f85e6127a092c01102492466195874c80db098c036410d8c0a0432484c54712311b3e200890882ab1154367415382aa0afc0a94763860a1d8a31bc4010c6d252e2948d7a874314a41d04873854221ca31ac2a10c690c6611f83188897119c22546ab87861aaa4a3c371010524e628584c6926f0acc15f820c925f0f3416f492387fa12b42c2491984e608e42ec84970b39244e0db81968a0f06a4283490984561612482c65b017902fe05f807481ab06d41b480d48b5b142c25489030b5a138a481c50b09f9188e20086229203358449f42a5845610046e140e7854a039a326c64d05591d9e239876691ff197c05d46798cf223de35e83ce8a77116429d412582e20492371c0390dc502960fe80a491eb23d44ae813d12a523d609d8145138523ce0c984f091d727a40f089b2875f00bc04243a987520ebc03948e986560c72223c173088e0592471c36d05c904a6343812891c309dc46ec1b702f1236629485be82db05b40b348d186d60c72453c5250b9a16f243cc459066121d60be882090e712142fd476387320b5a3aec46305b11d3623b831c8e6f118c2ea472b859e350238cc2f709911c5e30c86de8e2b0b9c09a84ca888f000422381d28dfb170c39746e98176196c69346d188e60a3407d46cf84ca171a34fc1d7013106061b8893682fb05f415c81808ca706d41b485068ca312741f54645880a0faa31fc057051203f231bc22b0b0518d624281088c5b102c20182e48c230b8c2b782d508be0b5a307c56b0a3e0df4016460d880e1652305c3c5070517f61b785188b970dc404345c98a6a2f3a25bc29f096d16ee14d85fa8b47104c049456f856a11ec16b840300e5128623a84a08ad70de428f456388be01ca29fc4810bf913ce00f86350c8912de2408938896b08e404a44a388ee11ec1c7443988721c92250c4050579127e19482f500e5126e0df826900dd125601c80068863118c2ec43ed86de13e40de851e87c70de428c43a18bd215b2028c051003e18dc31f42a7880e166a036c455009a135403682a70b910d7623e829b0ad617ea1acc405082602d218cc4150b390b2622c845f07190b161d082c3812e024c11b8d7e80d701ac218424d80d6093215ec06b0ca50ad603585ca855701ac6d9415780d636d2039c06b094501be164806b8c1e184403582ab0a4a01bc167835d00e626c40b9873b02ae34b450884c7098a04d4092800f0612258a0abc06b055614941ac8073143e0d7403782cf02ae24bc18f88ff02ae10fc035407386ba0d6449186110c1e0b1415e817b07da01cc2bc82b5135e14044b58904856b0ad41f680730af20b0c03582ab0a4a0af40f782c5124605ec1ae860f02e6078447b42b587da01cc2bc82bd058a248c0bd835d06b2184430789e5133e1404395407380de0b3c1ae873b1a5a18443078073133e27840b984c7098a04d4092800f06122562039c06f059e055c035860d0c1601cc15a835d00de0b3c39d8d2d0c1e1844263813506320fb40ff899880e7055c03588e900e60f8a1f6c2c300d60aac29282bd03de0b14491817b00de0b3c0ab88e906ba1cec69683590c22183c51089eb129e26dc38a81e1026a23d4263850114250f8e03782cf02ae01ac306860b13c20ad615a8d2086bb248c4d5835d00de248c4f1806b0556149450c82cf1a550d7603581570c1a182c15a435980d6055c1a4834100de0b3c4748d691a0e0d644be891913050d6601c815700d6) (ReplayFast.packedGroup 6 0x120c23d8817016224a44068c6d8aba303e5e88baf03c22fba5f9c37106da1e245d4c01910112e760bc8b7b9016203c3c487ff09ce01242698a3c951f08040fe8a8e96e7299452e813d14bd2cf60a28bb895eb0db41914981930204ec0a28c508f7f006c3df4799802e00743cc4a11900a007442c4a09900a028440649299252217c04e87f29253027c05087ea896b0ecc25a491d80c236ea48dcbb317820f0c5db44b5847e12d2239c7b302561eda123c24708e609240c1c0f90306178a46bc47108e6228a3d5c537044a160a348c03d059a120c23d869112360d4446b80b7175e2fb40c787aa91af11dc241847b11ad246e23b848308f6246c46b80b692371a4401e82cd16762ebc0c687aa91af00240a580b30462083c14780e28e2f0a3c48d469188f6120c23b809b02962474348871711ae2dcc64489010696090c0cd816d107a028c41b4717831a063c5bd834b17391a4648e809b0296129c23d8477071e120c34881fd11ae217c0c683c517191a4648e84a708f611dc1c78483007a2dcc4808c9d031a090c3488716923b129c23d8477071e120c01e8351123a24a44808c9d1946090c38b818f0d2124a648e83510136052c253847b08ee0e3c24181fd11ae217c0c783c519c924761a88491014a0cec2418477191233140c788d69203002407148d7807a00240fe89290486038a413c00905222aba2f3c1830bcd1d0e2538742873b129c1ce4815818601ca3a1c40b0e851f5619c80728f9f02cc48e80b68f57137c56b4769975e1c3c0088ad68ba70f74039453b8276003c59e44df82e2004448044c18982054a261c37306ea131222bc153082608ec5084443901e204c2568808859313d429f40a581da0292149c26902f102960528499091e286c04b427784ee137c0e1817a821b002450440e7836e066205cc26919dd029633b832f0172039c0b980a501da115c14984a718ea152c049853115f20b2408682d70986009c0a942c9827604f451e890f1659043640a810d0f9d02e60528677094e0b2457080b9014a2b6a05cc2cf03ae19dc22b844318da14ea052cc7501da129c14984570a9608e433b84430a76099c04984590b6e0a54037824301ce0b242e981d7091e05dc0b880a517f22fcc1678d22814b002406f80ef01721da46078c31059e074c34a869b1b221eac0528ba88f5703fc0608b4b15ea29e23b4c4a70b6e14c4272850d039206f40e389cd0ace1f54022810d0f55110e00480ed0cee11642e780e081cf19dc22c80ed08ae14c414985d3105e110c07345cf8012173a221c5d3052620bc07687d104ca115c29884430b3e1b4c0aa40e78012039c40f85cf84ce2822073c8270fa216940aa80e70ed1115e0768c75012608dc0f782670012115c070445b96660924585429398ea09cc233829311ae07ba149c45b0012119c2e780df052603823eac7cf0fae04ac3ea45cf88b6173c139846718f133ce013814e99e30114023882099df33bc0be45d384de05f40bc82bf038607bc2e9832f09c533be27181c302f131e6004825101c131d624c848f143531b61218d2298d318b44994ab1950e2ac40ff8a9498c708a4257858498c3103404c4c5d836a01d2629c3a502293106471847700e530e607f80b2955f037c1358250885710ac0394a77955e29dc0f08a94935314a44d44c2b86d630a618082d4983f11ec16a836b0ac5304e20183ea9823107c4cd4a2b831a05b208ac1150715221e0978d5505c1045608a8886926b045449a4563822a158a50dc1151455282e08a8a1a8c23045450545e1822a178213ac11504e90cee08a833a875304541d444a1822a12822b7c1150c21126e08a849a893f04542b742c1822a127a035c11500d5093608a824c857b045415e42b5822a0ad2155c11505550aee08a8dc680e70454039406f822a01ba08bc32b05b1045616082bb022e04540488093076607ba5ecc18d1a2a1b8a5d1c2cf11991b861e286e096c3193c07a4123827a048a59ec2cb0c4b18940974af5801a00ca352c6a51ac92b7619582d48cf7016c33d812e953f100454bc22b0b0623fe47f8754950b13e40cc4a83831a35aa352ccf70d4928d60c6812e94570eac1d880728d271034349475988221d6238ec40d07151ace359871c94531024207838a944f07140434a238ae217ea178c3fd003612cc17880748f6b120c084468594461ed4005414982921a143ab47b58f6a05643db4a238f7a002a4e7c08b05ad25fe147820c926b0a5c4bf48d58fca002a3f6c7ed00150df6232833081070df404148c58532279a13ac27500de06fc0e080288e7f0a2407d45e1845a23522d5c73f0bc216aa23ac3a7071a149c1c589cf08ea284c1f748c391862312396c36f09f224d22d5c5ab0ebe1cb250fc255143d28861be851e943f08844984a1d818202ca041c1c901050e36293838c94370a5c0de806e943310442ca4a178a4a15442a584110472166a50ac50b140f139c2718277111711842ec4887940e0b5a43ac88b10ea13444434a138d26153a508c4c5038e053a506c299041d282e4688dc69413094414980de940f0b64250838c8ac70b5c16a84030ac528160c6819318d1280e32780fa94030e444a7441d80761072370c2cf0dc1035630480d49383010c4e0417f84ee05fa4ffc5cd0b6d278e23d85749243278c49049fd8b9a13a24fbc1ff0d49))) (q (ReplayFast.packedGroup 6 0x1fbc447818391ae0a340c1442d89a61354457426f8fca1fec03687cc849b182430388aa847300241ad874d033d07b629285cd0a96277c11c81ed04de09342e684e30a4a152c21685910be6149405284a88be70dac68a82bb074517c6147820e8a8f1e645b9442d8b9a10b450b84ea8a2b015c5c8442d8a4a17342a5858b09c610b42f584a9014a344a289c0ef076a24a405187ba885b14942e6854b0b16138c1d1842d1a29070e0e1851e849b173429281c3049a01bc2de85b90be217cc2f6842d0a2a1274289859a8a2b307428f450d878e081442f41ed93fa173427283750a4a152c4ef8239095202940f683a3114e0a54133806f0a2a14342a380730b1627322a3c4910a8d07b629284a9014a27f42e684e506ea152c0f685b911ff10dc06c8073082a024a0f6c52513fa173427283750a96277c11c847900e616442c588ff0be214340f6806e91ff27b428f4509886e01ca1b2c1af06ca1422367c6cf080223fa69dc43300e5318655d817716951a0e0f086831a5126361958db115b924661958919163d20462b385ba87c7140417383e31022263258fc2d905aa0db450d48e785f2239a545c1b9052e06624a4c039139123c619f83331436340416082d88edf107c47847058922125c4a445f782221c122cac48301c5151e2f585ef0b360afc28f447f85321a4a054c0a9053309cc2a340a98b2a08cc05284a70d26166c6368073012a025c2fb876f08fe15d4054829904191dbe11986930b3631b404b8279012a167454580a500e60d2c16c82d709ba1dbc18685db0566030415a820d12952a2e04b82790012147c28c82b30b9a09440ab80e28bef09e400485eb08f212142fb8dcc945f071c0a843f9945e28ec09e8a3083f7180c0fd423f882a08fc2cd436186c211341fc49099212278c5454909827604f455645959212361c2ca49098b2a2424254852306322c7c15b827918c2167258fc3191212176423084670131165e58f817315bd16562ca85970a8612a22cac2bf0a42137425485431432165420682d292ab180c1408955143d151e11c854703dd34d614685e2886b10d453449ff864e01ca4efc52513bd0e8e29289fe825b04b4629438d87460e32699c3dd1a630e7c0394d2f8a4e314a4b4c2d905ae0dcc1984967818202c23eac34b0fa9239e60f815c8d870dc44b442e187861b0c17089670a6e239a693c4190839079e000824903cd261e01d898705b1349624e8d969a3b1b1468c80a6855b06ac12e82ac8937087405080ba85230a4424d45e184ce178268ac4771a270dac0394d1188221662615c47b0ac50f2e17f890f0796100c22f847b185601ca4f9c40d13e51c4e15782b9032d059e01c81668b2714942c983ad0e25343e3838d0d85ee307a4b4c06112d114160f0801102e21412684c1b91b72053a359c22d041e0abc0f7407f838a01fa29ec5790a7a1acc25d4d0185aa0b5c1b58a1a92e725cc04a4ce385720afc0f740eb8182024c04a80eb019e07bc11680b0937b0f644de4c3399c607846194cfd91c60aea5ffc46f17fd29762378a5c99f7250c32b4cf9838e08bc0374cf78bd213f2488c60504fe2442677c023019912d620282e30969339602f8634829312bc0a48c62944f08ec0a7419d855e0ae40ce48e1873e0b62386c4e311c2139a11ecd490e3208f438687068ca711e422045878ca6161c51345738a4e15ca1fcc3f91b3931e625e848a98df0c1416b4c6d8a8a167262ec58d00e51ade2cf86b6983b164403946b78d6e108a5ffc5570bc52e762a285988ebf0adc3af407580ae069c03a47ab813a087405e43fb87f61eaa33cc38108d219e258ac23f082a35fa546c415047e166252ec55d0bc5289e1b48c5c8acb289c2b28c1c944f05cc0b88b1491d3193c3e548c389ca0dac6d447cb813e02f23dfc36b02ad1d7e15c814e8e3728145ad46a7883e345a2d4cd1f1a961d7c0e983850a7216a21bfc50106fe1364353871a8e9f23a41558adc8b1f0e6403944b586da0c32249c2cb0e9e106a203c371144d08ce11e8239046608fc25384b5080e1efc249849108ee120c240847b151a0e3c2ba85950b1e1f2c3dd8a11097a230a3e5c4a70aea1f2c49487b101461f0a3e5ca5d173a005c3dc87cb18da1f0a5cec7af0f4231b43c94a5d8026029415f891d010a0cec52e813b02562ebc422855d1079297648d8b9f17622efc492c1e11099230e00984a70aea029415f87bb10d2217c4318929002e1e5448e8085124a20dc19d84ef123604ec5d5458f8f7e124425a82330902129c23d85750b2a08fc5468483047a08e42c78309005d163e52e876d0b1e230c52f4a5d8f76211c4948a5c94d310441b680728f7f029463c8af500e51e663cc87bf0f011db6534876d14d51a160048684951b02c423f80b494d32a3c1028a9888e711cc3dd44f789ee06624f1cc6f028a2ffa2c7ca81151a07845374407880e163c11c823d100612d4119823f173a278a203cce5047208f440184b5046608fc2038411005e29a25cec49d06da0dbc26485948b1f339411c823d100608fc25a8233056e0afc2c789e306e20dbc1b58029173929a63d980b51412297652e8a6103c229a2672c23d047e1ecc5f98c79047208f4401823f046612d44f14cc583fe31d65e283c31791278e0528073094e0aec4f18c7498f308e43494c758f66201405280730576) (q (ReplayFast.packedGroup 6 0xa3469a87750eee19bc09b8513011a211c36889b90471093e04580de8473015460181d903ba093c49681a10312065c41b41b583b207740fd41378296060c43440e9817202a40f88285016e03a445180a3178207cc0da824311460e4446b80f9062219a43358be51bba367c11c85310522151409b88b68523129c2cf85b7117203640aa87e084732ebc2538bef181e2514341841912f906d60048877039a23bc42a40e98b3e03a40c1413787ea160a074c09d014607f43e18c03011a21340f083b318f502e6054859f0fe61ff4074814b0fd60a1c52e87730cb602e43d883f7093502e605487fd01721fc407481b508461fcc2cf814b0fd60a1c52e87770aba180c253840f011a1fa410c813703fa0c3c60189d918ca07840ee83fb047224b42db83a3034205ac1368746826f052c3f5821913222f045d781dd125a061c0b581370fce1f943f1823b05210c3e3f9814b0fd615740fe83c518060c3c0f083a70471108e3f9814b0fd615745e889290f62103c1cb8c89078a0c44187439798b2029447180730d220cfc64941b58fe6167c3fe80a901d2052c3f5828714ba1ddc2ae80b90fe2180c25380090b721fb41cb89290f6202343f48255043207344f48c59182a24b40d0816b026e1f943f18277144e00843fb81b50f0d0fee0528c40872f00243f6814b0fd62f440e688ef0fd103a605c87f10ffa180c3f9846f0152129c004859f01361f3c05b80b30fce07c4118840f051617c42dc85bf0fda2e7420c87f90aae0fd45ff87730eee367c35e83cf01d231640c7815919461f9418ec27709f903a61c286e50d3a074411282550b0623ac0f0892d030e300a05cc7fd0fe602a42538391071603a405c85bf0fea0e04187814b06331c042f8430f8fe602dc3f5855d193a0ab663581fd17c903a63fe87f30152129c2cf85b90ff603a411985f1016e1fac143855d14ba1dc43b98ddd0cb60ab4298853912161fa2156c5f10fd61fec1f98391094e08e42a881550f9a022424d87b081d31fec1c887f3094e152c3fc85330aae03a411c8717016d08e66528c7b02962fbc0fe87ea81d302cc3d8814b12522fba05cc7f307e61ff405480090b3e16cc3f6828101721fe42ab8bff0ee21dcc6cd8d9f0cb60fec3f480e901661ec40a58929045602ea074c273046e02240f787cd0a6211441cb40b98ffa00242d987ed0fe602a411980e90aba02e43f540e985321fa400485b30fda129c1c8838b0fe602a407480b70fd607345e88c9d12520f143d88c89038308fc17f8b1481d300242d987ed046602a405cc14b041e1f3c05982af05661f9c54685cd02f605643f240a9894e00242cf85550aea368c11980b9053202a43f987fd08de180c07487f107e607042d987ed0502178c3ba869308ee029468a80730fde0d7c1b8844d0bee1e1a0e0c3f30ffa11bc253859f0b7e1fd4147844507020834211809b11ee1bda074c0a90ffa1fcc23780b91b4608cc25385750aaa002407485bf051e083406f808b016503a6206860305321fa405280090b3e16cc23b8d150fda01cc3f7828104aa0dbc1b885e30fee1e1c3b88777036a04446bb892d01d2088c3e6808b0f6102a605c8da30466129c2ba8555014a167c0548297041a026c059841504720704156847714d201cc1b7830f03062262187c0b3082a08cc63684c9143a06e40a742ad8aaa129c2ba8da3046602e40548297041a02cc20a82390382026c004859f01be060c18e4239852e083404d80a5094e167c1af807308ee16fc13689351416060c45983690f5d070625385751b4608cc0548297041a026c08580b90aaa167c0e085bf04da282c0c188a3115222cc1f984450c1219e20e0c4a71b4615d411980a9052e083405984150136235c08580b90aaa02942cf85b308ee3454039836f030617cc4518877116611341f9827f0c121232054cda3017208cc2538575014a02a415785d104da08342df80b308ee105418c8a6900e60dbc26480c10ebd02a646b80b91b4608cc25385750aaa00242cf84e1015207042d9828f041a01bc06f809b016610d40c188a9108a205c14481c501f20194334819f0d720c3c2128445063907066d180b909c2029425380090b7e11dc53482e508fe01cc1b88065087e067a07bc451089a1f62054cda3014a129c2ba82330152026c106828f0b7e11dc53480b90646368c05284a70b7e11dc14c81c08153002421a8da30172138411c806506e2015414c8233094e15d42aa80a50b3e02a407b88d908ee0706349807281ef235c085828f00de07040c180f710aa211445988330cde08841448609055902a61b880a9039216340378073051e11dc46c44e1814a33dc1b780a90b12142c2ee443591ae368c11984a70aea155405280090b3e0b6c1728a6908ee16fc147820d01be02cc0c188a3108a0a2407c866b0d7a0f441f9831d8116226211ccda3017208e40528009033e138418e843505a9138646b810b1b4602e414c85550b3e060c42a884511660884144860901f219bc1568833097b13840be4239814a0dbc0548589097a177417284dd0471223e41a8801111e06cc0d5883f04ee2062447c839143e20023a6c83304df056442240b99b4608cc2538575014a16e42db828f041a02cc20a8d15094e15d46d182330b720a3c106809b0b6e15542cf80b901b217cc137818310661f8403688b88be7) (ReplayFast.packedGroup 6 0x5ee0a5831d061e04dc2ae815703ae01dc298824311ae129c2cf85b70aa2219c15e840d034614c42b9817a834719a46ee815501b21f5a0bdc39108321574146814b0b3e068c6ee872b02f60ef41dd8bd28347052c0aa87d70116144c48d86a501f905ee2ae8603021619640bd867108aa1f5c04587bb0446114a0bdc0a506be14220abc55d0c06090c18e830f0466235c08580a5094e167c42381cf12160a642a486970a6216dc433885d1a060af422783f302ae19c41af88fe82af0fcc2278ddd1b3617141ca84470af504de0a5831d061e08cc253886903fe080409b885512160a642a485b707160af448d4137973e08cc0eb81e1177e15cc349891b0e0e166a04bc0e9015200840a5831d061e023425385b90532025c4348877039a215204bc0e9015200840a5831d061e129c2df85b9053202e446b810b0c06157403b85310a8a21743498097026e0db40ab4137814a21641b08d1510b501de11986930b31008607480b911ae02a4253859f01361f3c05b80b3046217c410785b904f60abc15981370b9a05ec137823f0632008414c80771091008618c810b03ae01dc41c881f034609740d6876703f61dd4110866f100e18fc0a780210f2d06b641c84ed09de1bcc43740778c0612ac08580f90cda199c337862f0d961dd42f28321111e20640a78cf3004212fc009883b0f2220fc1b281ad06ce05dc03b432189da056427786f310510c663a6887684df0e1418c855704de21da18cc87102b2210a09bc0a9016e02cc118820f056609ec2f887cf013603a405c88d702162a3435983a7143a053c18c86030aae21c4421813710250c660858877108a22dc40b8607026f06944a18a1e811b03a405c88d7021602a42cf8137011a0f0c18c87cf016e02cc0f882310be2083c15782b306420e5c3598311143a0e8a1d3c8550aae21421d1cc4f1816053c54983a30276205a1d1c55710e2210c4098851031e061c4aa4397815202e408588d701d204dc04683190f9e02cc05b81f1046217c410782af05660c8425385b9078617340bd8385072e15cc64c439782e615cc60543859066155c4164321894e16e41e182cb0b3e10545468299173a17341c58c9902f6302c62781731066207c40c881b031e061c4aa863286330f0c1e684a702962f2418e838b061e103411985730b31023609b80e9017202a405284a70632052c04682e5063a0c3c11982bd1a2229a40e085b70b9a0cfc2898bcb00ce2f1a18ec5570ab621a2187c8b70aba2192046c14b094e2f1418783c70a2621a4640855707162194046823f08ea2a3218cc13701d202a425387cf016e02cc11885f1041e16e42df82af05660e8c6038319108a155c4218a8d0b9a32140bd817310310c6662680a5031e06346438b6906a20cf440a413781d202a4253813706321f3c05b80b3107a08c42f885b90b7e21b41d18c4d02b2063c412831d190d0c6645184a70296217c2ac830f113e0b9415e82330822122c2db8b9d05fe0a644a6430f978a081462642bd85ca10441fd42ad82f2209211cc5310a8a152404588a1109a1f7410c825f0d420552112c0c30165060e0088aee826f1df468540e9815203a405c8183026e02dc5e880a312521f0c0da839719120c444768c9c836b103c20982d6830703a40548137016e2f4405c885f0a260c4464e83c519120b94209839682eb022c3eb4137815203a405c859f029602cc118820f04f617c404d88d70012060c07c80dd10ee19a404486a910aa095412540e9817202a40748175036a0a4412184a70716235c2cf814b026e21a442e885f0a2634d43ba866f0da208941e2838110c20e8c4dc8c64844b26e463541b58172235c2cf80a901d205d412181f1016e089405188a31a6a1dd433781fd1806129c1c582ad050a042c36881b500222bfa0dac039059e187c39e8d1f032606240da81d2844b129c1c582ad0b3e07540c1843f114622641c088a883b31a445ef41758152129c05c817503e202dc2df800901ba10fc0ec886d014607520ecc1cd03aa027405187c3011221320eac76917bd05d611280a902ea03a425385bf071608e421b84a5057a26845914175815203a425385bf044a0c3c1c58239017200f418c83851abe19fc347869b0e4e07440ea81d9136a09fc12a84a70b72170446b83210b9a31240ed865502e90e8e172841307f505d601e810b131205d40b1432195d6081c62141d991ae129c2df8419007a357c34d81d504fe074412a81d70e4e1a3c33f85b90b82042c2cf81d903c20c841d181ed142605f459883fb02e2330441986e103050e8e0858a25166a05c449f898902eb061c0ba873e864300f40b98d391392136c26b8941030e0c846ba43858152129c07485bf083216e42e08c0315fe141463d81ed18ee081c19289710e4d0c6621b82bd86322bac00682bd14f90c66008800f14820af616c82d7060e0af2187c4a70716334401e8419133508e616782cd19a1089625389be81d302e40748239044a21a442f8857048e144c004808b01b9089625382390b7e10642dc80e9072202e4054859f0296026c3e780b30462103c1078b9d04f6235c085818301f2228c4228877116e19ac333860707ea367c35e83cf070a1b9434e81d104aa08944988583030e07846014239815208e4148c319016d08e612180e90172235c08580a90b3e052c434885f0c06))))) (q (q (q (ReplayFast.packedGroup 6 0x2a428b84c68153025c0c6819313c5025e04b8141028a2cfa03dc00900f6019204bcb4902762d72047c2b9107a1fcc0048cf9038a06fc0a9889d0f42019441284c300ae221427384d300922b22046c2b9107a238c0f887f30012023409a8cf9038a054c3d08065098a015c1738a4901e22932046c83d06de203444f889d098e12bc556818f150d01f61af81f1030a066c5458199037606f402a836d101a06843d0889d10fa08a417883fd00361cc40a44079943a01de3f98021014a129c004807710da025c04685eb0bda17a4106885f0ae2023c04e87c3082a2c5403980a90012039c62a807d033220f40c98b5500f2019203ecc55001201f405c8065107a064c5aa40e78fe602743e1800901ce066441e812b031a063c40682c716e1039e004807d017220f4032818d031e2dc205cc07d03720db4016408f812e008404685ed041a217c2f487f300ee21b413f808f17422ec45e6818f107a066407381b9037606f4412880d0f4222740b9816f043604f406a408f80ee21b4253808d012e00842f6820d0ae2217c0e6884d053222842de82bd0fe600242cf80b903e60374085827103de01bc0478531034222442278910817310645d983111aa62eda046c09700ee21b43f9810b004200242cf814b10be023444f89010b5e228405c80e9039a213406e843f04e202240f787c3011e14c410e889103da0754227817d03fe2444412816b173d03a62cf8077011a227c01089010b5e02e443688a104b60af43f98bc5083209fc2cf824b087e1ab45e3866f083a03d205cc86d1142096c0a5885f0fe6129c04e87c3151a14c405c82391122154422780890b8e1b4c3ee40b98fe6052c42f809d0f8621b400480a9839a213404480dc811b025c03b8021001202a404685af01c502362bb814b10be21b425388a1017221342a681cd0a6a023205cc577001202e2054c577012e01dc0108009120216bc07480b9114215dc25380a9109903a60a5885f10da00240e6884d017303742538271120e07ba04bc7f300ee21b413f810b00420ac415f82b7042e08cc44f80970f8602e4426822d046a24a440680fb01d2095c15640fb834a06cc41e84f7113903a620086070dd102e604b87c30466227c30382bf05621fcc03b886d04fe008412a80b9029608bc2aa85e9101a066441e81a5054a12ac25784b3113a15ac43e40b983ae025c3e18233113e01dc4368021094e217c49481cd120216bc45080a98a9a172204bc233113e01dc4368021094e08c411b885f0ae221340e689010b5e22842a68535179e023662b8205194901de01085b1114201dc04b80a912521f0c05c8233046e023205cc077004216c44508097015224a43e185310b6a0024485884d0a72093c448409780ee1fcc01082950b6a226c23685b1114211242cf80b9113e08cc106885f12520a143e180e9109a097c10c809681d3002404480de817301dc3f98021052a16d444d846d0b622284224859f0172217c4948285043e1f0c074809704be099442680890fb9025e302810b0b8e1d843b58667125a03ec0d080550312025a074c605021608dc11d884d101a097c2e387610ed6199c49680fb034a06ac02a883d1226209205cc5b11142181414a810b029624dc106822f0aaa17a42f08199042e08c4406884d107a1f0c12f8289034a283c31b40a9829624dc2b385e1011b227c29a884c80ef1fcc01085b5113616c4450808d0152217c2988077050a11b4224859f01f219a43358ddd0d721a8c2e385c5084a0aa40338208815300843f9808d10be01dc2d888a10b6a00245e780a9109a242c119889f01be14cc047889081532f3c2da8bb10b622284121877d014a00240eb8535113e1a4c11985990c2217a45e38bcd007a275a046c5b5113616c44508449052a042c253859f029624dc10685670bd217840cc8217113e21342a6883d0a6a097c14480e9177d01de14281f10b6a226c2d888a10892129c1c7829502161df42cf808d00ee07cc05480b9109a303c12f85e901d2078429c81f5174903a630285c717d61dac0c7892d107a06840cc40b9894e242c1198237046a15c444f87c3101a2ebc09e86ce815311b44508449048614c405480f903a619a434b8ddd0d72340c2e3842504c600f40b240a98a622284302810b094e075c12f854d0b8e08cc3b0876b0cce24b407e81a1030e015404bc06f0e2620f203bc4a70b6a0e3c2d8824317822e7c5db85710466025c03b81d71402154204bcb9f177e242c492408d894e16d41c785b11142090c0ff8b9f176e02345df81e11a52213434d890b1a9a08cc1c18533113d023625385b5071e2edc5cf85b10486029403b81d70aa215341c8840d070633f436f8619176501de0e9869b0d2e35346818383088e0e440f68bba8043129c05480e9011a008445180770296217c0ff82010ab2227c1198097109a0a642dc85b70486242c20c854907162edc1c381d2812f052c42f820103fe2e7c3be84a7039a21b40f08bbf0ae62edc04b85b70832188204bcb9f001217042d985cd1776019c0b98bb512a61cba03bc0b90042228c14688d70152129c2cf809b0f9e02dc059883d046217c42dc886d02b203e4412866f04ee1dd444e84ef0bc9008604680e90172235c054802102960c741878097026e15740ab81d700ee14c40bd85b30a8a218442e83f30702111435b86e70729) (q (ReplayFast.packedGroup 6 0x6cc11a8af50042029424280731b7a008424282b1094e08cc11785710bfe02d431a80db13ea017c0d14075816a01d206dc0db056e008405282190bba06aa10cc0db004207cc57a8021014a121410c40758f6620144068a0900e9052605a863500aa0d3c27684a70ae2131c67280290292062210dc89f095e227210cc59300e507260e4880a81b7036c10bc22d012107ae2538485020615b40a540db9b0608cc15b8021014a090410b848501b607ac2ee421795ea286c0494209811a02a20d9c1f3012106b60d981ad104107d614c809083e7129c06980d10b7d05ae1b68371005a05aa0e9c1d3061e227a0e9c31d1146156442f41cf839e22ac2588880839f12bc259887e8393203c26987fe835b06cc0d687d0837f05cc57041b3837e01140d941bf8f0601243ec41bb8f2a07343cb41ab894e06aa0d9c1ad0f3501de09a802d099206cc0cc86b500ee1e6a0ccc42d033106ce57c8ae5027628f20d6ccf1009a1e3209bc265026d06ae06980d10b79068e11d802b02a5066641484cf105d0646050807482d71ecc5f9836b16f50526054807b0292055c432816b10c5062605a87a10f2a1e243c080a100f5061e287836d098905ee3eb813710cd05ae2578c71187a04ec2c3415783fa305409e8ca082ab32241e28c9c8293026c28683cd011a306c65b813d100904de0aa84550da503f641b80a30fcd03ee5de8bab0276299a07acb93031a20da078cc03028a31c2074c80501461f8a073cbc1031a2cea05ec00906e20192010caf5004101de00d83f880d70dac1b784e2804301ac03b80210177103c16b40a9923602a463283c518d5008605e802081530f1c1e68c5a811b07fc1028c7480ef01ac01080a508260aea03ac91b198a0752035c021014a01ac03a82e505f633f203ac0a9004201dc035808d095601d403c80b70176132c07380f107ea03a2078c0e7015201ac05d84c5004201dc046807500f202dc07d80f101ea246a07dc0a900d602ec262802100ee023403a8079016e2f4463a80f5887213d448b40f183fe12dc27a8843031e2fb2074c1350ab6087c5e88bc10b0a07e43a586670d9e1ec423880fd01d200e40c6867a81cf01dc3dd80a910ca08ac03a83f70fd611c405d806b099613140e38021011a01e405e8491096e13d441b85ff06b60a241588055029e03f400989050cd502f605282ba8177008403580a5017611e405e8072817701dc010806b011a02a405280090176184405ec40b18dd02ee0528009057612dc240891709ea0d54205830b098e019404a8235038a053a05ccbe503fe2f22054c02100d6029415d8233013f10342c88972811b029425385eb18ba15c2035c07700420294253806b046602342f5808f80e6162c4f98972811b08cc245859b00fb103416b406b80ea01dc03c80b7094e15c4046806b02a620143f188130f660a141fa855b043e29ac5e08baf00fa195c05d407d88e2199c37680fd07a200e40c6853a80d7129c03b857100ea01e405b806b00fa0b94188891a80d7008403584811a0101ae25380770ae202dc03a807901522f9c5e8808d013e004c010806b01722f945ed83b7077e023c40287e30f6607cc07387ca811f0efc1db82e70026009404781f301ea1fe43d880bd0cbe1d542c1853103c203c43f440f5877e0edc07a84bb12be1c7a07ac1f301ce1f2c3c080e90cd6367c2c1853103c21ee4078c23519c60542074c63f096e1eda073c1f919f5023e3f587bb10ca023c11588e88153004c04684a700ee15c403a8079016e0084054806b017231d40ff87eb0f762194402847107ee08ac3e580250c9e023a05cc0a505fa33f2035c7250e8601aa054c077011a027c03a8079016e0084172802f005607140a8823501522f141e18bc90e4a0e7403540a983fe1eec4328859108e078417684ad10c613d4510409f8026129c2b8807500f202dc0108baf17422e9c0ff87eb0f762194402847107ee08ac3e585790cae2eb4333808f038a00940a882e5046a15ec2a68ba50b5e1c92047c7eb0f2a18fc25b8836811b129c03b857100ea01e405b8021026a01ec014802f00fa02345d78ba1174e07fc43284af10c6072427a860e811b04d405b807900f600bc2538571027a2f9c04782fd0e8602345ea408f814a129c67e8bd518a602361e18be080fb01dc05b80750042029403e8cfd00e6246c23c872480fb0bf43a1891a80f72dcc047807a80f3144c49487b080ef01d401080a5053601dc15f8217046608bc11682310166052c2aa85eb0bd201cc0cc80791b7a132a03cc3f10a3e01e403e8dbd005d01f603e8909011a2dcc047c13b1679023647a824d011a06940c78191011e027c3fc87e90fee12bc62881dd0549023e12687b90f921f1c2578c6318a21d5c0ee892c811b1f9c04f87b680fb01ec046809f0ff21f9c03e87f6811b1f243e387b700fb12bc61d818f17f501ee5b98b9f02822e9a03cc7e30f66027c3d988130d9e36f4221407780420a6c052820d041e02cc2f5881480eb00840528077016e02cc14d8231041e17ac03a822500e501d60108077016e0a6c0598231041e17a403c87f30536083c2aa8567113e01f441e828906be181c085807b00de053c129880d045203ec313892d0c5e1d5c0468075113a248c1b6887c80eb28842b587a110fa006c03a408d89960de4263407b907a0234047880d00f6) (ReplayFast.packedGroup 6 0x9ce2bc88b4824f0b3416582cf1a1e32a204bc2cd05960b3c6548d0d059a0b3c1658ca905c60b3c166809719a233240248ccb03d6334c2758ccf0c1a02662e18579116a1754230837a812f0b3416582cf1952026417d82cd059e02646648135154613ac16682cf059632a41f382e705e60ea404b82d90a46118c2a585510aee075c25d87210cea049a04cc04903d60b3416582cf19520f9c1eb896506c2332c6698ccf0b86332419c8ccd0bfa140445688b10baa175c24c82730132213a19cc2cd05960b3c65483390add0dee23182d281330b3416582cf1952025c0248ccb03d6334c2e181d70a6e02641bd84ad11621184449437b9106118443d4099859a0b2c1678ca9012e0fa41f382f9019a286c04c8467112d0d8616682cf1996334c66785c319920b2c65482bf056e08d42eb8853116a14dc44b88fd116214046668339143507ae0f583610add0d9616782cd031e319a1b0c1eb05e60c8a1abc2f306d60b4a04bc3e7012d07ae1ab81eb06c10d5e1b0852d06ae097c02488cb087a0d8600b8361091e125c6c383ea86c30b2c16782cd195210fc024835704be232c294847b0ca2127a1aec30300e50d5e23e82ed0e8a304c32282d684570ca44ff41eb8a5a10a43a0404984560124197832d03d5049e0938c24809311ec58f404780920114023882280931f6c02487d2868f0b341678b1d154601a45be434585c62b72190c35d10e602c218ec94f0df6124a18cc52b18a50486471812105c90bee17c84ea82b735ac39d815b11a5098e217826284231a1c2af414784922662090c2fb00e501c620080710422198c0a389b0819f048469140c1827a2a0a048c0c10d6200bc0e28151046a033c0484311831a2672187c1ff04921a92178c3b51a4d0bb600b8d8683cf07840f342c79002002a15ec3ff07ee2392157c37701010ab601c818d0c4900fe01f8abc855315e42b042a590e60374071845d0ca50a861a3807285330bd44b1428d926e26ea13ec34500e509ee0078011146509de166820312f5079e0b981e712b909c639484f084af07fc12b426f8282256a132c51d0989098e213807284bf005c6db425d807606543404257801e262a129c511098d049e0a2800f024d081601a84de81b70fcc06d416b86de05aa0abc20502ad093e1658d0a848300f44e4423f87ee1f2a11cc705046108de01c8356837b06f4542423188b23452012c37b004a27ba097c18d025e35f437f41cf805627940e784f9098908ae2488405093a158a112c21d04562192111cc6102e205cc5644219864601ca085c10b021e1ec20f9c81d0236211a0f5c47b00e5073e030819a802f029400b82b505aa005c05282b506d630aa0e5c18d14a1071e0e78442812f0f5c039401b8012019401684c90b3a071c4ab81cf012e064c41a883b0f22006c53b4097812e29420e3c4c9005a071c0e789091875071e264800900ca1f8c3c48801088614520dacae51616078459741ab898a068a0c8c7b3153e204a0bdc865096621620acc39d00e505264528895088a227c2348381079e0e546cd86ee810f053c0a981c7098901b62c0822b127500862068220802f008400b806d0356021c25e8b1e802f052457a80a5010e01cc0ac801700da0eb46c2809082b3024c0a4caf5014a021c0da807280db2bd4052808700e601b40618159010e008403680ff15ea05241ad8101014a01cc00b80b5041e032c1d0414982b22bd40528087029201ca036c15915ea0294043807300da0526172862d0b4501b657a80a5010e01cc0a4841300d905260e5806d82b20c4457a80a5010e01cc00b8021094e00242cf8091012610341d6819103de242c50682af04a609cc07081090b72198402f806309ea0524461817b00da06b40f541cb95ea029404380bb00e5064600b84a71b4617b4106857082b32bd4052808700e6005c01084a703e60864150806f02b2105440a820d021215c42ff84f503960326064845682b300840f980d101a62bd4052808700e60564634822282b32bd4052808700e608c42058411004207cc1508017043201bc0d080d101a60c4425380ff00be018c10685710bfe0d241a784f50292093434282250322209443681591079089642f881d10ae20dc43188610f2a217412b827d08d211141b4862283d707ac054411182220892118c02103e60a8400b821900de06ac06880d315ea0294043807305ca088c07f805f041a00ac118841705320252118c2a1094e10344f985ff09ea13140a981ca844b043c3c04223810e005c57a802106b618d44d48a0d0169072e02f8063039508862c58972843309e40d541eb811a2b5c0fe8b0c80db1f74450882500da22120d9c1fd02a905ee433817b0a66286c42e4149908621c40ac882c81b7111433c40cb881a024a043c4830041005e00b8af50042029424180cb00e501d63cc878917521eca00bc21915ea008405280170816120c039401783d608b405a84a7046615c410c81b30622036c15f82b115ea0084052809303e606ac24285ff0c6a01cc276893900aa0d241a7807505b20c1c26e8087029206243e1821b113a005c2c341eb843206cc1198af50042029412081eb1b7a01ca10fc18d1001086606d821915ea008408180ff05ca2b741aa421984662bd401080a5043212140398a1b082d08661588af5004207cc3da8093020e286a0d9c021046a))) (q (ReplayFast.packedGroup 6 0x132c00b8049038e294454381479566051c532419989ce066443a421190761edc00c879083bb132c017833d06de0dc40e3807503b907ae42c88050962218a0eec017150e2a545598a65136e2ab20dbc01706de13d428f82b3059106be50887ba83031db40c08a80833b13d42fc41818eda2a3c52f417f82f225fa04ec285013a2d843d5417780c605dc6e84179802e0ac415b825082ef005c031882682d308ec67941279806063c62340ab8c0e07840ee89d4813308cc0104097894e27cc2b88233044101fe49480790f8501a604c807e80b3129c251404d8012209440e80a311a90126262802b02a6071c03a8a94808f1c740394045800616a447c401f80062712002c17117b1000e03482cd008e0b3c0268c250006011c16682cf059632a400f800505f20574169847b06e2286a002c047059a0b3c6648aa3000a05c458e4005808a001410881628007011c16682cf00060b2c0bb8ca88007011c16682cf059632a400f8b7d000602ac55180491996016439c8cc880b3011c16682cf008a01646124049859a011c16782cb1952000c0558aa300921c1c0f58cc880b3252434386148007011c16682cf059632a404b815d15460164173813516fa0d1c022800309e625e202cc047059a0b3c1658059195101360938047835e0b2c16782610456011c0db81691622011449f86890e5201340c08178809b06bc16582cf04c201340bf8d4309fe01141a484f1197506060bf804d1a8608ac27c819c82ff05f4023404d808e08ac0db8043123205fa023c1af04c20b2c1678b11003e06040238043009a119c13c89c11232176a026c1af04c20b2c167822b003e13a465c872d0099011e00f804683030604115426186860d040cd822b808a1dec46741bf866a09f20d7c01f0d9901461bc8adc809b007c026805109a213544444051803e223426988b0808b01a4022404f866e0a82026c01f106206fc411404580a20b3c165804f008901060208918808f011c3ce8785009a1e3a0bbc34d003e2c7a0a2c193031e2d6204cc4ed02ed014600f804509da0b3c028801f1a36026208acadd0a3502661b2804480a301441a18176809f063c62d4045808a013c08a801f05b20d2416782cb074a02645bb4115808a0b2c00f82cf1a3632ea04cc18d18b5013e022804f059a0b2c167822a808b01a416682cf11e2333400f804480ff28145c44069874a013a02cc06905c9014608a82d907320e7c17282f3067e01ca027c01f05b101161a58b1e803f09cc16682cf05960264654801f00fe1c1a00fc07f059a09cc1678099059632a40ae82cd04e60b3c04c8aa3199201fc1658ca9008a0abc1a38051026a013c27f8915000612e431e801e80a309cc16682cf01320512027c045055e01fc04c8273068e1e8c15382d10f3e0fcc17387a7059a0b3c58e8aa319922df44fd89f9063e00140018135003e014431c863b035e1904324871f009e12ec22882610556016402d87a508da0a2421086f90dee24b435d857f07250a9e04c8273059a0b3c19c407f84e60b3416782cb013232a4022809700fe0dd41bb87190156332455181eb868e05160a2878a813302640f5829985ca0a0e18d837305a20bd469d838883d702641d2835700ff01fc17b8c2a813309cc16682cb18fe09cc16582cd050607ac65a8049195a02641c68cb104e60b3416581e718310a0e17180998cba011602283a505060b5c04c82b485070a641a88283054e0d3a14cc273053201141b5835308f60cca14cc28306d60bdc615870685070dac03f804505320d4419d828307150d3e022823105c50cee22f858e85330dac03f804504e60e941b5838908ee08c414c8352808b0b3413982cf008a0ce61658ca906d630ac172404584e60b3416782cb19520d3c666836b063e0bd417c82f706762a8c664832f08ca332c28c8b1d0a021f7c0a2850105ce0f8c1bf8407008a1e9a199c43305c50c9e43c82e28637116422f8388860b2e3c2e18b8a85c70e941c4427384e60cac18d82cb001615940be87788583017c01542a7860a3402139c273067e0b041724273864e09ca03fc07f04e730ac19482b480ff30ac202856f061a0b3416782cb19520c6416582cd05a212841678ca903d6012403f838d0e6e09ca0a2c145184908ae1d28ca8812f01a423d809706520ad46804097812e11ec57a822b05a6238415a422b880634c20dfc4cf105504561ee83d304560ccc1718d3305a5025e024817d059e045404b806882ef063c38d4115822a2c9c0b88c30822b05dc0df40978ef2233a034c069080a0ce2034c097022a0e7c16b82e3012e0454247806906320fba08ac37b009225a2034c097074a0a9c24c82cd0596012404b83e5195a07ac65a8069022a32c42ea85c30efe372208ac115012d0a9e04b83e100d201cc04cc0a51b9101a604b83a500d21abc16b82f7096901a61b08097026a07ac02482cd059632cc1bd8069121e32ac03f811519620264173802704e614f4225869e822b149c08a407f859a0b2c0248cad03d632d42e085c31962149c153406986f60b341658b0f16ea012465681eb196a025c54d807f00d20e0c3d685c31a5e32c21c1c09703d60124697875d0ba909ce16682cb196232cc1848a1904e50dee1d2809686c30c6404b427384e632aa19cc75b012d026616582cd195632cc0248cad03d632d430680991961) (q (ReplayFast.packedGroup 6 0x17ec027881280fb2f0407381d5031e0d245f6404f85620acc03e401d80320db405282b5002e129c42f801d1146120414f82bb14d220f4209857114461f0c0ce887305620acc494804f101a01f60a7830b02a1013e09a812b0436131c5dc401d814a006415a885f002e129c2ef8575003a013c406807d03a608cc5348c79090608ec44e8827107a13f409584ef177a080462a407d814a006415a804f101a007425385df0aea217c1b680170012021c03e841300e608ec2418179104e1fcc677883d0f420194095805716c9021e44d8017001203842e7810d109a09a413688251142046c2d08c4a809f007425380a500320ad42ef8575009e020c0e9807d010b104c01389da810708cc4e8407d9136129c2ef857510be005c03e886d0b4e329c63e81fd17e101f644d846b094e177c2ba885f050e005c068807f104e1fcc5e080f9107a063c2f3404f86da005c052800901c2043406f81790572120c0a78151061601ca00ec0a500320ad42ef836d08ee29a403981d30826102c04984a70bbe15d406c80d310da01fc3f9824717a1006616a8019014a00241b5804f00e608c400e404f8032013c20a80c880c305d442e404f803202ec0278d7f02f201f2027c01901760294004802d06e201cc23b801d8906273c06f4019983e007400c808506e207140a88061009e120414a808c809f01840bf8019183e0294253857501061244241807f011e013c04381d309d61662047c085128e0072043c1d91781020e00e808506e202940398947000601840bf84a7183e15d41218019003a02140e28151029e0b0403f809f03a62ebc56b80351349018600c801d010a07140a8814f06e2018460f8017014a002411d8073011e025c041806f128e0b0407180dd047209d413c809f010e13a41324097894e2562041c08f010a006400e81c502a2053c0a58097039e131415181050105025e052808506e208ec0398019003a071404f8150811f02940428371047601cc00c801d038a054460f8017011a0a6c04b819d013e1312046c017094e083451180bf0bf5021600c801d0056053c15980170572094403ec23b1a01006600e8c1f002e129c1588233045e05e411a8571047617ec0e98085037a01f401581a30956023400c818115322adc12488568033084404788590f7600643ca408f8222023c3e187810f921ef40d38098811f129c2b8808f0032069c43e888110d6026612a8dc4811f1e840dd80a117a10236015884710961ee43c98019030101f600e807d029a101a03ec08502f2007403e82bf00c2054c28f8083010f08ec00b80a500120b041a4844101c502160018c1f046602940bc823b003a01f40398417045e005c15884a70ae217ec0e982e5098a054c0d1891d04560b0403f83ad181e2ebc4d68ad680fb08cc0434061803a018403e8085010f0dbc1b881aa810b307c02c80a502b101f60308c1f094e0e3c21d838b00b200741728017014a021c4f2802b098a0dc41aa807306a60b041cd850b09ea15b40a5807f03a62fbc5e88bf1175e079c5f44061983e0c8c023401d80c2007403e8c1f010a02341198047041a0a5c05e408d983e018400e817f047601f405281dd02b1021660f84a700c20e3c00e807d020a034c10b820c80c300740bf823b126e052c03e802f183e0b9405284a700c202146e88105041a08cc26581dd0ada01cc0db8417038e0e4454e8a650c162aa2042cc1f00fa00740a5817f0476005c05284a70882013c1a480991365018601785cb00e9007603e8055005e307c05284a7010a0dc402f807f003a01ec3d988050fc60af404e80610aea025c15d4061983e203440482e500c2156c4098047041101865f382eb17b5007660f807d010a017c03f810b00c20dc402a802f05ca132c05f808f035e011c00e80a908e602e4046821d07ee264c5ed8bd1175e0efc0fc813b10121f8c17484870911007640687c3003a21f2023c0a5094e0164023408f80fe298c52f808f08e502fe05284a70aea163415d408f94be06045358805106e217c3f583c9044e062c501823e810b01f40178c1f002e129c0048075010a132c264808f00ca01fc0c2829f02ee13e45308a6d0aea106453382490b5629aa047c36f04660294083817a810b01d403e8055005e307c00b80a5094e00240c4808500ca041408380bf0ae215d4119853f067a023a05fc075005e0604402883710b21eec0d2822707fe0d9c05f408580fa00bc60f8017094e0a7c03183ed0aea01fc0c081eb14c901f60178c1f002e129c042807500fa066c14f828d09f215d4264818103d6051a03ec003005e021403a8c1f002e08841b7826100fa132c10f807f14c229b452f8a450492237a10fc233014a120c0bdc09f00e501f6130822106de00bc0428075183e02940a3821f04fa01fc0c08483100a05ec03e8072843f01d4017854714be087c522426184420dbc60f82e5014a129c0a5817f047601cc1ad84f5013215b2110c02f010a307c264822104e60c8c130427d894e15d431a807e84e708cc2538491090208ec2cd817f0ae90986017808500ea13240a38221183e0b9400b80a500e60d6c27e8811012e06040f54085983e0b9400b80a506e21b0c042866505660ae449b8251047601cc1ad84fd012e17ea11dc00908ee1652115c017094e0d6c51184fc828f005c5288a87028e2a52110c075005e) (ReplayFast.packedGroup 6 0x9e01382d6804b00640048024804f006c20a8019014a0024045832300e60096081847701bd008e07780ff14562b2200ec019002e040c11d80b7051e094200dc01b003a307a00dc0230036124424e801d0032129c00482e5004a30e405980b51a4a0d6c27a856d118a283426582bf0e9e1482012c01b01860062011c01b0032030c0128027003a006461c80b301de008a012c003003a0094013802d038e131400d8019002e10241ed804900ea2acc558891e804f006c00c8017004e00a420483db064100a6013801b0922006400b80290b7621cc05b4029803a005c012801b093a006425385711366082c01480c3005e0202014c4910032005c05284a70012017c61c83491452110455780e2804f006c00c84a7004e0f6c2b64027803a006c00c80270186307c61c40278036124424e801d0032009c20480c505ca1b0c27e835a804f006400e801b004a009c2628491093a27941d786c3056613f4107835b07b202d2013c49d057e031c1d74025803a131400d8491093a006400b8153018a26f401589e5123a08bc05880b501fe0f6c1ad887309f9006e00e8019014a006c08182188047131400b802b0092054c0e38075150e2acc52881cb049205b200dc01d0012006c0bc802280370074004801b0047037407187bf05a9006e00e8019002e0294011847b00e60dbc1b58371098a0094058801b02a20acc15c82508037131400b84a7038e00b4013826b011203640458251104e153c14a84fd0035009e00b802704d20a4c1598250804f06b42738a3b15ee2b8c596813b039100962628017015a0a3c015825102a609ac13481c700ea06b451d4023803a006400b80a5094e02dc14785f104a2008c2b689b3057209ac134826d05760b24035854d06d60dc40c381ad02a2066403b81b51005007600c80a5094e0ad41b6801d057601cc2b68103052208ea00ec0a5056a006404d8017094e0fc4209840b06b230e40598101003a08bc4f380250aaa15b4164824d0222024c4b980d30a6200a454b87c30f8e1f143e080270f0100a6126889f112a22ac45287a9004f0da406d401d8032029415a8413016604041ac840b07e2026c00b84a7003a08b410785550ada26cc16484ed12de01bc0f781a1012614c448680d30322112c26681490452160c54b87530f8e1b2c25785028047005c1338250803b104c6de4019814a00740a584a700320ad40bf823b14d215b414d820d06da01cc205822d0826025200ec0a500320ad4253801d0aea15c42408a68803b006405282b5002e002401381350052007424884130e8610440e985fb033a17e443982b3052a131c03f82a500f60d2408c401d8052007400c836d014a0ad400b8009057601cc0e984770906016411d823318f2209c27e8047078e01e407e80cd004601940344047814a00641b682bb056a00a40e9823318f201cc11d8483002e11dc41384fd09160164013801d008e218c434883709de03ec5f182ff07862f5a023c23b0906005c23b882700b2157442288a9025602a45e18bb7177a0cfc1a6841f028900a6013801d00320db405282b5002e00a41198a6918f2122c02384770906120411d882709fa01341848062809b005c00480df04d60944159882700f203f404481c1024e021c14981f28053009c00e80a500320ad4014804d09221d0c027808702420bf40ab80f10301013e5e08baf00c604f41858be6809b000c013801906da029415a801700e611dc241823b104e090c026807f00fa2f045e88baf0f6e210c09e84011a5604ec036404d814a00641b680730476005c004848308ee037c13582510566209c014801d094e0224045854f0526013407e8c0f10690136013801d014a006415a807d0256028c0268c0302361fa2014c01d00320db400b80a50012013c014807308ee120c02c823b00aa218406f88270fd6008c072883700ca1e54030805707022e32014c027026a007400c82e70922104c3a1830b05fa00a4054807100fa236c5ed4071803a02a401380a500320ad403c8d9900be04f44b580f4809f009c43282290c0e007400c836d014a0ad400b804f0f76043c02a807308161d0c42e806300f221cc434808310ae0a0404288610472034c07b87d704b201c432640858b4e0e04674408381a2024a031cbc1175e04ec5354055814a006415a801708ee120c11d807f104e01f441b404f80320db40528413019a01cc0bc823a804f00641b680a5056a02144028083011a074c04c804f00e6120c11d807f02f2009c066404f814a006415a8085100a020c04681d3013221a400e886507ea12442098743009e1eec03c810f044a042402a805f00c61e5441b81a70516023c009830b05fa02a46cc81550156211c0e882350d2a28bc67a88631a72265a047c1a702a61304255886309de0da44d1408d86da005c05284810576013c2fd4085803a00641b680a5056a005c042848310e601cc047808d013301f404c408d8e86104c05280a10f66021c09082fd02a5021e0d980a8810b00740528019056a005c043808d053e023c04c807f010a03a204ccbc1012f000c6b5408d8006002416380fd0106210c2ad8d6b1781021e00e80a500320ad400b8009010e11dc240823b01be09ac12882b3011a01f4047c1d30aba020c40b408d80fe05a40744087803a00641b680a5056a005c5348073082601e403e81d30ab6)))) (q (q (ReplayFast.packedGroup 6 0x249c07c40519a860144056413f812a30ba023c98d027d001e0038046829b05c42cb413f865604fc16c404380861d3a0a5c249017d05261d2852d042a0bc46b7414794e2003456d4129823a05c40944131826201b20a2c4130619050601e89dc827f0ec40df41398656270208ac11514e504de1248d28826700440078a36826300442be412f82e6136a045c173011504ae024805f0c5203c4590412782e22cb2056c0ad0386350a090c3c303ed047e01e8c10823b092407840bb817603c601a80f0823709c403c4119828202ba081c103184904260848bfc81ef03dc53e4115801a2b7a00cc03d074a0b6400c82d6822330bc1878c2c821f002416d8085033d04362d486d882170cac68d410587860cac0824109806a26ba083c07f0b86274a052c75b0ec60c04052807304c60f84171410595ba0b6417383910d560b7a06ac0091811032600386e50dba0bdc38383b50e05015606a810502060154064802511ce304455b40d580aa0354082c05504ee00f4036801111ce28c2081c02d005200f44738a7515c200343854029817a239c081802d0051040e01680111471014e09b805281ab035403640ff831a028a078c17102c901c6386843109c900b6038802c81db2d640128b4481d330b400f8bf681cb1c3c071c0e3001e004451640e3948e003455d40d583fe040a065caed001a29fa063c249017101be124806e805b239c1d28d1b005a24cc1ab85d30531019e5a88067169500b624b802c80d313ac03440038656281a000c001000502d62b58114815b0cac27440a586522382038c3e505ca0f941418d1a805b03b4162402783fe009c03880a5015a00b40ef81db050211bc09f81fa8143038464b409d8e561b2468b4003827a000a02ac031001500be0078ba2804b02140124029816a28e2012c09d00aa003c0088025145a00bc5608029158e04f4016807903fe2b3c06380e7159500a65608745158a00a41768ace805f0f2c17d8ac7005e2b344c18ab8813b015404dc18d013500a61e181ff00f200a4065408f92ea02dc516407780ee27da02ac009004a03343878ac3006a05c412f80e9170500960128011157e00240128011160a004402a80b31611015613d818d117a0c7c097811d03610096012805516da04f405b8abe80ab009407180e516110096387874500122dac04e8009191600e401280ef191e22fc5e3818d05b60284176825f011e36fc02a40a185b60bb412f8c930786023c0508197053a259c07f8a90814306e415f82531a2227aa047c903011e17bc1b58354804b0094648409d80122dac004809d192231fc12f82ed01de323c285823c813b00240ca80a11609026e0788096812b347403d406b832a01aa041ca3901ea2aaa040c0110129009604e8173031e00e404e8081011202bc041809b004a05bc14287330272191c47980d512f1040e013811f005904060ff82e081ff04ec44340fd806a033a04ac03502e200cc0c6867f0d1e04cc0af81cd0129020601c818d130a020207dcb4306822d3207bc00d15d503d60c780a0808f1b94363804713e103c608e80de81df05cc06f40e983c20252073c18f012d03960088171013902ae0c780aa81c704f405740e1827a02da06fc0bb0dc5007e0ff801e81bb00ec06e40db8076036a058c249016103761d984eb00320b6206dc76513350366124803d0161034e01e808681a305c46a740cf802201b2058c04900da18a40588164819b022402440a38492028a065c31700f10326007806c818f33d4683813103e2084c4a540c582ba0ed4005803105f21c22061c6d70101030650a82d8817f05cc4208048817b003c38740bb8c52012203bc0770cfd02e60c780a28007000c0ad40b780060f0205ac003135502ce00180c08163000c06740af80060ab2056c003055102ae00186f48153000c4e140a580060ee2051c0031a09028600182048067000c01940098012233a04fc0091279027600189888137000c27d40998006272a04ac0030c25024600189ac811f00242d6408d80061bf2045c0030e5d02260018494810f000c101408580123722041c0030c2d0206001861a80ff000c39d407d800633fa03dc003094901e60018d6880ef000c6af40078006001a03ac00903d101c60018d2080df000c69b406d80062332035c729124101a616b89f513d60eac3a8406583c2095a031c003031e00f4682899b0b4e02ba005c00900150186124805f800634aa02cc3b303d9015e1e1831c80ab27ac3ac8938809f000c37e85c3063e1afc2a0404d8bea240a024c0030c6100be17c802e808f1bec20d402f8d621b6c01781c5045e0542017c009001602444b340298aee00a2016c0030c6500ae00484a88053341c67a82df0e2a04c2013c0031329009600189e08047000c4a04021800623e200ec30706b9006e0c688c080330c7c17386c0802f064c001862a801300740138009003607d40048025003a009c00d80a5002e05f40358018802f0084035801680430024012801d004e006c0528019819601ca00bc009003a009c00d82330032005c1b7836b06e200ac0d6819900ee116c57c816b0046053c05980b1056615a44f34009803a307c00e8027003608cc00c80a5001202cc05a810301a6283401488d1004201ca014c01d004e0064059810318720b9457a8354803b006c05282b514d208ec00e826b0049) (q (ReplayFast.packedGroup 6 0x1445e831f00ce03d41898b1c80cf333404a8b8880bb23b40258309117a0c7c042804380fa1b5c00a8043026a1b6c02e80f506262b5202ecbdd012a2ce2025c4ab010a23b400a80430276012c07a80b900ba28b2025caa7012a2952021c0491aba039c05b8a3515950016002813b010500160738b89000a2ca201dcb1b161e018c58b40238e720c7c03d80230d4e00640364023810e2ad407a8a428003002400040138072012a000c013004e008c02188c9063e000464c8ccb01b23382000c07b1a32019c00080e1166602c401d8c8e80cf335401d8cec8087009c009802300921a74021800101c22ccc0588b0a808733b464f813719d5008e03388c9063e13ac17383b302e601fc0458d2d0d161704011813d024612ec0eb85770aa5008e07780430045019e0b9807f009203bc6968d5d00ce34e4091800101c202fc0e68085157d019e0218cd919ae079c646404381de00f405f8085172a09245b64023810a2dfa009c0850026010c45e831f0046009a009c043061213ac45e831f004e01fc3918013010a0232009c085004e010c18484eb00ce22f418f80ef00d223b448783b10c020cc400a844106be0ddc05f80130d62231a034c6f118fe32d40f38cb08087009c033804300ea13ac173808500f2341c03482dd00ed01a603f8d2d02e603bc30e8a4b14b601bc52c404380ce009c0428069009e010c03b808f005e2a92047c07b1a3201e468380a718222e6a03bcc8516f204446614013802a22f418f817d0026008e02480770c522e040a686e2802722f418f8013095605cc0778049017e022c03f80230c52096c391816309b2062c28385870e6a22ec6bc85a5049502360778305025d01de02186ea80d3013c6658b87012a32e2027c07f1a5a05cc077804f0c3a063c0a18a4e809f0124314807f0d3234b4255817301de187452b8a5b12a2293c083808d009e09041b181a903ca078c079406791ce009c687808500b7016c0338975016e2b22033c0df0166049a02dc07f1a5a05cc077861d011d012e04d806c808b0cb46144043807a00e45c0403b883e0c52019cc690fa9009e0428006803f0044094401b84f6051a00cc1330229005601c8140800f00540038b470e8a005400c80071a5e2d1a00cc01516a600645a28015000e2d1c085801a803300540038b47005a00645a1401b80360054019401b802a2d3c07c8b4a800f005400f800901da001c03a805900cd001e00a8b4f167e007c00480ed007a167c00d8b43021e13b44bb8b4100760bb45a88027000e2d2402580e28077005400f800901da0bb4033401f802a2cfc00d8b4316a6007c01d8b4500ea2d445a0810503fe2aec1118672807700f400a8c1116a5007e00a8033002a2d3c5a9841f003e2d0200dc0150036002447380e501d9006e00a8b5305b62cfc5a0801b05f623242758a4705ce0bdc5a4811f168a03ec195818f12da2d2a00dc01516a6006c019c0091689006e00a80ff169d0056051801b002a306c0048102802b005400d8bf5006623c45fb4033802a006c5fa80a915b200340628a6e803f092402240158036007c0348043007600244738039119213ac02c831f05ee01dc0ca80331baa025c36a864719ea016c4ad8015125629e2019c4eb05ee239c019409791920c7c01c80c31ba901de53d8097187500ce5398c2704de00cc33f4069807613ac17d82f700d205440a3406980ee026403480ae80ef29fc08c8c3e808700ec12f8043068230bc60488e7022a0262021c03b019a239c0a380cb04920c3c6b283b3083e03dc4e3868c8077006c01d801f8086301c176801f184100ee01d8043001200e460488e7022a0bb403b8c2c80d32604538403b80d200ec02188e7015a0bb4024806d1aba27dc07b40698076010c0048739063e01a405a825d05da13fc11e40b587962b9c53d800d019101a638883b10e720bdc1768069047a143c19840ad981a29c404bc0491aba0c42021c043016a02b401d80c514fe063404b806d00f6192c00a8978815b02b402140d5865e19da05ac0430036308c056c03b1821012e184806880070d0408b834500061c1c05a80510572222a021c0d50012052200dc0a30036010c12f8bf9181630dc03a830f1869010e021801b00ea036a021c01b01ba002460480430012006c292804b185a07fc4fb89b90cfe19f41218d4d0e920482025c0750035010e00d80750086015c60a4043803601d4089401b814602b4021801b01b5010e0048043029d006e176801a8087006c01c80e905da010c5d180490dd618a402586e281d30024176811a80872ba40808aea803703a4051801b17f2044461b401b81d2006c0218c0518022fdc07fc249083e043447d4043807203fc09f401b81d2006c56c8c050492043c0248629008e042200dc0e900860124314811115da006c6224151807203fc065403395be045401940e981d2028c60540e981aa1dbc60b40db80ae300a039ca1b18de01ca051c74501b600b461180a317e9036e09680da81830cac06040db829e03a417680e901b62fdc0a4cc2f022300e407f40db8a56036a074c0e90292054404a811082a302545fb414f812a3022051c18d0072028c603411b803e30b2089c039031a007c0518c4a81f3170c03f8723040e2aea056c009012a309202ec193007201ec12780490236192c1df862912f201744a4811304fe) (ReplayFast.packedGroup 5 0x6600680c516b5004e0008b62801b002455e8013149200345ac803700d9004e6978319005a2d5c1d2899f0d8a1d6c173801301d6002a00ac01115e5004e5b2892f166d001612485a880030004012802680070c943784001810a004c0018001074a0b5c68d832d005a002c002801b061a024c20280d705c5001600a8000800700041d2801305ae0b9c06a80071a5e00b4487801d08660e241da83e100f201fc0108d071a5a347c16f8005024a000a009c0190026016c003401980020e9400c830305ad00660008019074a00b400f80231a361804198849708ca0bbc1f74023864e346a00fc3a50a560e2c6b783d507be10aa00dc02d028a1d6a00cc12d0001004e0038001074a34bc18c890f00320294027801280331d6c18083a5121e0b643b1812d06fa0b0a00ac75b0602035403983a505b200b423d865d05c5004e003802d00260054642809516dd00564c3800717322e5c0328a528027323c66d8aa500ca3372002cb0316262c644c18ad2800732f4641896117a9000600080d5000a0cac56e82d91192281c023800500020cac464800300821d3c0188027018222f40098023002a031c00c40138026006c124802f0176017c51f401b80362e8a009c04d131e026c0714005804e004c002801f0052036466480e1163900a60508b06803f337c0708b2a800b02140024019965230cc00f4015993602ac54940058032004c01380051916334c5be8ccd0492059c687868900d632a2002c023005600a41248015000a02e465d402b80c6326a011cce701ea2caa00cc001008a035403983510055004e0428019004e004c464831f0092019c03440138032009c011801300a200ec124812a8027004c20f80150139004e009803300dd008e00c8027000200540118051016200ee64680e11609008e0118c11012a2e54019c0e115a1008e06a8c1100662c6c0708cbe8033009c687802300760ecc03a890f00c20064021805d195e063c025406180ba00f468781308077008c6878027007601746588c7f00c232d201dc027004601740138d0f023e00ea026ccc701562a82011c0230002011406a835100e5012e5878c7f196605c40b04043964a269c65a403b81fa2c6a011c027000200ac01180490c52010c01d804d01ea04746434043809623b418488bd063e010a028cc95170a0204592404d807603d46634023802a0f2c011402b808a0354039802b0a1601341d9890f0902240c3898d091272150c46e84e4809b142c015852f009a1c4c46e8070808f011c028856b05721762037c013172203d45634069802a01a40708ac30d4e2b42034cb7f0d4e2e52033c09b0111001603e86d7002a))) (q (ReplayFast.packedGroup 4 0xe40c980490c520912003c0090682012431480f115f6005c00940058032001400f88e7001600f40368011000d007e04f8003003200141a0801f02e601f46818237019e2bea00fc03d0072002c04f800280330b6c00440138686000a007c039001b060c03640098012004c0024007801e28c2002c005000e00045fa800d0036008401a8c5b1192313408f814b00160cac62f40078002001a006c001003e001e006800117ea008403f8d2d000e006200fc59f00022fd40108171006a004429880591192317c18f8049003e022a010c00115e1007e3218052800b000400280850006025400f4005804e0014008802d15e100160428004803f04b4005401d8162006e60280fd1601005609c82ed002a00040058027003a015400d81e101222bc200dc0010035007601381390002002c00a8c4d11ce02f454040158002005200dc0590019005609c80148033000462640158016004e04280950005003660080fd15f90026004800b97ee02140248003002a0222003c1e101a100160668003800e2d5c004800b007e00c4002801316b200345ad801905b2000c18f86a716cd006600283b30025000e0f6800316bd00165ac801916ce00345ad841f004200145aa401985b60bb400d400791e22d64003807b0032034c524401b96ca2d5c006805716b5) (q (ReplayFast.packedGroup 1 0x9c0038003001600f400488e7000a01ec0438a89002a0072003c003001600f400640038012004c0078009068200140038249003600541a18c730006) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22407 : (runProg 6 (evenMask 217) (s22407,get4 s22407 0) p22407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h89 h98 h103 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22407 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1376,Z6616,Z1376,Z1376⟩,⟨(R u48 Z2261 48),(R (R Z7498 u82 82) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3264⟩,⟨⟨(R Z401 u70 70),Z4578,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1576 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z7698 u89 89),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3506⟩,⟨⟨(R u77 Z762 77),Z5496,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u98 Z1856 98),(R (R Z6970 u70 70) u83 83),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2841,Z3760⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z6148,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z2084,Z7147,Z2084,Z2084⟩,Z3073,Z3974⟩⟩,⟨⟨⟨Z184,Z4334,Z184,Z184⟩,⟨(R u32 Z1424 32),Z6696,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2317 u13 13),(R Z7537 u82 82),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3324⟩,⟨⟨Z522,Z4686,Z522,Z522⟩,⟨(R u96 Z1608 96),Z6855,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),(R Z7721 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3566⟩,⟨⟨Z900,Z5702,Z900,Z900⟩,⟨Z1927,(R Z7013 u70 70),Z1927,Z1927⟩,Z2892,Z3800⟩,⟨⟨Z1201,(R Z6376 u82 82),Z1201,Z1201⟩,⟨(R u74 Z2169 74),(R (R Z7309 u82 82) u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3108,Z4026⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4407,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1463,(R Z6729 u70 70),Z1463,Z1463⟩,⟨Z2342,(R Z7558 u82 82),Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u74 Z593 74),Z4903,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1653 96),(R Z6892 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2673,Z7789,Z2673,Z2673⟩,Z3644⟩,⟨⟨Z999,Z5857,Z999,Z999⟩,⟨(R u103 Z2015 103),(R (R Z7084 u82 82) u89 89),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z2971 u50 50) u57 57),Z3842⟩,⟨⟨(R u96 Z1241 96),(R Z6420 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2201,(R Z7330 u83 83),Z2201,Z2201⟩,Z3158,Z4094⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4494,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u32 Z1533 32),(R Z6768 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R Z7601 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5360,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R Z6952 u70 70) u82 82),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨Z2780,Z7826,Z2780,Z2780⟩,Z3703⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6012,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2041 48),(R Z7103 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3021 u51 51) u57 57),Z3873⟩,⟨⟨Z1316,(R Z6512 u89 89),Z1316,Z1316⟩,⟨Z2228,Z7377,Z2228,Z2228⟩,Z3222,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4274,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1383,Z6644,Z1383,Z1383⟩,⟨(R u112 Z2275 112),(R (R Z7514 u82 82) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z497 74),Z4607,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1580 32),(R Z6813 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),(R Z7703 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3519⟩,⟨⟨Z775,Z5508,Z775,Z775⟩,⟨(R u98 Z1860 98),(R (R Z6986 u70 70) u89 89),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2866,Z3764⟩,⟨⟨(R u21 Z1151 21),(R Z6252 u89 89),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7154,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3080,Z3986⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4354,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z6708,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,(R Z7541 u82 82),Z2327,Z2327⟩,Z3328⟩,⟨⟨Z544,Z4706,Z544,Z544⟩,⟨(R u32 Z1632 32),Z6863,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z7769,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3591⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5749,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u98 Z1955 98),(R Z7018 u70 70),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 Z2930 113),Z3820⟩,⟨⟨(R u32 Z1210 32),(R Z6380 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z2176 98),(R Z7315 u82 82),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R (R Z3130 u53 53) u57 57),Z4038⟩⟩,⟨⟨⟨Z263,Z4426,Z263,Z263⟩,⟨(R u21 Z1484 21),(R Z6735 u83 83),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2351 48),(R Z7564 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3385⟩,⟨⟨(R u74 Z606 74),Z5001,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1658 96),(R Z6896 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7797,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3652⟩,⟨⟨Z1014,Z5871,Z1014,Z1014⟩,⟨(R u103 Z2019 103),(R Z7089 u82 82),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2988,Z3855⟩,⟨⟨(R u96 Z1247 96),(R Z6428 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2206,(R Z7346 u89 89),Z2206,Z2206⟩,Z3182,Z4110⟩⟩,⟨⟨⟨Z354,Z4510,Z354,Z354⟩,⟨(R u96 Z1547 96),Z6776,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2402 48),(R Z7614 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3462⟩,⟨⟨(R Z697 u10 10),Z5404,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1825,(R (R Z6956 u70 70) u82 82),Z1825,Z1825⟩,⟨(R (R Z2785 u114 114) u117 117),Z7832,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3708⟩,⟨⟨Z1095,(R (R Z6046 u70 70) u82 82),Z1095,Z1095⟩,⟨(R u48 Z2050 48),(R Z7119 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3035,Z3878⟩,⟨⟨(R Z1333 u10 10),(R Z6525 u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2235,Z7390,Z2235,Z2235⟩,Z3248,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4299,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1409 u89 89),Z6664,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z7518 u82 82) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4650,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1600 96),(R Z6831 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R Z7708 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5652,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1893 u39 39),(R Z7002 u70 70),(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z2873,Z3771⟩,⟨⟨(R u21 Z1163 21),Z6285,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2136,Z7159,Z2136,Z2136⟩,Z3092,Z3994⟩⟩,⟨⟨⟨Z194,Z4363,Z194,Z194⟩,⟨(R u96 Z1445 96),(R (R Z6718 u70 70) u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,(R Z7547 u82 82),Z2333,Z2333⟩,Z3337⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4715,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),Z6872,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2647,Z7773,Z2647,Z2647⟩,Z3613⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5776,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1974 u70 70),(R Z7029 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2946,Z3824⟩,⟨⟨(R u32 Z1218 32),(R Z6392 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R Z7321 u83 83) u89 89),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3135,Z4054⟩⟩,⟨⟨⟨Z270,Z4458,Z270,Z270⟩,⟨(R (R Z1514 u85 85) u89 89),Z6742,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z7582 u83 83) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3397⟩,⟨⟨(R u77 Z647 77),Z5189,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u98 Z1749 98),(R Z6900 u70 70),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2749,Z7801,Z2749,Z2749⟩,Z3658⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5957,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u103 Z2023 103),(R Z7093 u82 82),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2997 u114 114),Z3861⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6432 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2214,(R Z7351 u89 89),Z2214,Z2214⟩,Z3191,Z4130⟩⟩,⟨⟨⟨Z360,Z4542,Z360,Z360⟩,⟨(R u96 Z1557 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2408 48),(R Z7621 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467⟩,⟨⟨Z741,Z5417,Z741,Z741⟩,⟨Z1843,(R (R Z6962 u70 70) u83 83),Z1843,Z1843⟩,(R (R (R Z2810 u39 39) u51 51) u53 53),Z3719⟩,⟨⟨(R u21 Z1101 21),(R Z6092 u70 70),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z7124 u89 89),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R Z3049 u115 115),Z3882⟩,⟨⟨Z1360,Z6576,Z1360,Z1360⟩,⟨Z2242,Z7397,Z2242,Z2242⟩,Z3252,Z4226⟩⟩⟩,⟨⟨⟨⟨Z159,Z4314,Z159,Z159⟩,⟨(R u32 Z1414 32),Z6680,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,(R Z7531 u82 82),Z2295,Z2295⟩,Z3320⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4670,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1604 96),(R Z6837 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),(R Z7713 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3559⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5671,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u103 Z1899 103),(R Z7006 u70 70),(R u103 Z1899 103),(R u103 Z1899 103)⟩,Z2887,Z3794⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6352 u82 82) u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u98 Z2164 98),Z7165,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3101,Z4010⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4378,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1452 96),(R Z6724 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,(R Z7552 u82 82),Z2338,Z2338⟩,Z3353⟩,⟨⟨Z565,Z4730,Z565,Z565⟩,⟨(R u96 Z1649 96),(R Z6885 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7777,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3617⟩,⟨⟨Z991,Z5813,Z991,Z991⟩,⟨(R u103 Z2009 103),Z7064,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2965,Z3828⟩,⟨⟨(R u96 Z1232 96),(R Z6398 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2192,(R Z7326 u83 83),Z2192,Z2192⟩,(R Z3153 u117 117),Z4070⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u39 39),Z4474,(R (R Z322 u3 3) u39 39),(R (R Z322 u3 3) u39 39)⟩,⟨(R u32 Z1522 32),Z6746,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R (R Z7586 u83 83) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨(R u77 Z654 77),Z5309,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R (R Z6946 u70 70) u82 82) u83 83),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7807,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3666⟩,⟨⟨(R u21 Z1044 21),(R Z5988 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u103 Z2027 103),(R Z7099 u83 83),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3006,Z3866⟩,⟨⟨Z1309,(R Z6441 u83 83),Z1309,Z1309⟩,⟨Z2224,Z7367,Z2224,Z2224⟩,Z3207,Z4154⟩⟩,⟨⟨⟨Z386,Z4551,Z386,Z386⟩,⟨(R u96 Z1561 96),(R Z6801 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),(R Z7627 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3500⟩,⟨⟨(R Z747 u13 13),Z5441,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u98 Z1848 98),(R (R Z6966 u70 70) u83 83),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u103 Z2823 103),Z3741⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z6114 u82 82),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2073 112),Z7140,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3054,Z3915⟩,⟨⟨Z1371,Z6601,Z1371,Z1371⟩,⟨(R u48 Z2253 48),(R (R Z7494 u82 82) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3258,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4262,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1378,Z6632,Z1378,Z1378⟩,⟨(R u112 Z2269 112),(R (R Z7499 u82 82) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z403 u70 70),Z4583,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1577 32),(R Z6809 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 (R u103 Z2436 103) 112),(R Z7699 u89 89),(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,Z3510⟩,⟨⟨(R u77 Z763 77),Z5498,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u98 Z1857 98),(R (R Z6983 u70 70) u89 89),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2862,Z3761⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z6164,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7149,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3075,Z3978⟩⟩,⟨⟨⟨Z185,Z4335,Z185,Z185⟩,⟨(R u32 Z1425 32),Z6700,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2318 u13 13),(R Z7538 u82 82),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3325⟩,⟨⟨Z531,Z4690,Z531,Z531⟩,⟨Z1624,Z6856,Z1624,Z1624⟩,⟨(R u112 Z2487 112),(R Z7728 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3575⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5704,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1932,(R Z7014 u70 70),Z1932,Z1932⟩,(R u113 Z2921 113),Z3810⟩,⟨⟨(R u32 Z1203 32),(R Z6377 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z2170 98),(R Z7311 u82 82),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3109,Z4027⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4410,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1466,(R Z6730 u70 70),Z1466,Z1466⟩,⟨Z2348,(R Z7559 u82 82),Z2348,Z2348⟩,Z3380⟩,⟨⟨(R u74 Z595 74),Z4924,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1654 96),(R Z6893 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2674,Z7790,Z2674,Z2674⟩,Z3647⟩,⟨⟨Z1004,Z5859,Z1004,Z1004⟩,⟨(R u103 Z2016 103),(R Z7086 u82 82),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2973,Z3847⟩,⟨⟨(R u96 Z1242 96),(R Z6425 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(R Z7331 u83 83),Z2203,Z2203⟩,Z3163,Z4098⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4498,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u32 Z1534 32),Z6770,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),(R Z7602 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5362,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u103 Z1796 103),(R (R Z6953 u70 70) u82 82),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7827,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3704⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z6020,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u48 Z2044 48),(R Z7104 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3023 u51 51) u57 57),Z3874⟩,⟨⟨Z1322,(R Z6516 u89 89),Z1322,Z1322⟩,⟨Z2229,Z7379,Z2229,Z2229⟩,Z3234,Z4190⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4278,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨Z1405,Z6648,Z1405,Z1405⟩,⟨(R u112 Z2279 112),(R (R Z7515 u82 82) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z498 74),Z4614,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1581 32),(R Z6814 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2464 48),(R Z7705 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5592,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1864,(R (R Z6987 u70 70) u89 89),Z1864,Z1864⟩,Z2867,Z3765⟩,⟨⟨(R u21 Z1159 21),Z6272,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7155,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3081,Z3987⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4355,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),Z6712,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u77 Z2328 77),(R Z7542 u82 82),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3331⟩,⟨⟨Z545,Z4710,Z545,Z545⟩,⟨(R u32 Z1636 32),Z6865,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2628,Z7770,Z2628,Z2628⟩,Z3593⟩,⟨⟨Z941,Z5757,Z941,Z941⟩,⟨(R u98 Z1956 98),(R Z7021 u70 70),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u113 Z2933 113),Z3821⟩,⟨⟨(R u32 Z1212 32),(R Z6384 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z7316 u82 82),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,(R (R Z3131 u53 53) u57 57),Z4042⟩⟩,⟨⟨⟨Z266,Z4430,Z266,Z266⟩,⟨(R Z1489 u13 13),(R Z6737 u89 89),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2352 48),(R Z7566 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3388⟩,⟨⟨(R u74 Z607 74),Z5053,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6897 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7798,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3653⟩,⟨⟨Z1015,Z5872,Z1015,Z1015⟩,⟨(R u103 Z2020 103),(R Z7090 u82 82),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2993 u114 114),Z3858⟩,⟨⟨Z1250,(R Z6429 u83 83),Z1250,Z1250⟩,⟨Z2208,(R Z7348 u89 89),Z2208,Z2208⟩,Z3184,Z4118⟩⟩,⟨⟨⟨Z356,Z4514,Z356,Z356⟩,⟨(R u96 Z1548 96),Z6777,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),(R Z7616 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3463⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5405,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨Z1828,(R (R Z6957 u70 70) u82 82),Z1828,Z1828⟩,⟨(R Z2786 u114 114),Z7834,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3710⟩,⟨⟨(R u21 Z1096 21),(R (R Z6048 u70 70) u82 82),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z7120 u89 89),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,Z3044,Z3879⟩,⟨⟨(R u74 Z1349 74),(R Z6528 u89 89),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2236,Z7392,Z2236,Z2236⟩,Z3249,Z4206⟩⟩⟩,⟨⟨⟨⟨Z141,Z4302,Z141,Z141⟩,⟨(R (R Z1410 u83 83) u89 89),Z6668,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z7519 u82 82) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3317⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4659,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1601 96),(R Z6832 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R Z7710 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5662,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1894 u39 39) u53 53),(R Z7003 u70 70),(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,Z2878,Z3773⟩,⟨⟨(R u21 Z1164 21),Z6287,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2157 u34 34),Z7161,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3094,Z3998⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4366,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1446 96),(R (R Z6720 u70 70) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u77 Z2334 77),(R Z7548 u82 82),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3339⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4718,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),Z6873,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2648,Z7774,Z2648,Z2648⟩,Z3614⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5785,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u103 Z2004 103),(R Z7030 u70 70),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2958,Z3825⟩,⟨⟨(R u32 Z1219 32),(R Z6393 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z7323 u83 83),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3141,Z4058⟩⟩,⟨⟨⟨Z272,Z4463,Z272,Z272⟩,⟨Z1519,Z6743,Z1519,Z1519⟩,⟨(R u48 Z2363 48),(R (R Z7583 u83 83) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3399⟩,⟨⟨(R u77 Z648 77),Z5192,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6923 u70 70),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2750,Z7802,Z2750,Z2750⟩,Z3660⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z5977 u83 83),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u103 Z2024 103),(R Z7094 u82 82),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z2998 u114 114),Z3862⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6433 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2217,Z7363,Z2217,Z2217⟩,Z3201,Z4131⟩⟩,⟨⟨⟨Z366,Z4546,Z366,Z366⟩,⟨(R u96 Z1558 96),(R Z6798 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R Z7623 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3488⟩,⟨⟨Z742,Z5434,Z742,Z742⟩,⟨(R u98 Z1845 98),(R (R Z6963 u70 70) u83 83),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R (R Z2813 u39 39) u51 51) u53 53),Z3733⟩,⟨⟨(R u21 Z1102 21),(R Z6096 u70 70),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2067 112),(R Z7126 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3050 u115 115),Z3883⟩,⟨⟨Z1362,Z6584,Z1362,Z1362⟩,⟨(R u48 Z2243 48),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3253,Z4230⟩⟩⟩,⟨⟨⟨⟨Z160,Z4318,Z160,Z160⟩,⟨(R u32 Z1418 32),Z6684,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2300,(R Z7532 u82 82),Z2300,Z2300⟩,Z3321⟩,⟨⟨Z512,Z4674,Z512,Z512⟩,⟨(R u96 Z1605 96),Z6848,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),(R Z7714 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3560⟩,⟨⟨Z894,Z5679,Z894,Z894⟩,⟨(R u103 Z1901 103),(R Z7008 u70 70),(R u103 Z1901 103),(R u103 Z1901 103)⟩,Z2888,Z3795⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z6357 u82 82) u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2165,Z7166,Z2165,Z2165⟩,Z3103,Z4014⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4382,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1456 96),(R Z6725 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u77 Z2339 77),(R Z7553 u82 82),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3357⟩,⟨⟨(R Z588 u10 10),Z4808,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1650 96),(R (R Z6887 u70 70) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7778,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3618⟩,⟨⟨Z992,Z5816,Z992,Z992⟩,⟨(R u103 Z2010 103),Z7066,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z2967 u50 50) u57 57),Z3829⟩,⟨⟨(R u96 Z1235 96),(R Z6400 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2197,(R Z7327 u83 83),Z2197,Z2197⟩,(R Z3155 u117 117),Z4074⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),Z4478,(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨(R u32 Z1523 32),Z6747,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R Z7598 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨(R u77 Z660 77),Z5312,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1765,(R (R (R Z6948 u70 70) u82 82) u89 89),Z1765,Z1765⟩,⟨(R (R Z2759 u50 50) u53 53),Z7809,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3668⟩,⟨⟨(R u21 Z1045 21),Z6004,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u103 Z2028 103),(R Z7100 u83 83),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3009,Z3868⟩,⟨⟨Z1311,(R Z6444 u83 83),Z1311,Z1311⟩,⟨Z2225,Z7368,Z2225,Z2225⟩,Z3208,Z4155⟩⟩,⟨⟨⟨Z389,Z4563,Z389,Z389⟩,⟨Z1572,(R Z6802 u82 82),Z1572,Z1572⟩,⟨(R u112 (R u103 Z2432 103) 112),(R Z7630 u83 83),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3501⟩,⟨⟨(R Z748 u13 13),Z5453,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1852,(R (R Z6967 u70 70) u83 83),Z1852,Z1852⟩,(R u103 Z2833 103),Z3756⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6118 u83 83),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u112 Z2074 112),Z7143,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3060,Z3919⟩,⟨⟨Z1373,Z6603,Z1373,Z1373⟩,⟨(R u48 Z2254 48),(R (R Z7495 u82 82) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3260,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4266,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1380,Z6636,Z1380,Z1380⟩,⟨(R u112 Z2273 112),(R (R Z7500 u82 82) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z404,Z4598,Z404,Z404⟩,⟨(R u32 Z1578 32),(R Z6811 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2437 112),(R Z7700 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3515⟩,⟨⟨(R u77 Z764 77),Z5503,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u98 Z1858 98),(R (R Z6984 u70 70) u89 89),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2864,Z3762⟩,⟨⟨Z1148,Z6168,Z1148,Z1148⟩,⟨(R (R Z2108 u9 9) u57 57),Z7151,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3077,Z3979⟩⟩,⟨⟨⟨Z186,Z4346,Z186,Z186⟩,⟨(R u32 Z1426 32),Z6703,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2319 u13 13),(R Z7539 u82 82),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3326⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4698,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),Z6858,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7730 u89 89),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3578⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5706,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1934,(R Z7015 u70 70),Z1934,Z1934⟩,(R u113 Z2924 113),Z3813⟩,⟨⟨(R u32 Z1206 32),(R Z6378 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z7313 u82 82),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3115,Z4031⟩⟩,⟨⟨⟨Z261,Z4418,Z261,Z261⟩,⟨(R u21 Z1471 21),Z6732,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2349 48),(R Z7560 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3382⟩,⟨⟨Z600,Z4979,Z600,Z600⟩,⟨(R u96 Z1656 96),(R Z6894 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7792,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3649⟩,⟨⟨Z1005,Z5865,Z1005,Z1005⟩,⟨(R u103 Z2017 103),(R Z7087 u82 82),(R u103 Z2017 103),(R u103 Z2017 103)⟩,Z2984,Z3852⟩,⟨⟨(R u96 Z1244 96),(R Z6426 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2204,(R Z7344 u89 89),Z2204,Z2204⟩,Z3179,Z4102⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4502,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1535 32),Z6773,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),(R Z7603 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩,⟨⟨Z671,Z5376,Z671,Z671⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6954 u70 70) u82 82),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7828,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3706⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z6028,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u48 Z2047 48),(R Z7105 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3025 u51 51) u57 57),Z3875⟩,⟨⟨Z1325,(R Z6520 u89 89),Z1325,Z1325⟩,⟨Z2230,Z7381,Z2230,Z2230⟩,Z3235,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4290,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1407 u83 83) u89 89),Z6652,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z7516 u82 82) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z501 74),Z4615,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1582 32),(R Z6815 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7706 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3522⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5597,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1869,(R (R Z6990 u70 70) u89 89),Z1869,Z1869⟩,Z2870,Z3767⟩,⟨⟨(R u21 Z1160 21),Z6276,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7156,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3086,Z3990⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4358,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),(R Z6713 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u77 Z2331 77),(R Z7544 u82 82),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3333⟩,⟨⟨Z548,Z4711,Z548,Z548⟩,⟨(R u32 Z1642 32),Z6870,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2645,Z7771,Z2645,Z2645⟩,Z3595⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5759,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1962 98),(R Z7022 u70 70),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u113 Z2936 113),Z3822⟩,⟨⟨(R u32 Z1215 32),(R Z6386 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u74 Z2178 74),(R Z7317 u82 82),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3132,Z4043⟩⟩,⟨⟨⟨Z267,Z4446,Z267,Z267⟩,⟨(R u77 Z1502 77),Z6739,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2359 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3394⟩,⟨⟨Z616,Z5056,Z616,Z616⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6898 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,Z7799,Z2734,Z2734⟩,Z3654⟩,⟨⟨Z1035,Z5930,Z1035,Z1035⟩,⟨(R u103 Z2021 103),(R Z7091 u82 82),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2994 u114 114),Z3859⟩,⟨⟨Z1255,(R Z6430 u83 83),Z1255,Z1255⟩,⟨Z2209,(R Z7349 u89 89),Z2209,Z2209⟩,Z3189,Z4122⟩⟩,⟨⟨⟨Z357,Z4530,Z357,Z357⟩,⟨(R u96 Z1549 96),Z6778,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),(R Z7618 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3464⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5414,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R Z1839 u34 34),(R (R Z6958 u70 70) u82 82),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2787,Z7836,Z2787,Z2787⟩,Z3716⟩,⟨⟨(R u21 Z1099 21),(R Z6076 u70 70),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z7122 u89 89),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R Z3046 u115 115),Z3880⟩,⟨⟨(R u74 Z1352 74),(R Z6532 u89 89),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2238,Z7393,Z2238,Z2238⟩,Z3250,Z4210⟩⟩⟩,⟨⟨⟨⟨Z153,Z4306,Z153,Z153⟩,⟨(R (R Z1412 u83 83) u89 89),Z6672,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z7520 u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3318⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4662,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1602 96),(R Z6833 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),(R Z7711 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5668,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1896 u53 53),(R Z7004 u70 70),(R Z1896 u53 53),(R Z1896 u53 53)⟩,Z2879,Z3774⟩,⟨⟨Z1167,Z6288,Z1167,Z1167⟩,⟨(R Z2159 u10 10),Z7162,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3099,Z4002⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4370,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1450 96),(R Z6722 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,(R Z7550 u82 82),Z2335,Z2335⟩,Z3351⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4723,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1647 96),Z6880,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7775,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3615⟩,⟨⟨Z989,Z5787,Z989,Z989⟩,⟨(R u103 Z2006 103),(R Z7034 u70 70),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2959,Z3826⟩,⟨⟨(R u32 Z1221 32),(R Z6395 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z7324 u83 83),Z2189,Z2189⟩,Z3147,Z4062⟩⟩,⟨⟨⟨Z300,Z4466,Z300,Z300⟩,⟨(R u32 Z1520 32),Z6744,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R (R Z7584 u83 83) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3424⟩,⟨⟨(R u77 Z652 77),Z5235,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6924 u70 70),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2754,Z7803,Z2754,Z2754⟩,Z3663⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z5978 u83 83),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u103 Z2025 103),(R (R Z7096 u83 83) u89 89),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2999,Z3863⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6435 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2218,Z7364,Z2218,Z2218⟩,Z3205,Z4134⟩⟩,⟨⟨⟨Z378,Z4547,Z378,Z378⟩,⟨(R u96 Z1559 96),(R Z6799 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z7624 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3496⟩,⟨⟨(R Z745 u13 13),Z5439,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u98 Z1846 98),(R (R Z6964 u70 70) u83 83),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u103 Z2821 103),Z3735⟩,⟨⟨(R u21 Z1104 21),(R Z6100 u70 70),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u112 Z2070 112),Z7137,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3051 u115 115),Z3885⟩,⟨⟨Z1364,Z6592,Z1364,Z1364⟩,⟨(R u48 Z2248 48),(R (R Z7492 u82 82) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3254,Z4234⟩⟩⟩,⟨⟨⟨⟨Z161,Z4322,Z161,Z161⟩,⟨(R u32 Z1419 32),Z6688,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,(R Z7534 u82 82),Z2306,Z2306⟩,Z3322⟩,⟨⟨Z518,Z4678,Z518,Z518⟩,⟨(R u96 Z1606 96),Z6850,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),(R Z7716 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3561⟩,⟨⟨Z895,Z5692,Z895,Z895⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7009 u70 70),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2890,Z3797⟩,⟨⟨(R Z1198 u85 85),(R (R Z6359 u82 82) u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2166 74),Z7168,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3104,Z4015⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4398,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1457 96),(R Z6726 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u77 Z2340 77),(R Z7555 u82 82),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3359⟩,⟨⟨Z590,Z4848,Z590,Z590⟩,⟨(R u96 Z1651 96),(R (R Z6888 u70 70) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2671,Z7784,Z2671,Z2671⟩,Z3619⟩,⟨⟨Z993,Z5849,Z993,Z993⟩,⟨(R u103 Z2013 103),Z7067,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z2968 u50 50) u57 57),Z3830⟩,⟨⟨(R u96 Z1236 96),(R (R Z6405 u83 83) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2199,(R Z7328 u83 83),Z2199,Z2199⟩,(R Z3156 u117 117),Z4078⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),Z4486,(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨(R u32 Z1530 32),(R Z6765 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2378 112),(R Z7599 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5353,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R Z6950 u70 70) u82 82),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨Z2774,Z7810,Z2774,Z2774⟩,Z3670⟩,⟨⟨(R u21 Z1056 21),Z6005,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u103 Z2029 103),(R Z7101 u83 83),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3018,Z3869⟩,⟨⟨Z1312,(R Z6448 u83 83),Z1312,Z1312⟩,⟨Z2226,Z7373,Z2226,Z2226⟩,Z3210,Z4166⟩⟩,⟨⟨⟨Z398,Z4566,Z398,Z398⟩,⟨(R u32 Z1574 32),(R Z6804 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),(R Z7632 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3503⟩,⟨⟨Z749,Z5464,Z749,Z749⟩,⟨Z1853,(R (R Z6968 u70 70) u83 83),Z1853,Z1853⟩,(R (R Z2835 u115 115) u117 117),Z3758⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z6136,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2076 112),Z7145,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3061,Z3951⟩,⟨⟨Z1374,Z6608,Z1374,Z1374⟩,⟨(R u48 Z2259 48),(R (R Z7496 u82 82) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3261,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4270,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1381,Z6640,Z1381,Z1381⟩,⟨(R u112 Z2274 112),(R (R Z7513 u82 82) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z405 u70 70),Z4606,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1579 32),(R Z6812 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2456 48),(R Z7701 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3517⟩,⟨⟨(R u77 Z765 77),Z5505,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u98 Z1859 98),(R (R Z6985 u70 70) u89 89),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2865,Z3763⟩,⟨⟨(R u21 Z1149 21),(R Z6244 u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7153,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3078,Z3982⟩⟩,⟨⟨⟨Z187,Z4350,Z187,Z187⟩,⟨(R u32 Z1430 32),Z6704,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,(R Z7540 u82 82),Z2326,Z2326⟩,Z3327⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4703,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),Z6859,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2519 113),(R Z7732 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5707,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u98 Z1951 98),(R Z7017 u70 70),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2927 113),Z3816⟩,⟨⟨(R u32 Z1209 32),(R Z6379 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2172 74),(R Z7314 u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3121,Z4035⟩⟩,⟨⟨⟨Z262,Z4422,Z262,Z262⟩,⟨(R u21 Z1477 21),(R Z6734 u82 82),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2350 48),(R Z7562 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3384⟩,⟨⟨Z601,Z4985,Z601,Z601⟩,⟨(R u96 Z1657 96),(R Z6895 u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7793,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3651⟩,⟨⟨Z1008,Z5870,Z1008,Z1008⟩,⟨(R u103 Z2018 103),(R Z7088 u82 82),(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2985,Z3854⟩,⟨⟨(R u96 Z1245 96),(R Z6427 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,(R Z7345 u89 89),Z2205,Z2205⟩,Z3181,Z4106⟩⟩,⟨⟨⟨Z353,Z4506,Z353,Z353⟩,⟨(R u96 Z1546 96),Z6775,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z7605 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5381,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1818,(R (R Z6955 u70 70) u82 82),Z1818,Z1818⟩,⟨(R (R Z2783 u114 114) u117 117),Z7829,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3707⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z6040 u70 70),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u48 Z2048 48),(R Z7106 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3032,Z3876⟩,⟨⟨(R Z1330 u10 10),(R Z6524 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2232,Z7386,Z2232,Z2232⟩,Z3236,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4298,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6656,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z7517 u82 82) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z504 74),Z4618,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1599 96),(R Z6816 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R Z7707 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3524⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5649,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R Z7001 u70 70),Z1871,Z1871⟩,Z2872,Z3769⟩,⟨⟨(R u21 Z1161 21),Z6284,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7157,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3088,Z3991⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4362,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R (R Z6717 u70 70) u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,(R Z7545 u82 82),Z2332,Z2332⟩,Z3335⟩,⟨⟨Z557,Z4714,Z557,Z557⟩,⟨(R u96 Z1643 96),Z6871,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2646,Z7772,Z2646,Z2646⟩,Z3596⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5775,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1967 98),(R Z7028 u70 70),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R Z2942 u89 89),Z3823⟩,⟨⟨(R u32 Z1216 32),(R Z6388 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 Z2179 98),(R Z7318 u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3134,Z4046⟩⟩,⟨⟨⟨Z269,Z4455,Z269,Z269⟩,⟨(R u77 Z1508 77),Z6740,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2360 48),(R (R Z7581 u83 83) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3395⟩,⟨⟨(R u77 Z646 77),Z5137,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6899 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2748,Z7800,Z2748,Z2748⟩,Z3656⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z5956 u70 70),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u103 Z2022 103),(R Z7092 u82 82),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2996 u114 114),Z3860⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6431 u83 83),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2212,(R Z7350 u89 89),Z2212,Z2212⟩,Z3190,Z4126⟩⟩,⟨⟨⟨Z359,Z4538,Z359,Z359⟩,⟨(R u96 Z1556 96),(R (R Z6793 u82 82) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2407 48),(R Z7619 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3465⟩,⟨⟨Z724,Z5416,Z724,Z724⟩,⟨(R Z1840 u34 34),(R (R (R Z6960 u70 70) u83 83) u89 89),(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z2796,Z3718⟩,⟨⟨(R u21 Z1100 21),(R Z6084 u70 70),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z7123 u89 89),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,(R Z3047 u115 115),Z3881⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6572,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2240,Z7395,Z2240,Z2240⟩,Z3251,Z4218⟩⟩⟩,⟨⟨⟨⟨Z158,Z4310,Z158,Z158⟩,⟨Z1413,Z6676,Z1413,Z1413⟩,⟨Z2292,(R (R Z7521 u82 82) u89 89),Z2292,Z2292⟩,Z3319⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4667,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1603 96),(R Z6834 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R Z7712 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3557⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5669,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1897 u39 39) u53 53),(R Z7005 u70 70),(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,Z2885,Z3793⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6292,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7164,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3100,Z4006⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4374,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1451 96),(R Z6723 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u77 Z2337 77),(R Z7551 u82 82),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3352⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4726,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),Z6883,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7776,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3616⟩,⟨⟨Z990,Z5788,Z990,Z990⟩,⟨(R u103 Z2007 103),(R Z7055 u83 83),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2962,Z3827⟩,⟨⟨(R u96 Z1229 96),(R Z6396 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2191,(R Z7325 u83 83),Z2191,Z2191⟩,(R Z3152 u117 117),Z4066⟩⟩,⟨⟨⟨Z308,Z4470,Z308,Z308⟩,⟨(R u32 Z1521 32),Z6745,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R (R Z7585 u83 83) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3432⟩,⟨⟨(R u77 Z653 77),Z5241,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6930 u70 70),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7805,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3665⟩,⟨⟨(R Z1041 u82 82),(R Z5980 u83 83),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u103 Z2026 103),(R Z7098 u83 83),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3005,Z3864⟩,⟨⟨Z1307,(R Z6437 u83 83),Z1307,Z1307⟩,⟨Z2223,Z7366,Z2223,Z2223⟩,Z3206,Z4142⟩⟩,⟨⟨⟨Z379,Z4550,Z379,Z379⟩,⟨(R u96 Z1560 96),(R Z6800 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R Z7625 u83 83),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3498⟩,⟨⟨(R Z746 u13 13),Z5440,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u98 Z1847 98),(R (R Z6965 u70 70) u83 83),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2822,Z3737⟩,⟨⟨(R u21 Z1105 21),(R Z6113 u82 82),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2071 112),Z7138,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3052,Z3886⟩,⟨⟨Z1369,Z6600,Z1369,Z1369⟩,⟨(R u48 Z2249 48),(R (R Z7493 u82 82) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3256,Z4238⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4326,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1420 32),Z6692,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2312,(R Z7536 u82 82),Z2312,Z2312⟩,Z3323⟩,⟨⟨Z519,Z4682,Z519,Z519⟩,⟨(R u96 Z1607 96),Z6852,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),(R Z7718 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3563⟩,⟨⟨Z897,Z5697,Z897,Z897⟩,⟨Z1924,(R Z7011 u70 70),Z1924,Z1924⟩,Z2891,Z3799⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z6360 u82 82) u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u98 Z2167 98),(R (R Z7307 u82 82) u83 83),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3105,Z4023⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4406,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1458 96),(R Z6728 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u77 Z2341 77),(R Z7556 u82 82),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3373⟩,⟨⟨(R Z591 u10 10),Z4900,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1652 96),(R (R Z6890 u70 70) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2672,Z7786,Z2672,Z2672⟩,Z3620⟩,⟨⟨Z996,Z5852,Z996,Z996⟩,⟨(R u103 Z2014 103),(R (R Z7082 u82 82) u83 83),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R (R Z2970 u50 50) u57 57),Z3831⟩,⟨⟨(R u96 Z1238 96),(R (R Z6408 u83 83) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2200,(R Z7329 u83 83),Z2200,Z2200⟩,(R Z3157 u117 117),Z4082⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4490,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u32 Z1532 32),(R Z6766 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R Z7600 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5359,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6951 u70 70) u82 82),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2775,Z7822,Z2775,Z2775⟩,Z3699⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6008,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2030,(R Z7102 u83 83),Z2030,Z2030⟩,(R (R Z3020 u51 51) u57 57),Z3870⟩,⟨⟨Z1314,(R Z6508 u89 89),Z1314,Z1314⟩,⟨Z2227,Z7375,Z2227,Z2227⟩,Z3211,Z4175⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4574,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u32 Z1575 32),(R Z6805 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R Z7697 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3505⟩,⟨⟨(R u77 Z761 77),Z5480,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1854,(R (R Z6969 u70 70) u83 83),Z1854,Z1854⟩,Z2840,Z3759⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z6144,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2083,Z7146,Z2083,Z2083⟩,Z3067,Z3967⟩,⟨⟨Z1375,Z6612,Z1375,Z1375⟩,⟨(R u48 Z2260 48),(R (R Z7497 u82 82) u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3262,Z4254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22407 ok22407)
