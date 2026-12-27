import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810737553325326360) (lf 90117) (lf 90117)) (node (lf 11363716799950966136882) (lf 9371909859828724056118) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443449557) (lf 7748308127873434304524) (lf 16443449557) (lf 16443449557)) (node (lf 114852675792889672658419804) (lf 127550328553508) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745239183) (lf 918829992434565166) (lf 11745239183) (lf 11745239183)) (node (lf 137451571470490) (lf 17248124940) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241820701) (lf 1062927584633061390) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 1126029657402867750) (lf 3408145) (lf 3408145))) (node (node (lf 1270064574820999178) (lf 981901277938794580) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1459212463857246212) (lf 15838576673) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139104127393965) (lf 7305604289999667413014) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522881) (lf 1108013059601662002) (lf 3522881) (lf 3522881))) (node (node (lf 127555698294953) (lf 9297942731852075089960) (lf 127555698294953) (lf 127555698294953)) (node (lf 1062963875027648652) (lf 8559964864919107715080) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1135043461982863572) (lf 891797393312628762) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3482023))) (node (node (node (lf 9740061028098951421956) (lf 810737553593761820) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 65424633159703) (lf 9298086866831360507980) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 9395650572) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186634616894) (lf 1071984262045827108) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 114908697059469) (lf 981891933230809140) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685058221) (lf 141297310908438) (lf 12685058221) (lf 12685058221)) (node (lf 761937) (lf 9529868302) (lf 761937) (lf 761937)) (node (lf 3277083) (lf 108864805060676) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663781805736280076) (lf 1117012567442522202) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14564253833) (lf 141303753916466) (lf 14564253833) (lf 14564253833)) (node (lf 140203907735759) (lf 1044917583901671446) (lf 140203907735759) (lf 140203907735759)) (node (lf 3244363) (lf 9076897070334237114436) (lf 3244363) (lf 3244363))) (node (node (lf 1433647) (lf 8855355984270085161004) (lf 1433647) (lf 1433647)) (node (lf 130855844044942) (lf 74770146426888) (lf 130855844044942) (lf 130855844044942)) (node (lf 135805995245751) (lf 891797393312727066) (lf 135805995245751) (lf 135805995245751)) (lf 3449251))) (node (node (node (lf 9597722763) (lf 819747502097350696) (lf 9597722763) (lf 9597722763)) (node (lf 3825639449) (lf 9372081013107238862932) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 9002902897670079692812) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 16509747238) (lf 2105599) (lf 2105599))) (node (node (lf 14228357272) (lf 1144014369366392867) (lf 14228357272) (lf 14228357272)) (node (lf 1564859) (lf 1056804) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 1098956382189010958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 129756465823826) (lf 3260711) (lf 3260711))) (node (node (lf 270361) (lf 6641512492847125954576) (lf 270361) (lf 270361)) (node (lf 7181295693) (lf 1157554862176436328) (lf 7181295693) (lf 7181295693)) (node (lf 111225898279995991730552880) (lf 1071939182068645910) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424599) (lf 9076870068527682142312) (lf 3424599) (lf 3424599))) (node (node (lf 3288719405) (lf 9150404811357684154414) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 1125974681820905480) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456441) (lf 8707809043382299934746) (lf 136905775456441) (lf 136905775456441)) (lf 3359103))) (node (node (node (lf 112710479093899) (lf 837764099630121004) (lf 112710479093899) (lf 112710479093899)) (node (lf 1531963) (lf 141303619682337) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 8559964868217642598414) (lf 6376087635) (lf 6376087635)) (node (lf 3449251) (lf 945864778902454310) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028833030774806) (lf 1080976071694614604) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564849) (lf 141303753916454) (lf 1564849) (lf 1564849)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 137454926381166) (lf 3326259) (lf 3326259))) (node (node (lf 1384489) (lf 9150404799263056248856) (lf 1384489) (lf 1384489)) (node (lf 6241755205) (lf 9076428662987640897544) (lf 6241755205) (lf 6241755205)) (node (lf 16846315731) (lf 9224443976037650251798) (lf 16846315731) (lf 16846315731)) (lf 3178857)) (node (node (lf 16174686381) (lf 9371927869829187059758) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954113218) (lf 9224254817156718952456) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13946306041455445753914) (lf 127550328455204) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 918823943845543952)))) (node (node (node (node (lf 1335435) (lf 918823944382414872) (lf 1335435) (lf 1335435)) (node (lf 134153036562613) (lf 9372080996614564446262) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106587207) (lf 84671790792716) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792886373586534460) (lf 891820483057057828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13892968591) (lf 963865988708352046) (lf 13892968591) (lf 13892968591)) (node (lf 4094124077) (lf 1157559254048997388) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1125977980355772430) (lf 6376087639) (lf 6376087639)) (node (lf 3162391) (lf 1108019656671526950) (lf 3162391) (lf 3162391))) (node (node (lf 12550643867) (lf 1135023665269669972) (lf 12550643867) (lf 12550643867)) (node (lf 21878128711) (lf 16375513121) (lf 21878128711) (lf 21878128711)) (node (lf 1135037413930401964) (lf 9224065673668950442006) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3227973) (lf 1126030756914511922) (lf 3227973) (lf 3227973))) (node (node (lf 1044936280432255112) (lf 9297996775047603634216) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449731143) (lf 84671522357256) (lf 7449731143) (lf 7449731143)) (node (lf 1135043461982617780) (lf 1125984577425555482) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3195253))) (node (node (node (lf 1188972293469110281) (lf 927831143905607708) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 135802505322647) (lf 9298239989218691383372) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 127552744914956) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204578889919) (lf 1126029657402867748) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97316510998665) (lf 1144013272338382900) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091053) (lf 1157560354231730198) (lf 16980091053) (lf 16980091053)) (node (lf 2105561) (lf 127552879132686) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 130855037943876) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 1135039058432458864) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638143173) (lf 1157555959272161348) (lf 15638143173) (lf 15638143173)) (node (lf 1144046262788374734) (lf 10066739222) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3391821) (lf 8707908146763358076998) (lf 3391821) (lf 3391821))) (node (node (lf 61026049777679) (lf 8855364991469339918380) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 1062924286098178056) (lf 5436465229) (lf 5436465229)) (node (lf 1117028513516011702) (lf 1071941381091901466) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3187075))) (node (node (node (lf 1155085) (lf 954855490918711336) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 9372062999808240975958) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 9076842996352382992396) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 127550328553510) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 927843788759089210) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 141302814277668) (lf 17114325175) (lf 17114325175)) (node (lf 16712081641) (lf 8560172033800502018062) (lf 16712081641) (lf 16712081641)) (node (lf 3424553) (lf 137453047332946) (lf 3424553) (lf 3424553))) (node (node (lf 319523) (lf 9150341744470226436112) (lf 319523) (lf 319523)) (node (lf 7181279243) (lf 1157562558757945448) (lf 7181279243) (lf 7181279243)) (node (lf 132507192107185) (lf 8560172038198548529174) (lf 132507192107185) (lf 132507192107185)) (node (lf 3408225) (lf 9224471044914414518380) (lf 3408225) (lf 3408225))) (node (node (lf 3288703017) (lf 8043618181331607306286) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 115457848393736) (lf 1728595) (lf 1728595)) (node (lf 136905641107641) (lf 9003056027753991962650) (lf 136905641107641) (lf 136905641107641)) (lf 3473791))) (node (node (node (lf 112711552868493) (lf 927848737165393964) (lf 112711552868493) (lf 112711552868493)) (node (lf 67624193450035) (lf 9127075848) (lf 67624193450035) (lf 67624193450035)) (node (lf 8255135771) (lf 9076473702282449567758) (lf 8255135771) (lf 8255135771)) (node (lf 3178761) (lf 1107994367903711270) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 1144026468625399884) (lf 12416393367) (lf 12416393367)) (node (lf 2105533) (lf 2105394) (lf 2105533) (lf 2105533)) (node (lf 68726792478797) (lf 8781713106670514438158) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359031) (lf 891820483057057842) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128487) (lf 9372062965723380514840) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241755149) (lf 78074452492296) (lf 6241755149) (lf 6241755149)) (node (lf 68727597867061) (lf 10335059994) (lf 68727597867061) (lf 68727597867061)) (lf 3178861)) (node (node (lf 8855234388183685070992) (lf 9372080992216517935150) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995625029) (lf 8707908112678497615880) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204713140459) (lf 137447141064740) (lf 140204713140459) (lf 140204713140459)) (lf 963877532305375248)))) (node (node (node (node (lf 2483101701) (lf 981874339165716504) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508519) (lf 9371909862027747311674) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 76968364376076) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606975724) (lf 1044943972181000228) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 44531361882121) (lf 1116988376039227438) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107765) (lf 17248141326) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 891790796242862094) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 13288128562) (lf 3293463) (lf 3293463))) (node (node (lf 120409073885339) (lf 1080981569252753494) (lf 120409073885339) (lf 120409073885339)) (node (lf 117661570228418) (lf 17248993398) (lf 117661570228418) (lf 117661570228418)) (node (lf 62129856929839) (lf 891795194289356822) (lf 62129856929839) (lf 62129856929839)) (node (lf 3162439) (lf 9076689904751377694788) (lf 3162439) (lf 3162439))) (node (node (lf 130304007577741) (lf 9371927866530652176424) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731087) (lf 7748326140072920563720) (lf 7449731087) (lf 7449731087)) (node (lf 66528440148023) (lf 115459056353306) (lf 66528440148023) (lf 66528440148023)) (lf 3162487))) (node (node (node (lf 92369178460297) (lf 1116982328255512604) (lf 92369178460297) (lf 92369178460297)) (node (lf 135252279746710) (lf 9372081008709192351820) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804116066455) (lf 135249326424076) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619838) (lf 409638) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 936845489248256140) (lf 954863187500105782) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4228341815) (lf 17248239642) (lf 4228341815) (lf 4228341815)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 115462009143366) (lf 3195173) (lf 3195173))) (node (node (lf 12819062935) (lf 1135043456478969976) (lf 12819062935) (lf 12819062935)) (node (lf 15638143113) (lf 1157552660871446598) (lf 15638143113) (lf 15638143113)) (node (lf 1144045712696787118) (lf 127553416003606) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3227987) (lf 9076897071433748742214) (lf 3227987) (lf 3227987))) (node (node (lf 131404458745999) (lf 9298276000423524368428) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448785) (lf 9127116808) (lf 5436448785) (lf 5436448785)) (node (lf 66528440393833) (lf 8560172040397571784730) (lf 66528440393833) (lf 66528440393833)) (lf 3342715))) (node (node (node (lf 42334217707533) (lf 981891932425502760) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 9298276025712291807322) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 9076870017950147264524) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 137447141163046) (lf 3227907) (lf 3227907))) (node (node (lf 1252047979033067543) (lf 1080966176089964602) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516145) (lf 1056806) (lf 516145) (lf 516145)) (node (lf 136355549880488) (lf 9224254820455253835790) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359023) (lf 135255500439656) (lf 3359023) (lf 3359023))) (node (node (lf 88253503491431971867082756) (lf 9372026932528314974224) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7181393931) (lf 1108016358136594465) (lf 7181393931) (lf 7181393931)) (node (lf 9445818464107210014928) (lf 8560181045397803286550) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3514795)) (node (node (lf 7583703081) (lf 9298086850338686091310) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 134149546344456) (lf 185823505580115) (lf 185823505580115)) (node (lf 9445854496202495295672) (lf 9224434971037418749978) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 734172510832263184))) (node (node (node (lf 918828891648401546) (lf 981891932693938220) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 94905178124558541550665754) (lf 1157552656710696968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453652033690) (lf 8559982882616152113166) (lf 137453652033690) (lf 137453652033690)) (node (lf 3293449) (lf 1108000964973576230) (lf 3293449) (lf 3293449))) (node (node (lf 12416393353) (lf 1080977167783411747) (lf 12416393353) (lf 12416393353)) (node (lf 1153025970829459632) (lf 13288128545) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 68727060930605) (lf 9076870019049658892302) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 1098986069003108402) (lf 3473723) (lf 3473723))) (node (node (lf 57727649128485) (lf 7822338307344378200092) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 8559928836122088685576) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675407239156768820) (lf 945840589646364698) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3244399)) (node (node (lf 1378133375436873762) (lf 9372026952319524274228) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 12544308438262711230532) (lf 9224434961141814099976) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9372081034555501134042) (lf 14093533220) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 1116982327450206224)))) (node (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258023) (lf 9372026955618059157562) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 9395552268) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 1044950569250865188) (lf 2089087) (lf 2089087))) (node (node (lf 82209907429036952849072136) (lf 918833290969448500) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107381) (lf 1157559254183215118) (lf 12685107381) (lf 12685107381)) (node (lf 778321) (lf 1071934784022036494) (lf 778321) (lf 778321)) (node (lf 3473689) (lf 15972810802) (lf 3473689) (lf 3473689))) (node (node (lf 120409073868939) (lf 1144031966183538774) (lf 120409073868939) (lf 120409073868939)) (node (lf 13356277897) (lf 141301337702450) (lf 13356277897) (lf 13356277897)) (node (lf 69826438324271) (lf 1125982378402283542) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293511) (lf 9076843027138708570180) (lf 3293511) (lf 3293511))) (node (node (lf 129754184654988) (lf 9371765739143089799212) (lf 129754184654988) (lf 129754184654988)) (node (lf 131405666967695) (lf 9002704737087451774984) (lf 131405666967695) (lf 131405666967695)) (node (lf 1684412239320891446) (lf 134150754304026) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3309943))) (node (node (node (lf 106507) (lf 774711505823563816) (lf 106507) (lf 106507)) (node (lf 3825655849) (lf 9298239990318203011150) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270018969750) (lf 8707745985290935238668) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056895) (lf 15570108454) (lf 1056895) (lf 1056895))) (node (node (lf 14295474329) (lf 981884785264377910) (lf 14295474329) (lf 14295474329)) (node (lf 8523341879) (lf 1071941381091762202) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 945833992576712718) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245))) (node (node (lf 12751945878) (lf 1144050657881211000) (lf 12751945878) (lf 12751945878)) (node (lf 1044953874094915720) (lf 1157552661676752978) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129722695729) (lf 135249997512726) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391829) (lf 8781713156148537688168) (lf 3391829) (lf 3391829))) (node (node (lf 1071961176731410574) (lf 7600878309163263246382) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948559) (lf 1062924286098194440) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554793) (lf 8560181047596826542106) (lf 136905775554793) (lf 136905775554793)) (lf 3441021))) (node (node (node (lf 86321394720907) (lf 1144006675268616232) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416524441) (lf 9372081028500401651824) (lf 12416524441) (lf 12416524441)) (node (lf 2040025) (lf 82472901722126) (lf 2040025) (lf 2040025)) (node (lf 3318163) (lf 1071964470836232230) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 927853684363739212) (lf 14429905047) (lf 14429905047)) (node (lf 466993) (lf 141301337702438) (lf 466993) (lf 466993)) (node (lf 893035) (lf 9002902898769591320590) (lf 893035) (lf 893035)) (node (lf 3195187) (lf 135255768875116) (lf 3195187) (lf 3195187))) (node (node (lf 30239724216359) (lf 8043483061248158040088) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246157188972554) (lf 630578717172793352) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16846332147) (lf 9076843001849941131286) (lf 16846332147) (lf 16846332147)) (lf 3228003)) (node (node (lf 11879702673) (lf 9371909855430677545006) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 1044909887320375304) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727731871803) (lf 3355754532) (lf 68727731871803) (lf 68727731871803)) (lf 783715955024183312))) (node (node (node (lf 1216014781417381898) (lf 1144008874291871788) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 104466222637210) (lf 1157562552315494408) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869901) (lf 9529753614) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 1099005860212703270) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1135020368882270286) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 17248698450) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845393964) (lf 9224480000436622770190) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3408193) (lf 1071965570347876402) (lf 3408193) (lf 3408193))) (node (node (lf 89464347826477860678565896) (lf 9372062967922403770396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129756332400836) (lf 9076437670186895654920) (lf 129756332400836) (lf 129756332400836)) (node (lf 139104933028053) (lf 1098962979258662938) (lf 139104933028053) (lf 139104933028053)) (lf 3375473)) (node (node (lf 33538661834789) (lf 9371864823832450269238) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295916741) (lf 9224479997138087886856) (lf 14295916741) (lf 14295916741)) (node (lf 9298289549712696230074) (lf 16375513124) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878287699444989976))))) (node (node (node (node (node (lf 286725) (lf 819744752580083736) (lf 286725) (lf 286725)) (node (lf 11363716799950966136868) (lf 9371927874227233570870) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416773) (lf 8707538819708075819020) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672658419772) (lf 130849266090020) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892722831) (lf 927837191689322542) (lf 13892722831) (lf 13892722831)) (node (lf 137451705688218) (lf 1157532865769537548) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369933) (lf 1071934784022020110) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 1099009158747635750) (lf 3440913) (lf 3440913))) (node (node (lf 10404369013426366930954) (lf 981901280086278228) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14295867589) (lf 17248911468) (lf 14295867589) (lf 14295867589)) (node (lf 1135039063399416012) (lf 8559982887014198624278) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3547567) (lf 1126027458379579442) (lf 3547567) (lf 3547567))) (node (node (lf 127555161366664) (lf 9371729708147047514152) (lf 127555161366664) (lf 127555161366664)) (node (lf 1695823) (lf 9076473698983914684424) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863540) (lf 945840589646381082) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3506545))) (node (node (node (lf 1188963496839159812) (lf 819744752848519196) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 93696104730989123407855638) (lf 9298113888429124780108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 107761535320076) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186097745982) (lf 1108013059601661988) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 97316511015049) (lf 1080962877555081268) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685058205) (lf 1157532866440626198) (lf 12685058205) (lf 12685058205)) (node (lf 729169) (lf 107761669537806) (lf 729169) (lf 729169)) (node (lf 3293467) (lf 115461874925636) (lf 3293467) (lf 3293467))) (node (node (lf 10478164998020239958028) (lf 1135026963804553306) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15637995657) (lf 141304022384690) (lf 15637995657) (lf 15637995657)) (node (lf 140203907735727) (lf 1062931982679588886) (lf 140203907735727) (lf 140203907735727)) (node (lf 3260747) (lf 9224480030123436720196) (lf 3260747) (lf 3260747))) (node (node (lf 61026184060967) (lf 9150503889449974857772) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074416623758) (lf 882780298319003656) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204310192311) (lf 945840589646479386) (lf 140204310192311) (lf 140204310192311)) (lf 3473785))) (node (node (node (lf 10403029131) (lf 837761900606865448) (lf 10403029131) (lf 10403029131)) (node (lf 8120639541) (lf 9298140915524447191126) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 8707809035685718540300) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 16778215462) (lf 2105597) (lf 2105597))) (node (node (lf 14228553880) (lf 1144014371850010678) (lf 14228553880) (lf 14228553880)) (node (lf 17114325179) (lf 2105380) (lf 17114325179) (lf 17114325179)) (node (lf 1621361844068098088) (lf 1107963581577969678) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3309863) (lf 130855977467986) (lf 3309863) (lf 3309863))) (node (node (lf 270353) (lf 7822104113566684741648) (lf 270353) (lf 270353)) (node (lf 5302231051) (lf 1157559260223012968) (lf 5302231051) (lf 5302231051)) (node (lf 111225898279994892218925104) (lf 1107967979624480790) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539287) (lf 9224471042715391262824) (lf 3539287) (lf 3539287))) (node (node (lf 3288719401) (lf 9297978763947629002798) (lf 3288719401) (lf 3288719401)) (node (lf 1974481) (lf 9127215112) (lf 1974481) (lf 1974481)) (node (lf 136905775325369) (lf 9002956948562189631514) (lf 136905775325369) (lf 136905775325369)) (lf 3383707))) (node (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 33539064487963) (lf 1157502079175065608) (lf 33539064487963) (lf 33539064487963)) (node (lf 8255135827) (lf 8707538820807587446798) (lf 8255135827) (lf 8255135827)) (node (lf 3482023) (lf 1062958370958917670) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107210760) (lf 1117004868713644108) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105535) (lf 141304022384678) (lf 2105535) (lf 2105535)) (node (lf 16846266603) (lf 9003056021156922195982) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 135256305746036) (lf 3375413) (lf 3375413))) (node (node (lf 26940786663461) (lf 9371765728147973521432) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315497029) (lf 5534662808028219293704) (lf 7315497029) (lf 7315497029)) (node (lf 1126035163149394130) (lf 9076897045045469675542) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3211625)) (node (node (lf 11879653521) (lf 9150666020136072118318) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 8707754990291166740488) (lf 1744981) (lf 1744981)) (node (lf 13946297033705294348346) (lf 129749620146212) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 927831143100301328)))) (node (node (node (node (lf 1597579) (lf 927831143637172248) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 8855364999165921312826) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 8559982881516640485388) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067245805) (lf 1107993268392067108) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 927837190414786698) (lf 963877534318641198) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107771) (lf 1157560353560641548) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 9529769998) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 1126034055449444390) (lf 3211543) (lf 3211543))) (node (node (lf 14698127515) (lf 1144030864524427348) (lf 14698127515) (lf 14698127515)) (node (lf 21878194247) (lf 16375619700) (lf 21878194247) (lf 21878194247)) (node (lf 1135039063399170220) (lf 82465922514966) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3260741) (lf 1126034055449444402) (lf 3260741) (lf 3260741))) (node (node (lf 1417261) (lf 9371783751342576058408) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 693629112761401352) (lf 5302181903) (lf 5302181903)) (node (lf 2023543) (lf 10335174682) (lf 2023543) (lf 2023543)) (lf 3277173))) (node (node (node (lf 10268844169) (lf 927848736091652124) (lf 10268844169) (lf 10268844169)) (node (lf 104465954168982) (lf 9372026965513663807564) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804116164807) (lf 129751768203276) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578824383) (lf 1108016358136594468) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 114908697043081) (lf 837769597188259894) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091037) (lf 1157562553255018518) (lf 16980091037) (lf 16980091037)) (node (lf 2105553) (lf 129751902421006) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 134153572876356) (lf 3473693) (lf 3473693))) (node (node (lf 12684861581) (lf 1144046257687216240) (lf 12684861581) (lf 12684861581)) (node (lf 14564237449) (lf 1157559257807093828) (lf 14564237449) (lf 14564237449)) (node (lf 1144046262788374702) (lf 107762206408726) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3457357) (lf 9003056051943247773766) (lf 3457357) (lf 3457357))) (node (node (lf 11142328850567662002190) (lf 8855419034664868462636) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965263) (lf 1071931485487136776) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371592886) (lf 1098962979258777626) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3219847))) (node (node (node (lf 42334217674763) (lf 954870334661230632) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416639157) (lf 9372081014206750490710) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 8781713105571002810380) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 129749620244518) (lf 3187075) (lf 3187075))) (node (node (lf 152835740336151) (lf 963872585778118714) (lf 152835740336151) (lf 152835740336151)) (node (lf 1564847) (lf 141303619682340) (lf 1564847) (lf 1564847)) (node (lf 136905372803241) (lf 8707745986390446866446) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 129757942218856) (lf 3391789) (lf 3391789))) (node (node (lf 417827) (lf 7527046280379342618640) (lf 417827) (lf 417827)) (node (lf 7181393999) (lf 1157559260491448428) (lf 7181393999) (lf 7181393999)) (node (lf 132507192074449) (lf 8781532967083465801750) (lf 132507192074449) (lf 132507192074449)) (node (lf 3440993) (lf 9224480052113669275756) (lf 3440993) (lf 3440993))) (node (node (lf 3288702993) (lf 8043708253324154880046) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 127552476479496) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812360920) (lf 9224416956638909235226) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 954857689941966892) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949019) (lf 9127862280) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855771) (lf 9224047654872394416142) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211529) (lf 1126008766681628710) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 963883580894396494) (lf 14563877015) (lf 14563877015)) (node (lf 1515697) (lf 13153894433) (lf 1515697) (lf 1515697)) (node (lf 68726792478765) (lf 9003074035555431710734) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424567) (lf 945863679390810162) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999399) (lf 9372080980121890029592) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315496973) (lf 639585917232857096) (lf 7315496973) (lf 7315496973)) (node (lf 66528305913909) (lf 84665751076890) (lf 66528305913909) (lf 66528305913909)) (lf 3244397)) (node (node (lf 32439284441139) (lf 9371765743541136310324) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 8781695088973470040072) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140443) (lf 409636) (lf 140204713140443) (lf 140204713140443)) (lf 981874338628845584)))) (node (node (node (node (lf 4630585349) (lf 981891931351760920) (lf 4630585349) (lf 4630585349)) (node (lf 34638307680295) (lf 8855419042361449857082) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 9395535884) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 1062958370958917668) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 82208726765350394861289480) (lf 1144009973803499566) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094009373) (lf 1157533965415399438) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 945833992576614414) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 14093533234) (lf 3326231) (lf 3326231))) (node (node (lf 12550627467) (lf 1117010366271782998) (lf 12550627467) (lf 12550627467)) (node (lf 14027382981) (lf 16778215457) (lf 14027382981) (lf 14027382981)) (node (lf 69826572574799) (lf 1044917583901655062) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211591) (lf 9076743947946906239044) (lf 3211591) (lf 3211591))) (node (node (lf 130304812884109) (lf 9372026945722454507560) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 8559982879317617229832) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 127553684439066) (lf 69826975031351) (lf 69826975031351)) (lf 3211639))) (node (node (node (lf 1138699) (lf 1116999920441557020) (lf 1138699) (lf 1138699)) (node (lf 135252682399894) (lf 8855392031758801862734) (lf 135252682399894) (lf 135252682399894)) (node (lf 1108004270019068102) (lf 137448349712396) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118554302) (lf 13153894438) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 936845489248256136) (lf 954870335600754742) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4228341807) (lf 84665751052314) (lf 4228341807) (lf 4228341807)) (node (lf 1925315) (lf 137448483930126) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 127556637229126) (lf 3227941) (lf 3227941))) (node (node (lf 12819062927) (lf 1135043458626453624) (lf 12819062927) (lf 12819062927)) (node (lf 1044953874766020804) (lf 1157554859894734918) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1974385) (lf 129752439291926) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 9224471024023693590598) (lf 3277139) (lf 3277139))) (node (node (lf 104465417232526) (lf 9372062976718496792620) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965201) (lf 74770146443272) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 8707745992987516633114) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3375485))) (node (node (node (lf 42334217805837) (lf 1080956280485314600) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 9372063002007264231514) (lf 12416622761) (lf 12416622761)) (node (lf 1777877) (lf 5682272792713718054926) (lf 1777877) (lf 1777877)) (node (lf 3252619) (lf 945863679390810150) (lf 3252619) (lf 3252619))) (node (node (lf 152837888065559) (lf 1116994973108994106) (lf 152837888065559) (lf 152837888065559)) (node (lf 499769) (lf 2105382) (lf 499769) (lf 499769)) (node (lf 1925227) (lf 7748524301755060109326) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 137454523727976) (lf 3457327) (lf 3457327))) (node (node (lf 10773096719422698307588) (lf 9372062961325334003728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1486237360290627594) (lf 1157562559563251828) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 9445818464106941382832) (lf 9076689879462610255894) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539297)) (node (node (lf 7583703057) (lf 9371873826633658515502) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 135249057988616) (lf 185823505596499) (lf 185823505596499)) (node (lf 2056315) (lf 9224443978236673507354) (lf 2056315) (lf 2056315)) (lf 878287698908119056))) (node (node (node (lf 918828892453707914) (lf 1080958479508570156) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11585104751533025091610) (lf 1157554855733985288) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16779010202) (lf 8707556835206096961550) (lf 16779010202) (lf 16779010202)) (node (lf 3326217) (lf 1126015363751493670) (lf 3326217) (lf 3326217))) (node (node (lf 14563877001) (lf 1080977171206242382) (lf 14563877001) (lf 14563877001)) (node (lf 1614019) (lf 13288611910) (lf 1614019) (lf 1614019)) (node (lf 62129722466349) (lf 9224443971639603740686) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 1107993268392067122) (lf 3522875) (lf 3522875))) (node (node (lf 57728185999397) (lf 9298077833243826683932) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 8707502788712033533960) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675405039931916340) (lf 1044919782924910618) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3285391)) (node (node (lf 1482805) (lf 9372062981116543303732) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 9003083039456151584776) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372081034555501134010) (lf 15570108452) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1134996725959720976)))) (node (node (node (node (lf 1122313) (lf 1135014318682636312) (lf 1122313) (lf 1122313)) (node (lf 65424633258007) (lf 9298276008120105762874) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 882782497342275596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243729007) (lf 1108000964973576228) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 82209907429036952849055752) (lf 927840490224205876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107373) (lf 1157560353694859278) (lf 12685107373) (lf 12685107373)) (node (lf 1056863) (lf 1098956382188912654) (lf 1056863) (lf 1056863)) (node (lf 3490073) (lf 16375513138) (lf 3490073) (lf 3490073))) (node (node (lf 981886983818403978) (lf 1080983768276009050) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15638077639) (lf 141302814277682) (lf 15638077639) (lf 15638077639)) (node (lf 69826438094895) (lf 10066640918) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342663) (lf 9076861041537218084932) (lf 3342663) (lf 3342663))) (node (node (lf 1062952877965025420) (lf 7527109346167288709164) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405532684431) (lf 9224065665972369047560) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684415537855774774) (lf 135250265948186) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3375481))) (node (node (node (lf 1812062219) (lf 783718705078321192) (lf 1812062219) (lf 1812062219)) (node (lf 3825655833) (lf 9372062995410194464846) (lf 3825655833) (lf 3825655833)) (node (lf 1108003719927611542) (lf 9076680866765797359628) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056893) (lf 15838576678) (lf 1056893) (lf 1056893))) (node (node (lf 14295670937) (lf 1080963977066709046) (lf 14295670937) (lf 14295670937)) (node (lf 8523341871) (lf 1157562553523453978) (lf 8523341871) (lf 8523341871)) (node (lf 1597603) (lf 1044913185855258638) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407))) (node (node (lf 12751945870) (lf 1144052854756982908) (lf 12751945870) (lf 12751945870)) (node (lf 1044953874766020744) (lf 1157554860700041298) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 111225898279995991999184976) (lf 137449020801046) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3424597) (lf 9076861061328427384936) (lf 3424597) (lf 3424597))) (node (node (lf 1071961176731410574) (lf 7822239238048180518958) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448465) (lf 1071931485487153160) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554777) (lf 9002902905366661087258) (lf 136905775554777) (lf 136905775554777)) (lf 3473789))) (node (node (node (lf 95117487743115) (lf 783720904101576748) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 1777817) (lf 675618012786769934) (lf 1777817) (lf 1777817)) (node (lf 3326211) (lf 1098986069003108390) (lf 3326211) (lf 3326211))) (node (node (lf 117659959230615) (lf 963882481382768716) (lf 117659959230615) (lf 117659959230615)) (node (lf 96718788214909369626001440) (lf 141302814277670) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8255299691) (lf 9076689875064563744782) (lf 8255299691) (lf 8255299691)) (node (lf 3227955) (lf 137454792163436) (lf 3227955) (lf 3227955))) (node (node (lf 1324083581899038754) (lf 9150287705672744402968) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1679437) (lf 76974940848136) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 9224416954439885979670) (lf 16443662547) (lf 16443662547)) (lf 3260771)) (node (node (lf 16174686383) (lf 8855419035764380090414) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739748034) (lf 1071931485487251464) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827243499579) (lf 107756703236132) (lf 69827243499579) (lf 69827243499579)) (lf 810737552788455440))) (node (node (node (lf 9961593105863934074890) (lf 810743601377476654) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 137451705696443) (lf 1157507577001721868) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 78068681310222) (lf 8389369947) (lf 8389369947)) (node (lf 3244303) (lf 1108013059601661990) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1144027563506122787) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128261) (lf 15570108449) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104127639757) (lf 693636808403271702) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440961) (lf 1098987168514752562) (lf 3440961) (lf 3440961))) (node (node (lf 128104984289417) (lf 9372080982320913285148) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362968211596) (lf 675614713312362504) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104933028021) (lf 1125984577425539098) (lf 139104933028021) (lf 139104933028021)) (lf 3408241)) (node (node (lf 64325524299827) (lf 9371873831031705026614) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443416787) (lf 78074720927756) (lf 16443416787) (lf 16443416787)) (node (lf 9372076526007534436538) (lf 16509747236) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 756694357796782104))))) (node (node (node (node (node (lf 286731) (lf 837759151089598488) (lf 286731) (lf 286731)) (node (lf 16443187381) (lf 9372026953419035902006) (lf 16443187381) (lf 16443187381)) (node (lf 1098997070630109380) (lf 9076473701182937939980) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 114852675792889672658288700) (lf 135247849472036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 113811198713999) (lf 927848737299611694) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548349) (lf 1157540562351046668) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1098956382188896270) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 1108016358136594470) (lf 3457297) (lf 3457297))) (node (node (lf 1270064576834265098) (lf 1117009266760155220) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 116561924366530) (lf 15972810785) (lf 116561924366530) (lf 116561924366530)) (node (lf 1135039063399415980) (lf 8781343815899115896854) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3178821) (lf 1108015258624950322) (lf 3178821) (lf 3178821))) (node (node (lf 127555698237576) (lf 9371765736944066543656) (lf 127555698237576) (lf 127555698237576)) (node (lf 5436465223) (lf 9224047651573859532808) (lf 5436465223) (lf 5436465223)) (node (lf 1117027414004367540) (lf 1044919782924927002) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3539313))) (node (node (node (lf 1188972292932182020) (lf 837759151358033948) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 93696104730989123407757334) (lf 8855419052257054507084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 108861046964236) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711701987074490430) (lf 1126027458379579428) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 114908697059465) (lf 1116991674574110772) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091061) (lf 1157540563022135318) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 108861181181966) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326235) (lf 127556503011396) (lf 3326235) (lf 3326235))) (node (node (lf 10537361549) (lf 1144034163059310682) (lf 10537361549) (lf 10537361549)) (node (lf 15638077637) (lf 1157533969039278148) (lf 15638077637) (lf 15638077637)) (node (lf 140203773485263) (lf 1107967979624382486) (lf 140203773485263) (lf 140203773485263)) (node (lf 3293515) (lf 8560235114981610897478) (lf 3293515) (lf 3293515))) (node (node (lf 34637770711055) (lf 9298077842039919706156) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855776862350) (lf 891787497707962376) (lf 130855776862350) (lf 130855776862350)) (node (lf 1144050661371822294) (lf 1044919782925025306) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3506553))) (node (node (node (lf 10403045515) (lf 918826693899681832) (lf 10403045515) (lf 10403045515)) (node (lf 3825541145) (lf 9371927891819419615318) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 8707908114877520871436) (lf 8120901717) (lf 8120901717)) (node (lf 2105593) (lf 107756703334438) (lf 2105593) (lf 2105593))) (node (node (lf 14228553884) (lf 1144021519950659638) (lf 14228553884) (lf 14228553884)) (node (lf 12819292335) (lf 17247387684) (lf 12819292335) (lf 12819292335)) (node (lf 197919610052648) (lf 1125977980355887118) (lf 197919610052648) (lf 197919610052648)) (node (lf 3326247) (lf 134154512400466) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 9150269686876188377104) (lf 1335331) (lf 1335331)) (node (lf 7181393997) (lf 1108013059601661985) (lf 7181393997) (lf 7181393997)) (node (lf 132507192107241) (lf 1125982378402398230) (lf 132507192107241) (lf 132507192107241)) (node (lf 3318163) (lf 9224480049914646020200) (lf 3318163) (lf 3318163))) (node (node (lf 3288719377) (lf 9371765740242601426990) (lf 3288719377) (lf 3288719377)) (node (lf 1712273) (lf 107761266884616) (lf 1712273) (lf 1712273)) (node (lf 136905641238745) (lf 9224317877447106904090) (lf 136905641238745) (lf 136905641238745)) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 918841537910636588) (lf 95118293082253) (lf 95118293082253)) (node (lf 67624059232307) (lf 141296371269640) (lf 67624059232307) (lf 67624059232307)) (node (lf 6107586587) (lf 8781325797102559870990) (lf 6107586587) (lf 6107586587)) (node (lf 3514795) (lf 1071965570347876390) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028833030774792) (lf 1135019267223158860) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 409633) (lf 1548473) (lf 1548473)) (node (lf 16846282987) (lf 9076842997451894620174) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 137455329034356) (lf 3391797) (lf 3391797))) (node (node (lf 22542605918217) (lf 9371909843336049639448) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167947789) (lf 639585916293333000) (lf 5167947789) (lf 5167947789)) (node (lf 2007157) (lf 9224470997635414523926) (lf 2007157) (lf 2007157)) (lf 3309929)) (node (node (lf 16174686377) (lf 9298239972726016966702) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369477) (lf 8781541966586139164680) (lf 48933972369477) (lf 48933972369477)) (node (lf 13946306040904549089338) (lf 130849265991716) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 954852740864573456)))) (node (node (node (node (lf 13020446858) (lf 954852741401444376) (lf 13020446858) (lf 13020446858)) (node (lf 31339772796967) (lf 8043744288718243676218) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907539) (lf 8707556834106585333772) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067245757) (lf 1126007667169984548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1187857) (lf 981880387217866798) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 9529729038) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 78068681326606) (lf 8523604059) (lf 8523604059)) (node (lf 3227927) (lf 1126035154961088550) (lf 3227927) (lf 3227927))) (node (node (lf 102814874558603) (lf 981902377450422358) (lf 102814874558603) (lf 102814874558603)) (node (lf 179226167328839) (lf 17248977012) (lf 179226167328839) (lf 179226167328839)) (node (lf 1957999) (lf 10066624534) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 1126035154961088562) (lf 3293509) (lf 3293509))) (node (node (lf 59926403915789) (lf 9371864816135868874792) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 7231817306008113594376) (lf 7449862223) (lf 7449862223)) (node (lf 69827109511255) (lf 107762474844186) (lf 69827109511255) (lf 69827109511255)) (lf 3309941))) (node (node (node (lf 11342585993) (lf 963859940924637212) (lf 11342585993) (lf 11342585993)) (node (lf 135252682408119) (lf 9298276018015710412876) (lf 135252682408119) (lf 135252682408119)) (node (lf 118211661586583) (lf 130851279847436) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388927) (lf 1126034055449444388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 114910844559497) (lf 918834390481076278) (lf 114910844559497) (lf 114910844559497)) (node (lf 9298010295745849426076) (lf 10335035418) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17181638864) (lf 130851414065166) (lf 17181638864) (lf 17181638864)) (node (lf 3490077) (lf 135253084520516) (lf 3490077) (lf 3490077))) (node (node (lf 103364630364300) (lf 1144046259834699888) (lf 103364630364300) (lf 103364630364300)) (node (lf 15637979273) (lf 1157560357318737988) (lf 15637979273) (lf 15637979273)) (node (lf 1080995317913600174) (lf 108861718052886) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3162451) (lf 9076843028238220197958) (lf 3162451) (lf 3162451))) (node (node (lf 91277957943850287122137102) (lf 9298140892434703007788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465169) (lf 1107960283042971656) (lf 5436465169) (lf 5436465169)) (node (lf 1144050111280234678) (lf 1125984577425653786) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3244411))) (node (node (node (lf 24740957921293) (lf 963862690173468712) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 9298239996915272777818) (lf 12416639145) (lf 12416639145)) (node (lf 1777879) (lf 9003074034455920082956) (lf 1777879) (lf 1777879)) (node (lf 3195139) (lf 130849266090022) (lf 3195139) (lf 3195139))) (node (node (lf 152837887819799) (lf 981886984287633466) (lf 152837887819799) (lf 152837887819799)) (node (lf 17114325167) (lf 137447611514916) (lf 17114325167) (lf 17114325167)) (node (lf 16175145129) (lf 8781532962685419290638) (lf 16175145129) (lf 16175145129)) (node (lf 3440941) (lf 130857453863016) (lf 3440941) (lf 3440941))) (node (node (lf 29140078370853) (lf 9371720687753653223440) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107553803) (lf 1157560360003092588) (lf 6107553803) (lf 6107553803)) (node (lf 132507057856721) (lf 9076680872263355498518) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473761) (lf 9224471046013926146158) (lf 3473761) (lf 3473761))) (node (node (lf 7583703085) (lf 8855364992568851546158) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846528083) (lf 129751499767816) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445854497302812229816) (lf 8781713113267584204826) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 734170311808974864))) (node (node (node (lf 774704907479523466) (lf 963864889196724268) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11584834534455804051482) (lf 17248092168) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16779010258) (lf 693632410490978318) (lf 16779010258) (lf 16779010258)) (node (lf 3227913) (lf 1062964968028782630) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 981897979403911246) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105529) (lf 13154394180) (lf 2105529) (lf 2105529)) (node (lf 59930564993069) (lf 9076861011850404134926) (lf 59930564993069) (lf 59930564993069)) (node (lf 3359035) (lf 1044942872669356082) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241161) (lf 9371720694350722990108) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 7231763262812585050120) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 882790193923653658) (lf 68727329169461) (lf 68727329169461)) (lf 3342701)) (node (node (lf 1378131176279400482) (lf 9371864822732938641460) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12544200349672429731908) (lf 9003056017858387312648) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204713140411) (lf 13153894436) (lf 140204713140411) (lf 140204713140411)) (lf 981891930814890000)))) (node (node (node (node (lf 2483134469) (lf 1080953530968047640) (lf 2483134469) (lf 2483134469)) (node (lf 65425170161715) (lf 9150566947541339553850) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426781003799) (lf 882782497342259212) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153060609606910140) (lf 1107994367903711268) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 82209907356971112272592904) (lf 819754099167117364) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107757) (lf 1157552657113350158) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 1044913185855160334) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 15570108466) (lf 3408153) (lf 3408153))) (node (node (lf 14698111115) (lf 1135024764781297750) (lf 14698111115) (lf 14698111115)) (node (lf 14564253893) (lf 17249026170) (lf 14564253893) (lf 14564253893)) (node (lf 69826572574767) (lf 1071939182068531222) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227975) (lf 9224317900536851087428) (lf 3227975) (lf 3227975))) (node (node (lf 103365905588364) (lf 9372080988917983051816) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 8707556831907562078216) (lf 131405666967751) (lf 131405666967751)) (node (lf 1684415537923154006) (lf 129752707727386) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3252619))) (node (node (node (lf 1006739467) (lf 1134996726765027356) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 8855419053356566134862) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 1062926485121548300) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061708850118846) (lf 13288128550) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 936845489248239752) (lf 963870386754863158) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8523341883) (lf 84671052791834) (lf 8523341883) (lf 8523341883)) (node (lf 1925283) (lf 882783596854001678) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 129755660517446) (lf 3260709) (lf 3260709))) (node (node (lf 12819030159) (lf 1144050653250650147) (lf 12819030159) (lf 12819030159)) (node (lf 972891882010476680) (lf 1157555959406379078) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129856946281) (lf 130851950936086) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293523) (lf 9076870056433054236754) (lf 3293523) (lf 3293523))) (node (node (lf 130854635831471) (lf 9372080991117006307372) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027448525) (lf 882780298319020040) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 9002893898167406329882) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3391869))) (node (node (node (lf 81000833945388945089052676) (lf 1116985077504344104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416622745) (lf 9372081016405773746266) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 675618011847245838) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 1044942872669356070) (lf 3260675) (lf 3260675))) (node (node (lf 12282175639) (lf 1135009371618508858) (lf 12282175639) (lf 12282175639)) (node (lf 499761) (lf 17247387686) (lf 499761) (lf 499761)) (node (lf 7449976939) (lf 8560181040999756775438) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 130857722298476) (lf 3506479) (lf 3506479))) (node (node (lf 10773132748219717271556) (lf 9372080975723843518480) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1486246156383649802) (lf 1157562559697469558) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 9445818463007429755056) (lf 9224263832052555104278) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3162467)) (node (node (lf 11879702701) (lf 9371900848231422787630) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 137448081276936) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979483) (lf 9224470999834437779482) (lf 69827377979483) (lf 69827377979483)) (lf 756694357259911184))) (node (node (node (lf 1171471) (lf 1116987276527599660) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 1157559253780561928) (lf 138001394393243) (lf 138001394393243)) (node (lf 137453652033690) (lf 9224065669270903930894) (lf 137453652033690) (lf 137453652033690)) (node (lf 3178765) (lf 1062977062656868390) (lf 3178765) (lf 3178765))) (node (node (lf 14564139161) (lf 1117005968225271886) (lf 14564139161) (lf 14564139161)) (node (lf 1630403) (lf 17248600134) (lf 1630403) (lf 1630403)) (node (lf 68726792233005) (lf 9076897040647423164430) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 1126007667169984562) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 9298113862040845713436) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 8781289765007005958152) (lf 130306155323533) (lf 130306155323533)) (node (lf 1675407238955171892) (lf 1062934181702828058) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3309935)) (node (node (lf 31339638579237) (lf 9372080995515052818484) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368595) (lf 9076870015751124008968) (lf 14564368595) (lf 14564368595)) (node (lf 9372081034555501002938) (lf 15838576676) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 1144003925214478352)))) (node (node (node (node (lf 22541129293829) (lf 1144003925751349272) (lf 22541129293829) (lf 22541129293829)) (node (lf 34638307581975) (lf 9372062984415078187066) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 1062926485121449996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711704186634747998) (lf 1126015363751493668) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 79724190736521) (lf 963869287243235380) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107357) (lf 141297310810134) (lf 12685107357) (lf 12685107357)) (node (lf 778273) (lf 1107963581577871374) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 16509747250) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 1080983770423492698) (lf 1286173) (lf 1286173)) (node (lf 14027382921) (lf 141303082745906) (lf 14027382921) (lf 14027382921)) (node (lf 13503521126143666798638) (lf 891795194289373206) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3162443) (lf 9224434994127162933316) (lf 3162443) (lf 3162443))) (node (node (lf 129754989961356) (lf 7600977387255553949740) (lf 129754989961356) (lf 129754989961356)) (node (lf 130855844044998) (lf 74769341120520) (lf 130855844044998) (lf 130855844044998)) (node (lf 140204444672215) (lf 137449289236506) (lf 140204444672215) (lf 140204444672215)) (lf 3408249))) (node (node (node (lf 122891) (lf 878297596123529256) (lf 122891) (lf 122891)) (node (lf 8120639543) (lf 9372081009808703979598) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 8560181039900245147660) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 15972810790) (lf 1056889) (lf 1056889))) (node (node (lf 14295670941) (lf 1116992774085738550) (lf 14295670941) (lf 14295670941)) (node (lf 12819325111) (lf 17247289380) (lf 12819325111) (lf 12819325111)) (node (lf 133056612024482) (lf 1062927584633176078) (lf 133056612024482) (lf 133056612024482)) (node (lf 3211559) (lf 137452242026566) (lf 3211559) (lf 3211559))) (node (node (lf 12751913102) (lf 1144052856904466556) (lf 12751913102) (lf 12751913102)) (node (lf 1044953874766004360) (lf 1157560358258262098) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 111225898279995991999184944) (lf 891795194289471510) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359063) (lf 9224435013918372233320) (lf 3359063) (lf 3359063))) (node (node (lf 130854635823246) (lf 7896026214343152943150) (lf 130854635823246) (lf 130854635823246)) (node (lf 1712333) (lf 1098953083654029320) (lf 1712333) (lf 1712333)) (node (lf 136905775554745) (lf 9224263834251578359834) (lf 136905775554745) (lf 136905775554745)) (lf 3506557))) (node (node (node (lf 112709673787531) (lf 810742501865848876) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622809) (lf 141301337702433) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 7231799294908138962958) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 1107993268392067110) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 981896879892283468) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 141303082745894) (lf 1564861) (lf 1564861)) (node (lf 909419) (lf 9076743918260092289038) (lf 909419) (lf 909419)) (node (lf 3277107) (lf 134156391448686) (lf 3277107) (lf 3277107))) (node (node (lf 1324087979945549858) (lf 9297861658262689251352) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5436448837) (lf 7231754255613330292744) (lf 5436448837) (lf 5436448837)) (node (lf 16846348531) (lf 9224434968838395494422) (lf 16846348531) (lf 16846348531)) (lf 3309923)) (node (node (lf 11879686313) (lf 9150566940944269787182) (lf 11879686313) (lf 11879686313)) (node (lf 1089988771796639938) (lf 1107960283043086344) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 13946306041455445885018) (lf 108856349081636) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 819744752043212816))) (node (node (node (lf 1216014783430647818) (lf 819750800632234030) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 1126004373065261210) (lf 141296639721484) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 882783596853886990) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 1099008059235991590) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707979) (lf 1144027565989544014) (lf 50031738707979) (lf 50031738707979)) (node (lf 178125984538628) (lf 15570313320) (lf 178125984538628) (lf 178125984538628)) (node (lf 139104396091597) (lf 84672461881366) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473729) (lf 1107994367903711282) (lf 3473729) (lf 3473729))) (node (node (lf 128105521160329) (lf 7600842277067709333544) (lf 128105521160329) (lf 128105521160329)) (node (lf 129756332400780) (lf 675614713446580232) (lf 129756332400780) (lf 129756332400780)) (node (lf 136905641074869) (lf 10335076378) (lf 136905641074869) (lf 136905641074869)) (lf 3441009)) (node (node (lf 64324987412517) (lf 8855392018564662329398) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 5682272791614206427148) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 16778215460) (lf 2072701) (lf 2072701)) (lf 774708756306296856))))) (node (node (node (node (node (lf 141839281766404) (lf 878304192119652376) (lf 141839281766404) (lf 141839281766404)) (node (lf 16443220149) (lf 9372062982216054931510) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 693631310979350540) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 137447141163044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892706443) (lf 954870335063883822) (lf 13892706443) (lf 13892706443)) (node (lf 4094124085) (lf 1157554856002420748) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 1107963581577854990) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 1126030756914511910) (lf 3490065) (lf 3490065))) (node (node (lf 10537361547) (lf 1117009268907638868) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 17248927854) (lf 1630279) (lf 1630279)) (node (lf 1080994218401956012) (lf 9002704744784033169430) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3195205) (lf 1126029657402867762) (lf 3195205) (lf 3195205))) (node (node (lf 1044936280432255112) (lf 8043618178033072422952) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 6375989319) (lf 693629111821877256) (lf 6375989319) (lf 6375989319)) (node (lf 1135041812513849524) (lf 1071941381091803162) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3178869))) (node (node (node (lf 1188972293469052932) (lf 918823944650850332) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 135802102669463) (lf 9298140910026889052236) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 115458116829196) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578889967) (lf 1108015258624950308) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 114910844559503) (lf 1135006073083625524) (lf 114910844559503) (lf 114910844559503)) (node (lf 12684992669) (lf 1157559254720086038) (lf 12684992669) (lf 12684992669)) (node (lf 1777873) (lf 115458251046926) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 129755526299716) (lf 3391773) (lf 3391773))) (node (node (lf 12684861595) (lf 1117024659922944112) (lf 12684861595) (lf 12684861595)) (node (lf 14027366537) (lf 1157554859760517188) (lf 14027366537) (lf 14027366537)) (node (lf 140203773255855) (lf 1125982378402299926) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342667) (lf 9076743949046417866822) (lf 3342667) (lf 3342667))) (node (node (lf 61027123585063) (lf 9371864818334892130348) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 1044909887320260616) (lf 1712209) (lf 1712209)) (node (lf 1144050661371822262) (lf 1062934181702942746) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3539321))) (node (node (node (lf 84671925944459) (lf 927833893154439208) (lf 84671925944459) (lf 84671925944459)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 8781695091172493295628) (lf 5973385241) (lf 5973385241)) (node (lf 2105585) (lf 108856349179942) (lf 2105585) (lf 2105585))) (node (node (lf 1237015) (lf 918836589504331834) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 141300532297764) (lf 1564855) (lf 1564855)) (node (lf 197920146923560) (lf 7305793436785970806798) (lf 197920146923560) (lf 197920146923560)) (node (lf 3408169) (lf 135254024044626) (lf 3408169) (lf 3408169))) (node (node (lf 303139) (lf 9371648630159615164432) (lf 303139) (lf 303139)) (node (lf 6107537419) (lf 1157560359734657128) (lf 6107537419) (lf 6107537419)) (node (lf 132507192107217) (lf 7305793441184017317910) (lf 132507192107217) (lf 132507192107217)) (node (lf 3375457) (lf 9224444023316650246252) (lf 3375457) (lf 3375457))) (node (node (lf 7583703087) (lf 7600896323561772761134) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 108860778528776) (lf 16174948497) (lf 16174948497)) (node (lf 136905641238713) (lf 8707908122574102265882) (lf 136905641238713) (lf 136905641238713)) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 927836092177694764) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638576115739) (lf 141296371286024) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626072694811) (lf 9002686725987477143566) (lf 67626072694811) (lf 67626072694811)) (node (lf 3547567) (lf 1098987168514752550) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 1144026466477916236) (lf 10268893321) (lf 10268893321)) (node (lf 1548465) (lf 1056818) (lf 1548465) (lf 1548465)) (node (lf 1941613) (lf 9224416950041839468558) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 137455463252086) (lf 3424565) (lf 3424565))) (node (node (lf 57727112241189) (lf 9372026936926361485336) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628109) (lf 639585916427550728) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867093) (lf 9224480004834669281302) (lf 68727597867093) (lf 68727597867093)) (lf 3342697)) (node (node (lf 16174686353) (lf 9372062977818008420398) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610195) (lf 9002902895471056437256) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204713140467) (lf 135247849373732) (lf 140204713140467) (lf 140204713140467)) (lf 963859940119330832)))) (node (node (node (node (lf 872488965) (lf 963859940656201752) (lf 872488965) (lf 872488965)) (node (lf 31339772698647) (lf 9298122885732774887482) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470487) (lf 9002704739286475030540) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067180221) (lf 945864778902454308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9346855575561) (lf 1080959579020197934) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074909) (lf 9530515470) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 882783596853903374) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 13153894450) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603019) (lf 981902379597906006) (lf 120407060603019) (lf 120407060603019)) (node (lf 14430101703) (lf 16509747233) (lf 14430101703) (lf 14430101703)) (node (lf 69826572574827) (lf 82466727821334) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342661) (lf 8781541999571487998020) (lf 3342661) (lf 3342661))) (node (node (lf 11068532865974057410572) (lf 9298140890235679752232) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6375989263) (lf 7305604282303086018568) (lf 6375989263) (lf 6375989263)) (node (lf 69827109511223) (lf 108861986488346) (lf 69827109511223) (lf 69827109511223)) (lf 3342709))) (node (node (node (lf 11342651529) (lf 1080953531236483100) (lf 11342651529) (lf 11342651529)) (node (lf 1107989974287310998) (lf 9372062994310682837068) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164759) (lf 134149814779916) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153061709118619886) (lf 1126035154961088548) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 936828446616682632) (lf 927841589735833654) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 10335821850) (lf 1564735) (lf 1564735)) (node (lf 23757406242) (lf 134149948997646) (lf 23757406242) (lf 23757406242)) (node (lf 3178789) (lf 137452107808836) (lf 3178789) (lf 3178789))) (node (node (lf 10403111055) (lf 1135043453861691427) (lf 10403111055) (lf 10403111055)) (node (lf 15638077577) (lf 1157562556342026308) (lf 15638077577) (lf 15638077577)) (node (lf 1144046262788145326) (lf 115458787917846) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3195219) (lf 9076870049835984470086) (lf 3195219) (lf 3195219))) (node (node (lf 131403519221903) (lf 9372026947921477763116) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 1125974681820889096) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 7305793443383040573466) (lf 2039929) (lf 2039929)) (lf 3277179))) (node (node (node (lf 42333143965709) (lf 981877088682983464) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 9372026973210245202010) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 9076861010750892507148) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 135247849472038) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033067543) (lf 981891933633462330) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2089151) (lf 311329) (lf 2089151) (lf 2089151)) (node (lf 16712016041) (lf 9076680867865308987406) (lf 16712016041) (lf 16712016041)) (node (lf 3457325) (lf 134155988795496) (lf 3457325) (lf 3457325))) (node (node (lf 29139809902597) (lf 9371765723749927010320) (lf 29139809902597) (lf 29139809902597)) (node (lf 7181295627) (lf 1157559260625666158) (lf 7181295627) (lf 7181295627)) (node (lf 132507057856689) (lf 7748524306153106620438) (lf 132507057856689) (lf 132507057856689)) (lf 3490145)) (node (node (lf 3288670225) (lf 9150512897748741242926) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 130851011411976) (lf 185823237144659) (lf 185823237144659)) (node (lf 9445854497302006923448) (lf 9003074042152501477402) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 878285499884830736))) (node (node (node (lf 918820095555379338) (lf 981879287706239020) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11585104751533025091634) (lf 1157540562082611208) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14698561690) (lf 84671925010446) (lf 14698561690) (lf 14698561690)) (node (lf 3260681) (lf 1071972167417741350) (lf 3260681) (lf 3260681))) (node (node (lf 119307280507017) (lf 981897981551394894) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105521) (lf 17248583748) (lf 2105521) (lf 2105521)) (node (lf 68727060930637) (lf 9003083042754686468110) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 1062957271447273522) (lf 3391803) (lf 3391803))) (node (node (lf 26940786647049) (lf 9371765730346996776988) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114897932) (lf 7305550239107557474312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675407239156768852) (lf 891797393312612378) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3211631)) (node (node (lf 1378133375302656034) (lf 8043708256622689763380) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 12544308438262711230546) (lf 9076842994153359736840) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204578660539) (lf 13288128548) (lf 140204578660539) (lf 140204578660539)) (lf 1080953530431176720)))) (node (node (node (node (lf 4630618117) (lf 1116982327987077144) (lf 4630618117) (lf 4630618117)) (node (lf 30239992635415) (lf 9298239979323086733370) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 1062926485121433612) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153060609204256956) (lf 1126008766681628708) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 82209907429036952849072140) (lf 837768497676632116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 1157555955648282638) (lf 8389107741) (lf 8389107741)) (node (lf 778329) (lf 1062927584633077774) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 15838576690) (lf 3424537) (lf 3424537))) (node (node (lf 14698373275) (lf 1144031964036055126) (lf 14698373275) (lf 14698373275)) (node (lf 15637995717) (lf 141300398063666) (lf 15637995717) (lf 15637995717)) (node (lf 62129856700463) (lf 1107967979624366102) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260743) (lf 8781695121958818873412) (lf 3260743) (lf 3260743))) (node (node (lf 129754989985965) (lf 7527055302971760164908) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858267791) (lf 8781343808202534502408) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684415537923153974) (lf 130852219371546) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3277175))) (node (node (node (lf 1812045835) (lf 1135014318951071772) (lf 1812045835) (lf 1812045835)) (node (lf 3825655861) (lf 9150666037728258162766) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 1107962482066341900) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105473) (lf 14093533222) (lf 2105473) (lf 2105473))) (node (node (lf 12147990681) (lf 963877534855512118) (lf 12147990681) (lf 12147990681)) (node (lf 4228309039) (lf 1157540563290570778) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 891790796242960398) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861))) (node (node (lf 10335993998) (lf 1144050655733727352) (lf 10335993998) (lf 10335993998)) (node (lf 1044949476048404616) (lf 1157559257941311558) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129722695761) (lf 134150485868566) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342675) (lf 9224480037820018114642) (lf 3342675) (lf 3342675))) (node (node (lf 130853696299150) (lf 7600869301964008489006) (lf 130853696299150) (lf 130853696299150)) (node (lf 1712335) (lf 1044909887320277000) (lf 1712335) (lf 1712335)) (node (lf 113643749955257345633878072) (lf 9224254827052323602458) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3416479))) (node (node (node (lf 81000834017453136196747268) (lf 1134999476013858856) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 675618011981463566) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 1062957271447273510) (lf 3293443) (lf 3293443))) (node (node (lf 14429659287) (lf 1144016570873266234) (lf 14429659287) (lf 14429659287)) (node (lf 499745) (lf 141300398063654) (lf 499745) (lf 499745)) (node (lf 8255283307) (lf 8707754993589701623822) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 134156257230956) (lf 3162419) (lf 3162419))) (node (node (lf 10773132750418740527108) (lf 6862891440528599253016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1486246157188956170) (lf 630578717038575624) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16577896691) (lf 9076743922658138800150) (lf 16577896691) (lf 16577896691)) (lf 3195235)) (node (node (lf 11879702697) (lf 9150548926545760272430) (lf 11879702697) (lf 11879702697)) (node (lf 133605092925651) (lf 882780298319118344) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827377979451) (lf 311332) (lf 69827377979451) (lf 69827377979451)) (lf 774708755769425936))) (node (node (node (lf 43433863553039) (lf 1135001675037114412) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001528610971) (lf 1157560353292206088) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869909) (lf 78067876003854) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 1071984262045827110) (lf 3244301) (lf 3244301))) (node (node (lf 972878684850667656) (lf 1135020366734786638) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1728707) (lf 14093533217) (lf 1728707) (lf 1728707)) (node (lf 13429734148749316948012) (lf 9224470993237368012814) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3375425) (lf 945864778902454322) (lf 3375425) (lf 3375425))) (node (node (lf 89464347826477860678582280) (lf 9372026939125384740892) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130305886822541) (lf 9002650693891923230728) (lf 130305886822541) (lf 130305886822541)) (node (lf 134706483601589) (lf 1071941381091786778) (lf 134706483601589) (lf 134706483601589)) (lf 3342703)) (node (node (lf 64325255864371) (lf 9371783759039157452854) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 9224470989938833129480) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034554964132026) (lf 15972810788) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 734172511369134104)))) (node (node (node (node (lf 22541666230281) (lf 774708756574732316) (lf 22541666230281) (lf 22541666230281)) (node (lf 65425170161703) (lf 8855365009061525962828) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 1098955282677284876) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634747966) (lf 1062977062656868388) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97316511015053) (lf 981883685752750132) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091067) (lf 10066599958) (lf 16980091067) (lf 16980091067)) (node (lf 761945) (lf 1125977980355788814) (lf 761945) (lf 761945)) (node (lf 3244315) (lf 16778215474) (lf 3244315) (lf 3244315))) (node (node (lf 10478164998020239958042) (lf 1117012565295038554) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15638143175) (lf 141303619682354) (lf 15638143175) (lf 15638143175)) (node (lf 13503584176538449985582) (lf 945838390623125526) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3195211) (lf 9003083072441500418116) (lf 3195211) (lf 3195211))) (node (node (lf 1062952877965025420) (lf 8043699245025388494892) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114363102445710) (lf 9127100424) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204444672183) (lf 882790193923768346) (lf 140204444672183) (lf 140204444672183)) (lf 3424633))) (node (node (node (lf 221195) (lf 810740302842593320) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 9372026969911710318676) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 8707754992490189996044) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 16375513126) (lf 1056881) (lf 1056881))) (node (node (lf 12080873624) (lf 1135007172595253302) (lf 12080873624) (lf 12080873624)) (node (lf 12819325103) (lf 294945) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 1071934784022134798) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 127557442535506) (lf 3227943) (lf 3227943))) (node (node (lf 270365) (lf 5756068777307456864272) (lf 270365) (lf 270365)) (node (lf 6107553869) (lf 1157562557281550418) (lf 6107553869) (lf 6107553869)) (node (lf 111225898279995991998988336) (lf 945838390623223830) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408215) (lf 9003083092232709718120) (lf 3408215) (lf 3408215))) (node (node (lf 1450033) (lf 8855256906177794457646) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 1107960283042988040) (lf 16174948557) (lf 16174948557)) (node (lf 136905775456473) (lf 8560235090792355086362) (lf 136905775456473) (lf 136905775456473)) (lf 3539325))) (node (node (node (lf 95118293049483) (lf 819749701120606252) (lf 95118293049483) (lf 95118293049483)) (node (lf 9150418326558640242840) (lf 141303082745889) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 7305586271203111387150) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 1126007667169984550) (lf 3416479) (lf 3416479))) (node (node (lf 10330428900450345598984) (lf 981896882039767116) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564857) (lf 141303619682342) (lf 1564857) (lf 1564857)) (node (lf 1007723) (lf 8707908115977032499214) (lf 1007723) (lf 1007723)) (node (lf 3309875) (lf 135255903092846) (lf 3309875) (lf 3309875))) (node (node (lf 1324087980348203042) (lf 7527046284777389129752) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7315529805) (lf 8707493781512778776584) (lf 7315529805) (lf 7315529805)) (node (lf 16577880275) (lf 9076870023447705403414) (lf 16577880275) (lf 16577880275)) (lf 3342691)) (node (node (lf 11879686289) (lf 9298140893534214635566) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970819895490) (lf 9076680864566774104072) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 13946306041455445884986) (lf 115454224154660) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 837759150552727568))) (node (node (node (lf 9731956875) (lf 837765199141748782) (lf 9731956875) (lf 9731956875)) (node (lf 1126004373065261210) (lf 9395511308) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369941) (lf 1044913185855143950) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 1108015258624950310) (lf 3375377) (lf 3375377))) (node (node (lf 1270046982634954762) (lf 963886879429279828) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 178126521409540) (lf 17248878696) (lf 178126521409540) (lf 178126521409540)) (node (lf 139104396091565) (lf 7231817313704694988822) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506497) (lf 1108000964973576242) (lf 3506497) (lf 3506497))) (node (node (lf 101166882300040) (lf 8043564134837543878696) (lf 101166882300040) (lf 101166882300040)) (node (lf 129756131000460) (lf 675614714251886600) (lf 129756131000460) (lf 129756131000460)) (node (lf 139104664330421) (lf 84665751093274) (lf 139104664330421) (lf 139104664330421)) (lf 3457393)) (node (node (lf 64325524299813) (lf 9371900852629469298742) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564368581) (lf 82472767504396) (lf 14564368581) (lf 14564368581)) (node (lf 68727732084845) (lf 107756703334436) (lf 68727732084845) (lf 68727732084845)) (lf 783715955561054232))))))
set_option maxRecDepth 524288 in
private def p34702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10342bb89eb0522039434a86970cbe198437287b50d061bec10086090c06026c16d848708f60124134896f140627dc088812c881b19043228a07089209243238a050766074c0a185650c86282431b89ff08fe039434a86970d36197c33086650e721a0c3a587a507e20fbc04d84a50b66005c17e840d0b361c143d48790a10f191c32180fb0a0619045028645140e13044c284bf0c6e12a417782ed05f20c0c2c089ff0aae15642368189140600b418c894f0866050c1d9903514012d3e5a48463167106e62608afe81f712c43208645140e190c50481b901f627ac2c18abb8ad22c320dcc4b10c8e191432184ab05de0ba40ca850b06f606e420185808373422458640fb89c212c432088c3118a191432180fb0b0242245a78f6f037103ee27186430c82282417482e3017a25bc843827f08e627dc50180fb0bb22aea844c6410c8a281c3218a0905da0ba42b4820913d5421e32088c3118a415a842c4af0e0a27163d48754837319043238a0509560bbc171850d03720e844e2851713f53eee2b08fbaa10700f41aa50818c8e190c2708502a0ff0f4c399c0070e661dcc32a507d804a41ee35d86698f5219a27ddc6430c8217c423586528d8b1b147dd830aa0f310b41885077808a003283ac641095941ce087812ca0e307740bf506f888218f411e82b70b220b6c2da906da07a1bea188c2f5062141661de9058a0d70b8c09d410d821a0032834c04300e140ce252903307e1419e2528ff10f821d1a832c2f70869413e162904ea0b70edc82d5063a09a11ba830c2eb20bf0b7c0d9505d8ab212f282dc30f073d41661818334a0af010c00645558c8e0f0c2aa505583ae05fa541ca8305e1414e181837aa0a3191c2aa46f98df20b6a827c1d7036541361ed83dd0ac211ca815d02b05b5412e083800ca09312fc0c4504785e60c12822c4530181410e1db84aca083155c2d3503f808601b27d8c55d0b491d4e33387528d173ec4345503d8cc21e7a81dc4a50d4e1edc3a4503588ee40d281cc2e102fd40d62449034a06f01ac0965035887e0f2c25283ed20671d24818c7b70e711d3e332874f094940be02f800ca05b38542098e1aa0571bdc3e0c7c30f8140a622980c2a04f1eac3454e1d88ca3872812c7b70dc9408e16d86e50f6e1be2810c4590b9d407e08287310d3f1e5434f501d84d63a3a80dc4e30a1140660ee82a10329405e07b84a905e11aa609182030d521b9e3d086e6a02b157425e501385420822808c2a103ba0bc2807c3bd06060cf2806c4e30979402e57482f0a0132b4c17842bd857a09e2803c2f50019401605f900501893fae1798feaa00b115c07b500388b603da800c2f300193ffe17984bc9ffb1c843984ffb80fa3fe633d87148d7f1afc33dc7950cf53fde17a842b07c11bb63e186ec9feb139425e4ff38c4e16b2312c639092618927f8c6390c493fbe3db86a69fdb18fc2a082db0efe1e0437e4feb87f20f7a7f4c7b70ef51eb63ca87ac8e7b1f0c39e47698f521da27f3c6bd02b51d5e3ab84ae8d1f1dcc3474fe58c8e190c3208a3d0a2a28e27f1c1a915213eae2af8faa9fc33f5c18447198e8a1c627c3cf8706b1194632880069fbf3e5c35d4fdd800e195e32c86569fb73dfc184465d8cba1b127e5c6c5061a3eee32e871a8c9f193c389830c8cf31eac33c4f6b87163daa7d3c1491f4e057a329c2e30ca61394321864105d23eec7e54fa5829208647d28f9c9fb30524323864509a20584184815b1faf1c643a286c29f770b8c32984e50c861904174846f0ac23eea7eac4e50c8e19042944fd388223f461868fcf87a63f3638987ab0e5d3dae26c87588e431e5439046538c86190417482e30ca63dac7e5c2790bed3f261808fc78e0a192c324c649000d3f1638287a90dad3e760a48f9c8d73197435c4fc39ef61cb27b9c0071ee6055a7dac1491f693f062b4856703de3efe7db83d08e6b1d1439a475b895e0f443ad8fbd8ee61cca7b5cf6b08dd1af625786bd0f561d5a7ddc2790be53ee61e981f11f6f1cd43a286de9f6b06a40af4f6b8ca6190c32085611ed617ca7d9c2191f3d3ec63d586d89f5f059c0ae4fad829208647c5c4af1f1607c27d5c6450c820bb417185a50b4e10bc1154fa9871214d450f4fa78d7a193c36c81f09f4b057c7d1cf5d0db13e860f686d90c9e1af40ae4f9f842e2aa27cec21903e13e6e3ad84ae9f331b5c7cbc7a90d5d3e567c98f8b095d3e4e0fe81ee8ceb1ea433a4f9189b23d927c7cf5f0e413e36322864307f616027c5c75b0dbb1dcc36e4f8986ae3e1e00387210f2a19427c1c2f71f053e1604e804101153e0e1fc83049f03164c4f347598eb20d62392c7450e493db61b183569ecb0d5c3accf650e41194e32186410962138c7b585f5160611bc26984b31eda1d64329872108be2c1c558803f06ae0d641ad836307060e245778af5060a0f541884f7f9ece1c7a7bec71d1ef71ea43824f798c8a190421585a49eef0c0c1bc4f6d89a63db27bac0071ee71abc3d486489ee312d42598f6f808200327b6c149095d3dae17482e304f13da63ab8f678f561c4a7b2c6531ec71d6425749b78c8a190c4db89cf0ad227427b0c4f309ea29327afc7950eb13d763d586bc9eb705245694f5995fe059c5614f578292057a7aac14b03d93d4e17181b29ea30bbc17681809e9f12ac254830f0665) (ReplayFast.packedGroup 6 0x160c268820b03e6058447482d9140e2b7458e81491f4123a632386430a16062c8444151860a28bc1fd83e31402191c322864309520bb41718433045a03ec8478a2b15463d3c4f6850b11d2062c0f98f5b09a205840a88ac51f662af2847c0e701b53d3e32386450c823d3a551cb1715462cb2182c2f3060941265998b3b08222d32551c21b154528be50090490c8e1914268908f21223fa45934a078c8e190c3208a07145e2962848ca0106c62c0a847c1610c8e1914321850b11d2140c0c581f3096216041f19089a1122b1458b814702a142260a58aef1586054600c8151210f27dc17f49ed963a2d3417682e313d9412625584a906793fa632186411fd213bc27982d913693fa632386430c82296416c8a069f3f0bbc17681889f1f191432180b9016e16227a7cabb09de295c5a0c591148d2aee32286430c82296c2c88a4a94e7160c52fc0bd0b0128be27989b4940f191c3208a0694572c847cf8ae0940f13bc27a89ae940b12ac2548334860b100c18249a7860227dc0aa41b985de19040dc86431462191c51582e9033e269a500ca0103720b624b7c14303a60ecc04d8449049225ba500c1b90c82190c51886471456269e4d384f1160527fe7b484ae8d973fa436546a9827e1aa24fdc203204a1a524fcc44901c927b64c68adc9333084c7f6498d845a261610c80fa8eab1d5425748c1895e3e3c1aa41b98c8a190451786471456190c28588c1130a406426881b91319261632186410c8a28bc51889ed11d22aea4b1c6430c8e253e24f850a91d3191c32286430b0612c428148c18c8223a4473879f871a00323bfc6a70f6e1a5236bc6630efd127e17782e9032910363238645005e134216cc2ef05d2065a07dc64101f627e416c801b09560bbc20680b51332253a206c40d071b010c020906a81f703ec2558f770c82191c5028645140e0e344c284c1048e03ec3218a090c6e12ac4ff8567088a11fc2db879d0cbe1ce41f882f906f10e3616c801b05de0bb4824838d01f6127c5a5835b16821e7c16c80fb0c8223043228643095216242c081f30aae156c5a68b3b163a07b436b864b0e0a23145938317166610cc2088a00918b004c17e479f81f612ac7bb449f81f619043228a070c86282425585671eee27fa206c64111862314006438d8c86190450486470f3e281216cc6410c8a281c3238a0505de0bb416c84bf098226140c486410c8e28143228a0705b213044c284bf01f6190c5048637081a127c017802d12c6253c0a084490766297c4fc848309de2664024809b0d021a0c34286870cbe198433186650e521a5c3a6878306de038c252853f05f20e344fd8f4f140216ac20b8b4c933319043238a050c86282427780fb05de0ba454380510336266252fc6410c8e28143228a0705b213044c2802d129e00bc4b1849f081a03ec255837d0c82191c50283b30c8a281c2248141009227ae04d896f8d06198434b80e485b30b643208647140a190c50484ef13f21e7e278899901f6230c46282ef05d2067c1c0c06300190b6607d86410c8a281c3238a050c86282431b8a7316820c8c196840d07021df4330879f093e0b644ff8567088a16da16cc6410c8a281c07d8a73093e2d04191832d0c8e281420683810efa19843648b2716660f8c16c84410892258c017898502f2006418582ff0dcb3dec388449f848e09244c2802f12c50b6607d8a7316820c8c19686410c8e281420683810efa19843cf869714be19145038643141218dc2db85b50ad20b644f580e321110e0607d86410c8e281431b84ab0a8614f41d783ab076614344fc89fb129e0e0404e83a2881b07440e98985005a253a16cc0c70b1603ec32084a916820c8c59984390832280207dc40d01f6139c3208645140e191c5028643141218dc25485050a061b9416c849f094611042228449140227fc4b18303080a159405c80bb12de160c14b85570c1210dc3da80e70cbe421c3bd894f03a6150a16cc6e50c8e190c07d85030c8219145038a0909520b642b2856713fe0c0c20242d9881a139c3208645140e191c5028643141218dc25582ef211e25bc09f8487052e423430482d9048e09243da87bd130a258c32f86650ef61ab42a18123076601244a7802f0169423e323864301f6140c282840d09ce19043228a07140a18dc84785b70f3a1e7c3d2865f0cc219943da877d0d3642444b1814101ca006c843894f2127074c1d98542a123190c3208a090c6e02e405b89ff13d611fc1488608a11f09241218963016e27aa846c297090e16dc304879d21171edc3da50898176258a843c4ab05de01a405a4f8d8c8a191c2684a038ab63e324fbc6b70f231d1438646e58c8e190c07d85050c8219145038a091186231417689f70dc9103607d864111862314206879113ef156c25e46e5a0261b923c8c6430c8e0bb407d8505202619043228a070c862824372cabb13d51a763d087b88ccf199c34e440d881a19043238645140e03ec2738643141218dc17685050a06404c4f5856905221b9417c830313fe111423f86090f72198439d83f08dcb19043228a070c8e28142608985097e12ac2548405067a00bc061440d8c82191c07d84e711862314321850306b6421c25e86410c8a281c3238a050982261425584bf09520cf4017896308920924016894f0766074c0a1801b0aca190c504863705d2)) (q (ReplayFast.packedGroup 6 0x199480b89670492112405a89510c86296431b8a75211a007c0dc4091895625941bd837d09ce1904322864714ae0bbc17182e905da06240638665202e259c1248449016a25443218a59052e121c09f8637095215944bc86090f6a197c3a4879d0b66162c21b8a47082a105c5428a6f01221292332c6430c82191c52c8297090e191452b801b0e7619944b384490d4d199639d86430c82191c52c8297090e04fc4b2863709560bbc1748685023e1ab433287bd0c12139c4d9473b8312031c17180f9027119863dc819f8cc2067a353c13f049203943bf811e833f1cec1f741898c82191c4b282ef05d206240ca89ae8313190c320864714b2121c09f81890cbe1a9c3da8335033e2594495892d09560bbc0c5804d12a202c44a9800c833f2594323864105de0ba4500894f033e26bc5038053150d253e321864712ca253a4f9c4e709560bbc17489b383360df45038a0092a7190c320864714b20a5c24389650c6e12ac17482e3008a0df427385050c0e138c239827f12a51a5614b8487027e048a0c4c6410c8e04fc3228a570d2a06244b38449049203820c4c6410c8e06244f8879d0c8a295c32182ed05c627cc34280bb154e28fc22289b3047a03ec11785570b0126ce1768685154e0b8c32086450c8e295c31b85b30b1608bc07d8a03136527ce32086450c8e295c517823d13e528be3ce86410c8e191452b80d7148e110431b86850b6616444f9c0d501f506e64c984bf1f3d062634a86430c82191c52c864514ae15a44f98967031211042228a47147e035c4b28a2f154d062632086450c8e295c121864314b215a431b879d0b6e1a544f989670312190c320864714b2191452b856903e625940dc8aa70b1228be0a886a988060f620dcc4bf0c82191c0f9811d12ca12ac17780e7016a254402781b9095612a419e83030189062625f86410c8a191c52b82430c8629642b48297090e259417782ed14f61aa40738a63031205d44c949f3848604fc22480e09233050448c49eb8c8a190482049b38c8219143238a5709522aa421b8b4092f3191432183f70ab6160234bc2db01c61bec3d0869692d324ac496800c92cb1904323892d12561e7a4a9ca190bb2293a49cd06d05b51c36323864109560e7c2974705828227aa374c6970f421a0a34eca3f017a27c2342c6430c82191c52c864514ae159c2b48a3f017627c2331c7c30dd1196681d81208c9709242d980e50c031e942b6c7510d350e162708528866b0a5c0914085895612a40428335070a11142b38085145e0f8c25584a90666006c32286430c8218dc25482ed05c612fc2b685810aae156c206822d086603ec847823d145616dc2c887a512ca19940a0869b01c915b61ad8b2b166e2b7c0a48a61097e191c32284d102c22b2c00c82fd0e0a1c3432586590d761c4435b815d02b60c2c0aa815303820a4483743f18c8e19143218581096214121ecc4ab06f50e161c286450c8224e449b8085145e11fc1ec8979052e00342558a0500360dec32086450c8e295c024806300ba048c4d989530d5607341d9809b07db198c34243d98c8a190449c893709560034030837a870b1914320813f028225e44b48f8f016e29842b689f2810b28bc322864109560bbc1bb8385010a05040a1896912a600ac05a40858c8a19041c2893705e60f8c2548085087e111c524896907b2035c21c84350abe28ec1ef43d98c820e143228085087e29242238969126e0bcc1f183ed08de11cc1ec900c87db12a406b8439086a157c1ef40858c8a19041c2864714ae28bc17c82f308fe18dc25583f10c020fb404284a487db28bc17982f9070a0fc41bb82e909321a7409683ec8d3b191432089370d3a294c51dc11500191a763228641126e12ac2458a3b073e021c00643ed88fe191432086371652294c23784730792174c1f686070d3a1cea594c3e30c8a190431b82e3206a292409c8b1d81ae0302042c3ab076628ec4a9839d073e021439cc4e10a55180623f86450c8218dc3a4865f0e721ed41f686070792174c236846314a50fc63228641126e0ba414b828b052a25e450e89b3021a40da1c2c3e3145e0ddc17c835b08fe191c32286430c6e0bbc1748567088a0fc439c873b0cbe19843a487b90c12180416b83850b0212c456ec1950a090e1631b8b37151200e426f838515473f6c1aa4385870a0e1c2524a2f87c6411c0a886430c8e142c1f186450c8212ac2819081096612d41ce8b0d0ace15b451d89f3154628bc592838916512a8e3238645095612a42689019066a103481780c0945f12ac25482f906652466072877f02451e4e3d5879282a3054432186450c8e160425885570a0627b4323864302a219142c084b10a063fa450041519402191c321864109520f8c1fd815105ea12cc496893d0a0613bc5998b3b163a07b42198b4d0822246232ac26b1f1507b60a586450c8619042ab85a50b4e160c203820b03e60f3c7db81ec8aef1954003415182a20fec1828a2f1402191c32182e911d203ec55184b10972155c2bb850313da281c56e80e7017e003402f810702592b7625484371e9e28aa551c15111d22a8c562c6450c82169a551ca010c8e190c551850312c612d47b8800d008641aa551cfe913d923a6322864105da0b8c115822d0aae10c42d2415187c60c1450086470c8a190c32084ab09520ccc0a885570b4e) (q (ReplayFast.packedGroup 6 0x118c2348ab692ab1914320808514a613044c849538c8e190c0428a4d0bae284a4a8c4d51f35253e7e58f56929b3f847ab477f8c8619043bf877514221754507477f8c8619043bf8a0c928f052c7c5415f82be195e00386570d8524f65918217155519560a586549277175c7d3492d895e001c32b875c8f6b1ed454e8a2b04362b5248cc6430c82260c4c085d512fd1ee618680070e261eac32647b5945608641108aa08d7b1af40ae479f96220bbc17182ed05d240244c6900a8d0b186c28f40fb8c8a190434280fb0b1e16344de40fb8c82191434280fb0b2227623cec71f0a3e1dbe3d5876e821b0bb4171822d021a03ea3bfca430bae29123afc75f095d1dd62ed85d900551d4628d851701091cee0a48fe68e1b289c51284f1133d1b162578f6906111a7650086470c86287c289899d09e2288234dc3770a051a1e26e851d06aa1c943ba468593823e044eb433981e2030a19bc337094e0ce232fc2ab0c2916261da839e8a830ef425645378c7e1502058c3c50161142e0e3853e894715fc30944a1852e181a1c6c44d208506e62708530824704fc149804d024506262ad82f707f60f7a015c189005601041c64189895606241bd81b8837715742f941b98056190c320893b127a0bbc1748a3112c6066c4da81b900a625ec83b812c83131904321802b071a01141748041025a25ec25582ef0c8a191c0dd832d016a2554042813f00ea18dc25f818909ce424c3c187510d0e0f6402689b5009e28c418b84a909a2416480c80c4831312ac17782e903360df40c443a38d8a05720a8c69d0b1100ae0158a9080c706541bd850a805700ac3218641127624f432284ab09520bbc17682e303760c8c059895500c603dc09d80d701aa28242d58abb14ee023c82b8a8a80c700ac0dd831700c612a417682e902a2101410480c282a3190c320864514b625ac2248249005606ec191808509560bbc05989550766074c0a184bf0c6e0e8c063907901c21a6c3a8878302a10e8e171813c8377190c320864514b602140dd84c11ea226520ddc06316862b24321864105da0ba41048b1b03fa27d20a8c5410a1a0e82034ca99152a16c454d405d848e05e202dc55f1ef100ae320864309560bbc01580b312aa0b8c0dd81b30e1900ae32186410c8a296c042801b005613044ca8537005e00b44b58955049211241d987050c82190c042864514b600ac2608995005a25540178537003606ec2868049010a0ecc32186410c8a296c4b584490492050431b80e50d361d443c189f30a7d00ae32186410c8a296c0a883a30c82190c01589550286006c02d87510d36191452d805d132a00bc4fc896a80bb05847c6405b8c82190c015895500d214dc04286370f06150428681ba8057006c32186410c8a296c25582ef016200b4015899512d6091c320864300ba28c43228a5b0892012449d893d001a016402d897b136a121432f405d8c86190449d893d00ba0032034c01b0c8619043228a5b010a12ac17784a309420ecc1d78955146202c4016802b00d2019c024899512d626d44bd82470cbf0a4c48c4537810a190c32081d103a626540168954837712ac17782e303750e8e321864109562a5432f8b3083770e8c0dd85368cbf0e7c1c58a3c8a6f190c3208a3d010a27a428b86430c8228f432389e90a5e01dc54b449f8f060fc63a8868687b3074c1d9809682a3091c1248995005e25aa031c6430c8224f40a8806307b224ec3cf4091895612a41994063893e018c04886430c820214322863709520be44bc840314820fc42c085590aae0cb4236843314aa292c1e5904914ba2ce429b9034893f018c04886410c8619142548a0512f2100c52085810ab2155c2198a4b08da29541e58af880c7127c0a88063071b190c320893b127a0032048c091071a197c8034335890e0cd435686088cbf02143218641096a24ec43c88e90d0a13c432f41b98c8e190c0dc8a008c030504124844901c218042db46ad8f7a1aa63a886ac8d4f155c25e45898c8619042c4469d8c861904239846f09c615842f946858c8e190c28241898c8e190c500850b140e0622332c0850c8a190450e84c11315197e4f589ec8313190417782e9150e066c0c4894700a625320c4c04f00a225b2086cadb168e086458d409189560bbc174815106fa0dec2018684810b25940c4809102a2021418c83d8810b25943208647012205443218a59095627cc1ec837d0806021451f409185d225943208647012225dc32f812d1256190c52c892d001a04344f9907314322d2c52785d916a6162627185f68313197c4b281890cca2a220c4c18912ca190c322869d0d52162234ec6410c8e02444bb82e912ca062425582ef017a0df4342c19507e11996320864709560bbc4b280b512a2197c53a808f15321904323896505d202444bb812d008a25a20c4c6410c8e12ac1778965016a254432f82e9012225dc096892b125a05440c4465f8c82191c04889770c8629643228a570ace15a434e418994ea2a240479077153102464b286430c82191c52c864514ae12ac17782ed05d20b8c0c480c70cca02d480b895112ce0244500804f14c6007c4c98151151215a44f890190373142c5038a8681231904322864714ae12ac4b2864314b202442b39053147d024604884ab12ca0df427386410c8a191c52b82ef05c60ba41768189018e) (ReplayFast.packedGroup 6 0x14144fa8b0d06ee40644db427f932628d408cc27f023200324f1c7510c8e191432089e30a26279a84cc739160d2a6e2038a9a80c7191c32184ab05de0ba40314ac985fa29c6372830894cf0bbc17682e905c64022532c09d14ce299455e816d1591299e84c8a7102ce299a84cc16502ea2b6a39cc6470c821ce284bc5270c69425609682a30185424e14e812ca1230b2c09d44f78a6a1da427b508d8ac211ac1ef5089849e08b2839c73507a526464c88f549557082c555506f86c60c041ab906d87c6117c1ef506b80ee026282cc21902b9414e1608278a09b08840ae5049880e410e1f183dca08311ac569503b843607c281bc2f720ad40d617b9076a05f15dc3508100a05711ac2fd50218542075417850178b62131a808c5591fd315fc2fc4fe787d615d27f2c2191ea93f862d885709f8f0c640c34fc586d60d8c60d4fc18f2e1b027ddc53309893ece105815c951310545444faf88220c2a7d3d02b0c453e8639083569f3f28443c04f998a5a079c0454f9387c6117c1e84f8f8b5e16027c6c40706193e2e0098b9c968741e41db8b429f030d8c1804f7d9f8a07ba7bcc6dd0aed3dd62b083dd083e12b27b5cf7502a53da61528616976b2ed40374b338ac22ccc1ee4f5f8ac20f727a7c2fd13ee054a119c38b061108c611982df04612ed61538196969b101c1854b4b86362d0e18f84ac968305b40ae4b3b8ac20fe41ee841f062612b259cc2210432316a59bc21916fd2cd622f840715a52cce226843896630f0c2298332965308844de47698ed21d5258dc3f707b92b4e2b083e0813f027c0364acb840a1612504c1250f420304062827504ee282255dcfc705f92ade1c5871906192aae0f98f549553004c3284aa183ba01c254ec3591ffa0f4254dc71906152a6627289f4952b14d42624a8b855617e2544c22101a52a16143870094f73df417e45f784921c022fac5f7096217d250cc165143127fe4ff8a7587120c32537c0111fb9298e1108f5694c3409c0694a5d9efe0d6252dc9ff061529661b188c094af113c2e64a55803200445da4a4f83fa3d52526c16d0e75292e2d885729493289c51747ab8f5612ba523d047148b0f8c1858a439f9a0f3a520c0e7006128fe0098fdc947b3f7451dc6df1ea928c636b8536944f09d45134a2f8ab213942fd85f90c5618341784a2b878202ca513c27705e1289622e80c294430d8c4624a1f83e6161250ec175143300440a94a1386b2284620383830621283e1e78fb71ea928360fe8f5514173e640ab4a0984aa0bc2503c7090eba13e2502c01502a527e6021900093eb0bcc82e49f38eae1e4c2cc49f181ce03024eac6d30cb51ede09280728f571cd41e747a99ffa0d5a3d0c04313a91e5617a90568f170dac1aa478786c60bf23c0c46507a51dce1c5830c8ed7166c1e9861908be17ea357c1470d5d0cd609f83348c9718f4325476385ee41323a2c14b1f81142e31f850a8c0318f430044a18c761282381c25320211bd6126822a8b6f18f42db45b58c7a16d2090c13f0241047e09f811e8c4318e431046238c72188a30ec6390c39187e31c861e8127050c0494095828602522d9c63d0b65180e31d860282a7051c0a94157828e055a0aac14702a9026e0a1809a812f050c04b453d8c7e14f229dc63f0a75150e31f854281cb050407240e18282038206fc14101bd038e0a080e28c0b18ec30246098c761822303c63b0c0d14fe31f853e8de71c0c37940078dea001a370c6f50dc11a9637a86a48d271bd434946738dea19ca351c7450d451a463a286908ce31d14338472b8f021caa369c7810da51b3e3c086ce8e831e843a046eb8f421baa394c7b70e511bbe3db86ee8ec31dcc3c546a18ee61a823aec7950ed519de3ca86768e9b1eac3b1466b8f5619aa3a5c7a90f0d1d263d48760895f1d7425744a58e9a12923a3c74b09491bfe3a484a48dfb1d1c25242db8dfe0b6a32dc6fd05b5001e32d80068c9b193400349ef85e63dba04cc143013127b60a58f9283df052c0f7415d829205720adc14902b5128e32184a293d71914810465f8c86197a1ecc14307b127a631f909293b3114c82c49d7877a414a3a9c25320251bee3a88fe48aa7191c2a945518c8e15421eec2f707b90f6e17b83da87bf0bdc1ef43e185ee0f8230bc6430c2d174632285d08c6b190431a45cf8c8a173a2e6c6450b99172e32285ca8c67190431946318c8218c2317c6410c5d185632186148c27190c30946118c8618420bbc1770d930b6c37d87a10d911c0616d84a50ea61c024eac12502351bde37b82da939f0b6c3818700939b0e6c18849c58082027403849bd82923eba4cac41113291dc62578f5f0ee106f60d48e34836f06dc17081bc936b00fc4d9c3631f211f0e01e8f6a8d0b136c34246d18f861b424d7cf670d610e8e0a483a2934f07f44f7499d82963ee24cac4631fa106ee32186410375264e04286470c86282c2eb8a3893233d9c36c467d8e8a19f249ec93d15c526367dd8ad2931716c42cc497f92fe26e24c0c56713a925fe322864113a6163c4e7497d861a25ee2cc87170f2f1dcc3cb47af8ee61eba4bbc6470c8a25f44e784c11399259e4b38b1092db0ba4171865304fd25ae1c8838b166925a656981a9160d259e57c841115e907c60a581f08e271eac38983088d5f055c25789c50d5d25960a389a692c7)))) (q (q (ReplayFast.packedGroup 6 0x1dd60158b028ed31da427c475185ea12f20f6c019060104660b3815a805700ac0d082ef05c607b408c8317036a24641c189b715e9046608c8afe83db046457f802b0342191c322864305de0b8c26881610eea06d42708919210214141c1835b031607b40dd8abd1fb22b1a0f6cb251fb22b5a0ddc0191e9d046608c81ed0ea21e7c0dd84bf120e2c547a88664920f04640f687510f3e06ec7d5846c8f3f052c32286430c820ba4171826104f609e42ae85f10b4a169c22f846b080e082c7dc8af88ea30bbc17682e905c6402a0f6c02b05de0b8c27081b4830f191432185570b020f8c57c81ed15d1046632286430c82061c3cf84e3023215642f985f10b02160c130845f07c607cc57481519f7e07ba08cc1870f3e138c1e4864509520ba41718b11161a16c408c840515de1d441f58905120e415c0a8411985de0bb417482e305e6046449e90770ca6402249ec2ef1ea600aa49dcfdf02b524d632e87668f3f1e7c58a41878f3e061c58a49198c8e19041c24187830e2be2474c01914f51ed627084bc8ccb1ed433247758056191c32082ef05c606d40d984e1073614a2332c6650eea25523dac6470c8a190c3da87750baa285c50d84c113111ed632189530f6a13044c785d7130d1ed6322864314a2175c50a479f80560bbc1718b110f3e2c340da84bf0c8e190425584a909c214a41c187b506662bd44bc899515f11ed6840835b0c82138432385290706137c17782ed05d20b8c1cd8a9121061c84805814b1ec51e7e26f802b0c8e19043cf861b160e1384294838305de0b8c0d98f5b073612bc1e68af48f3f16c401586470c8a190417782e3126a12bc38c879f09c214a41c181b307360c2457a479f85de0b8c0da47518c8e190c255837b0a051d16521830c8e730bf41ebc9f702ad0f3638c8308861f1ebc2f2422f8352056a031d08505fd00ae32086430056018c27185f30be208bc08b846e84fb224c289888e845f018c0c3c4e31319018e58a873900c62c1a086d08b0dfd03ee4f4849f07b1018e2e98063146a1e7a031c2e305d20bb4177900b0ba609ec01580630c8a190c320805b158a16942368af90416101c2318953133a0f4c39b86e11eaa07cc07d89c70b062c3207dc515061d02160a584ae80d3118c1e9402ba13200ac32186470962140c1ad89d315d200cc26e875102962302015c9cb00c6191432084a901f600ac4f38069021a016c2ab822f00c6190418b846d13c22d3c18b86450c82279c04282ef05da09f2086c6450c8203ec4f380851396018c17782ed021a2cb418b827d168d0436322864101f6279c04289cb00c60bbc1768187062e043413ec4c11f8e260a117cb2b080a26020c3cad705da0b8c1168985162d01a607d89cb05da0b8c2ae8069045a2b5c58b8985165903ee4e590990c8e191432184a905da0b8c07d85590ac21574116806915ae2c5c5968405165608644dd89c10ace270a034c6430c8e12c4281837700c60c5c2ae855921320d6c25c82f50e722c3417682e3045a01a456a8a7d15c22b6c0a5818680d3194c2558b1120ee0e844bf89e3072201a20c3c4dd0b6200e44f188c081f7272c84c806305da0b8c07d88e9045e08b402d8311030e190c25c806305ea1ce425582e905c60e84236907704fa258c4e4830f8bae277a0c3cb2f15c60c5c18c8b4914f2137452640fba132018c323830f01f60f343da40fb80c6272c25c82f50e72191432084ab05de0bb418880fb0b562cb45aa8ae106320c5c53b818707422d1c0b6907708e624621e6d0990c86018c2038431085a294c1eb83cd08da118c4ef43d795c62d5410c8b22879b426452986470c361754590814b08da0f4c4bb89da861f272c84c86430c8e018c322864107ae016c2ab85ab12761d1449e830f13ca175423689da861f24f420386430a260f3418789d0879b19142ea83cd08da27723a2cb1f154e085c56f43cd8baa159c3a28b1915aa0f340a489778e6a143a3a2c5d50e8a2a9410b8ad89277191c3dac9bf0a260c3c4dc43d78c8e191432184a90f6a27044e1893b0c3603ec597843707ae25e44bb89ba92771ed45aa8b2112762b824ddc9fd0a2a26ea2d0c217128d08be2d0822f085a158a536c01902a5294e59e861b167d28d658a861b1621274e03184b9200d272e17c86470c8612c428285030972018c17a84ab1395054613c815093970e041bd450f8a1e12ba4e3c6450c8200ac52985690ace3efc7aa47458bae1d12117c2ed05c608ba47dc6b11eba057234dc74d098d018e39c8063160d09fe32b815c812325ac47d406381221a6c031832d1eb609fc57a830914da2a0438d800f0072001a4dbc2ef05da0ba41718fd92011264e1c88389152525a617782ed05d20b8c57a8a91201223ee4b48fd88d371914323809109a212ac39c839d11f63e145338fe30d362bd24bbc56716a523ee17782ed02fd1bee339871a8d370e247ec41198c8e190c25a869b0231024639c8b07012209fe1c48af48233191c32182ef05d212d456e40918122191c32182ef05d2046427185030a0a0ddc0ca4119823202442558739073a13741798af5162a190413f88fb0d8909fe37d864705d20b8c28a85d511e609fa08cc09109561ce41ce82f315fe25dc4c98b150c86274432089d311060ba417185d70baa271c08c89ca932712ac39c839d1106191c32184e30a06) (ReplayFast.packedGroup 6 0x104c1e74a33946628e61c8838b1df128de167813a946b0f8c0614a33997e0e2465b4a2f829605247184a2d87d6272a514c5ef0c61289e166909694370b243184a1788b6030250ac5290a62076c8284a0993c20c42501c46315392806335870705fd27f61e1855293e71c443a48a9493d310c406d46cf8d9e1bc24f3c5a70b5a113c2e849e58b62270e4e184c693bb118c4ee49e38896030a4f0c44d05e1277e1c8835893bb0d647fe83d293b71c24390908293a70b1c06c813c93a3077414d828293970c044e4cfc307a1271e2098fd093871c643b249c187f2411c19582f0937f0f0c2a8469381a60c34349871a9377112c17449b98c4e16924d8c4df08d20d6213fc149042e09fa4cfc4f1133d26b622583d5086d26ae272905c934b10bc2af83dc93470ac411b86f89343121c02984f502421ab4303499f839a14fa4c9c2a90a0218524c4c1e7016924d60b684c7126a05724b6c44d12d3116c06d4953825602fa48cc4310621241e22e85d08eeb0b3429447038a8a14b2362c0c50182095407b46478a8a141a002c0052041190e0028b3a8c8300145a545f5800a2d0a2a0c005141112b60028a4889570014517438d800a3dd2181c005144d0bc6002854085df00141c642ed800a1c0a174c00509590a0e00282f085030a0416e828285c700d47ee42d98f221e320cdc57507a21cd43c6418780320bfc02dc9f702a900ae1c18308800b016c3ba802b05de0ba416c80050012264c0cb898900e6241c4a98862800b001417a800d030e25b40cd808720f1066e00282f5001a061c02282ef05d200ac020819b0eea0b64181418792320b8c0028795030d0b8e002896d09560e8483c82e30c86190417485f485b30014255802b06f20c5c1be87750c8e190c17782ed12321b144b482d90082264c0c0898900da299442b885309e220e2362ca910eea2c1c1c886c48d7b1af4180499b8eae1d3454a470d8f82188a181c46f13361c320c3c4ab07422a443ba81870605266e57c84651561246648c8004932f0f5423749938c86190425a84b90be12626321864105d20b8c25a84b90be6044413c45f588de17d24b6c2e3027204f4022800505ea016c00686430c8225ae25a84b90be2045c2f94969805612ac1be89ef06f1016e02d8b1492bf1ef44a5c6a9023d0b6601582d8925f04841ec86ab87da1aaa386c6470c861c344cf89ad09de26aa386c18b0c8e190c7b0870c8d7b051c8424665849211242da86538a6e191636b87a28123052435e405b800a016c323864506460bbc176817f09a1016e0158b0300b602445018b0c80b70014048805b15fe137c32286430bfe2c442d8892f0eae3e6c3a68761098e3f8401586450c860bbc1748197158605344d8409195fe174c23685d305de0bb417482e304f606043324005800a191c32084ab05de0b8c1cf81b30a5e26e44b58968800b0ba4177802b032e0014323864509560bb403a8091137213444c9817f00360cb41bc89c51312241c4cb894b1402268431bc1c70a2a0ecc206c537093e0262048ca67000a06843298a6705de0b8c0da86470c820e0c29484b3096a024431b907712d9024632082ef05c606d432383830a5212d40028aff0122299c81a896d08e6103231bc091000a11b457f840d85d20bbc01581970c8e1914321863709560bb4268899302fe10341968379138a2624483894b12be267c500899b134626944d08143075a074c2248249091611ec15a828b0e01024653380050c8e19040488fd509ca14ac0d083830ca72bfc7ec8af4812302445338653008a001425582ef05c60e740da808b15fe264e323864505de0bb4268802d02fd024653384ab073e3f544dc8af501222a424b5c99312d62a5a4dcc00515fd26de10b8f5493531e4417f498f807601f24c6c42d07c11c3632386430e19262617782ed05d20b8c4c4836b15060d8c4c4c02b164e0d9454349859f2e05524c1c46507a1260601f83588ee3006417e46858ee21a124bfc01905fd25e61f582fe92ef3e6c4b3c6dd1ea91ede02187b692c73e5c0ab495583e61e7e09280c48eff0fec1ee46c589560d6c26c83a10c8e00f436285350f3d1b16255802b06f20d6c26c8aff062e12a457a469d89b22302181c02b09560bbc174819b06fa2a041b5869d160d061e1c88b06800b1dd41818005030d12a61c58fdb2105061e32086470a5e068426c84bf05de0bb417482e320123d6439d400595ea061c3ba84d9097e12ac1c1839f09520d6c55180050d8912a6020802b095612a417782e9067602740cb8070830f0c0c0c38775005612ac1be877f07062bd426c8953150200e4551477f8c8e19042978529034213943bf895386d62a023bfc4d90efe17fc58a477f85de0ba432386450c860bb41718a2d1452130439d9008860712ac1ce81870efe1dd41818af5160e00ac323864305de0ba429a8389147213d40cb89a88607191c1818af51f522c1a181caf50c8e19143218b070a6a0e2451b8a390ace0c0c5194187830e2c323bfc4ab095212fc1994187897e12ac254833315ea1914321897915f21dfc0c3858112ce29123bfc4a905d20b8c2ab85590866259c58a846d04f61dfa49ec21b13e52466323864109ca14a4323864105de0b8c1cd84e5036614aa483cb031586063454045f584f217d2478c03300191e7e47888c08cb304fc14980530cb1)) (q (ReplayFast.packedGroup 6 0xd8c3d4513584a21742899c2c102713dae0b38f6aa2630e2c52e8772a25f104c49684af0e321cd4873834d869a0f4a896c4070ee5130e31f863d098531ce1a583d294c329840f841ad8da206b2606cc0d172a2714639512ba07a2caa379c6f304e51ea601f84650f5244a61f58982805700ac7c2497b92f63d427c6c3831f19449e31385fa958b059c56281188a3f147c2d6473382961cca7e6d0e31f9a2912892cc13002e37b2521c41307d6290c8715123816200c2890c035000d447e33387bea23b00dc7ee511b9c76063460c4fa3936e3e8c8804ffb9ff60c2288cc41904361a4a88bc0dd019544561308946a22713544965085a10a0bf2888c165221f23ec0aa510d8a2e056a885c03b125944262fe86b2a20f135c32a51058b5e131a880c1672201147e30c851e94c3298436c5103813a01b2880c21702b943fe10c83a2a1fb10a44dc4fcf88263f3c87144e987d607f42744a7194e2231287dc013173d3806700816d1bb140660ba901893e727cc18450f9806205840dd50f7895e43d63c88770a1e7298439750f187d637b2877c26b09ae3e52876c6e10f61429e20990a6a1d70fac7dfc465007e3efa874ca710ee1439e209830c8c9f104c3278a44a1cb0b2c09c4fa186b6272a399c73314891c267d08708a1c7104c18550e1807e31ba5b8c16702ca2dc286fc1250181437626c9084a1b70ed41bc4a2b80da28ac03950d98542065a86bc20921ab0a8c06049ff89ba27fa08ec11d0205431e15182a1218e0b9c15182a1016601b2869c6710d6d42ce00c90b294a329140098a50a1a31364655475d8bfe178a359c15709f21d7435950098d621adc7cb8f670f222b643aa44eb935e0c22274c019201213a427550cf9fca3ede7db83ce87af0f5c0f650cd86ea02ac03850cb8e360c2a864c2cd0b4d431e03983c100d943162d8893c9fef051c7fb50c38c4e17c2860c70f05fd42fe1658530a17b01bc1538070a1770b2c09e50b9997e07f4677496782aa259c35a50b7859a18ca0c9c19303220a0a85ac6190b4d27264e482fea1673dec17f50b188ca0d5a857c1470ebe006485150ad89ba32b2855c165004d42a60b38fc0a14f428c39b8780a14b11542e550a3807e001a7e0c22102ba3f044c550a183fa3f9284fc423213b0fd41ee509b81ba030a84cc0dd004d425e53882fea1031b94185507f8b5e26e2828cfdb1ea93e26232803f1f110d1e1a383d0936f07f44db502f88560f72810c7190f222b6280cc1550ad6131a805c4d906c61af2275c3010e1e1c2c35c876109d6055a804c019028e3e6c3af86bd0ec21ae42ba84f502ad3ff657c875e9fef00644964fe789be32ca276c34506923efa274c01909da13a40ab8fe70ec21ad27f9c20b080e3ea27f1c46309be1d6a7efc167030d3f6e10585a89fb3101c10585af0b513f561c181a10a612676135846713390546135846702a13f1e65984d719553f0e0ed81b29f7f1ccc1e845f7828217da553c013154d2b7e26e8ade92ef052c4bb493d829624f234bc1410d2d3ee60a5907e954b00f45524f95828e3e524cdc4d513351966242865894b3136452c4ef985623be25a7c1cb169d2d2e0a18b4a9f57052c58146bd80321af24d1c287134525460a3895094df051c5374335852e0cd2325c1410c952c6e2ad8b1a9ea7074c7a94b55838e2d525a9c4e52029268614a89a0965711245a94abd87662caa0c2c4871579060e0c282eb03052b1e2728ac694cf1124533470389c21c0a4d8c03f13613ea62ae8ff2937315744dc44a1890e128237ac2c50de92c361638b0c9f0f0b3c3184f7f859e04f2483c25d120d26261e3898894530b0c5144f799f5e10445214f7588be101c1f04f618a8a13427adc3930352253a7acc2e105d608aa7a9c3b3012e127c5954f5188320c2a7a7c1d503653be614382370cb52d5628b853696a709242da4b4f80a2063a5a5c2890396273a34bc44904921a5a5a4c5210c652d1e2b084bc968713843534b3f9f46057259ec4fd0a51179e2718545097a2cbc2f385028de71bcc3df4b3b87061d62597c4e10a8a14aa596c55f1fed2cae0e9853e8bef11242fb4b278c36166a355c6ab01352c962dc84d0929710443a242db92960b6a331c56d01c1088e37b866304451d063a3874108352c8e1f6865a96432be438d8308963f2bd419e4b19827e40ba58bc69f02012c5600a801906dd2c46085812c961b036409c4b0788ae1012581c03b000d2bfe1fe82e895f305240034af5876e0c42275c4eb0ae92bbe15481d503292ba634f810495c7138c2ac860b0bf12b863a686b095bf0e447c34add8332218a56dc03f071229d47bf89b095b30bf41a0830895af13543aa464f8c9e1cba502c18d14092b562ab85ac958f189c29444f789aa13da562cfdf02a5282e50581ee958716e42c1473980321ce255ec2970c091a0e81e868295633de40f84aa78b620bfc52684c6833b119c1e9419983320b9c0ce4aa587161ee254ec031152f113454ac3c505d12a4e1c983089523002c0f181d701152a1e0e983b30a6d2a0e17a852107720e72374c2cb0a4618d2071c2490892038c374809895030bdc17a839f094e10ca53ec2f705ea29ee226843294f30d741b0874694ef0bcc305837894cf09242d94a6588ce0f42529c3cf14a33f0c17f44a3854a128a526c7910ec9292630585f2948b) (q (ReplayFast.packedGroup 6 0x98c133826b08ca00fc02e814b147a428c7df864d163207cc39383e307d63d747b68a61220209fc0b581690406409456086f894c33b4c7678ecb0aba46b2521c29b04f1103e30585f087d301740a5803f133a099c1318e351d662bcc5788a3d04fe103c7df91d9047e05a41ae83e882bf052c0af499d88ca00fc0a58ae90ca11b2602880248d8f46cc720459982ce462a0fbc03b191505e61f181f30185017602e81f7097e05e400c8dd682f3004c00c821723b61b0c36f8f5702ba07c47aa81c304c608fc0bc86c7204a290c10141f780ba052c85340fd8826085c0fb91eb01fa29820fbc217082645ea0a8c1f3213501760a8805d03ee006456680c704620f2421d8ebb082a086c45b88b5133a385c71a917d09a641720fbc05d02a22aa40fb4241882a46dc8d986df20762a2407e90270e5e0f4a0fbce410296467401f90a307c628f4558872703e609ac7b68ee723ea3b6202ec151097e2ebc1f581f70032004c6fd8415043645e41e7826704c61cbc39b90271eba1e4c37080d123c23d541208dd70b361664531815d0c72070c364805c975f05446fc80191dc62aa601f91b282a305445548acd802600641918b9e95530544391c0191bdd05460a880c703ee16e42ae814b23b23efc20383e31f6216a48b98629049608aa0fbc14b03ee1c8c8758df88e47052c875832317a238fc01f8e6683ef052c8758eb882a337745fb8aa9002607dc391815106462eba0a8c46502a107de6ee8aa917ee44a43978737204e3d7437090511bd2085c8f081f11eaa099c13181f7002612fc0ae8f57038605e456686c88e473b94232803f04d6137c80f82fb21621c8c350810495532fdc232803f233e2aa42ab919d07c645cc7ed81f3147a37a2554caa91dc92fde232803f029600647998bf70aae16e48ce83e322e63f6c0f98a3d06462f0451f8e6b23b12fde00c803f15523a2c1918bf71ccf059413f4aa988ca00fc1358ab115520c8c5de4ddd9cce3772828c46509be000a6eec4651bba385c0a8c4df02a20f8c8284ddd9d7244a439b86e11bba07c413591f89bbb085c6ee505184d643b2735c4070dbe4142733c019007e3ccc733855708ca00fc8ce83e322e607cc51e8e6b1fb709ac26f90ec947b052c51e4f338032467a733cf33236a399a7ecc3eb03fa15cc1e78fd91ea929962038fda8bc316e44dc41518b72155c135846714ca0544398873703e61eb43708ac303e217f410590b50bc143b62ab917323ae07cc2fe81ef21da178a80fc46704d629943968f7b203e000417f51f99cd6385c4db8f329587155c561501b8c16406a8fbc60b0a09447e88f80e094a7006452951f58ab246b2372c6e5060147ce20991f1069e0d444e351f182961ee41a58fb8a3df12bc1a3892c8007000c000875b05f63d928f6c17d04bd47ae20990f3a1e60f4a8f4c6ed04e527ee4fd80e49f6f10447db8f9ca3cf138474c51e5889616a28f1c039184947860a080ca8bbf18e431d85dea3bf10441e751dd89ba33ca8edc71921c5476601f84651f71475e2ab85b90b011d7626b875ca2d31b743d781ef22d2178a8eac3651ec9474e26f8ebca34f119401f875b234e3d928e8c60b0a05473e26e84df1ba53d3626f8f4c9e13137426f8f08930311944c051cd9f6a31ba8e5c1e301653e7e23287370e4e3e7c4c051c985c218d28e3c4dd1a6947161e2833ca387137474c51c189be34ea8dfd0ed0bc946f626e8ec2a377093411651b9859e18d28dbc691151146d61358ab0a367105410d917b829645ea507c21b082a283a593c4db164d46c62ac900ca35f137459d440f82962aea1f4c40f07d145b6305916d15c546b63058586a35708647da51a986ca307259dc4af0e6a2cea8d3c2fb12592cee3c08465007e2cea8d2ce4309b638f28d1c4df1d9146861358ec8a33f0fac8cec14b1f7d466e26f8ee4a333137c76d4f4789be13747a3464b8892192a558c14b1561465e1358eda9553052c5748aa8a32b137c6ce50e1807a4382509c14b000e3ee43938a12a32707cc8828584a3231cf420e4b3b880e2cec188518f9f5643028c6c3eb0eb52b7e01e8ade9ac3137c26e8d60a31723ec0a951898496160a8c3c1df21b1461649c85b2a307346c10d8e40968f13945a35181842e086c738517f807645ee8bd8576a21307cc884517d82963e6c3478a88a23b005c88e43e987d20f943804a1f8b5e287a8bdc68f01a52c9e7cd8797164d45e620a8fb7207545de01e8c8aa2eb155c8b949eb899e27aa8b9c5b90b0945c62dc85a4a2df101c4e651398b5244e42d2516d8be20b0c31a510b8292442a8b4c5fd22d145ae1358dfca2d307cc2c3415f842e057a8b3c4311399195e0a381670cad1a5e31e8696a2cb0b342938632a1ef0db487b516382923f2251ec217147945860d4807ca2bf02a41414ab1842e2ac28aec01315750dd61ba82e8a2b713743af515986c643d28abc35b0ee1195e32b822e872f0e5c174515586c645160a39144a2a7322c1cd8e3c868f00043c88735068e0c028a8c2e1032d453e01f8d948e131c24180514d89ba0e443ac514b89ba3b528a4c4dd095d1a1626d8684a28f0274037514580322aea8a1c4651369450639a8798a03f407c1e8513f842e3ed289ec26b1d7944ee2d49139859218ca3d4c4d90f513db601f846509b23db2858c03f216144de23785fa8f53) (ReplayFast.packedGroup 6 0x17ac1648471045603ac4dac10b0181264e828890981d62422497cb550972113c2dd892307ba24ba359ca250b090ff61fe811f16aa1acc1fd846c8d670ff472184df0d6638cc0f9811f08be0514239879f183200e48ea495180720d941ab492fa0a238da359c1f316aa12e42018585208e116417843fd83e62d5425c86a90b0a030c22e83fd1c660bc482343fd87fa35f45aa84b903e61aa42c3860b1c76047c22f814513690ff617c8b55097207cc35485870c1638ec2c2879f06fe0d8c1fe46a9823e117c5aa8dd707c6100c1fd8e331c6e00644e441f1824a01ba08fcb551bae12e408f86a907c61acc20183fb1c6638dc2318e4303e207cc2c1860b201638ea0f8c4b503e21acc5aa86a907f638dc2318e431c62375c2018e330032047c25c89510b0617e405e8261125e282a4a8c1f10d662d5435483fb1c6e118c72184031c6615fc3058951113124be6eb8009096a062c039850922351ace08f81f111ba1aa425a8b550972100c719836506c6306471d86b31c86182c57185830a1217c410282c303251ace5aa86a907f638dc1f181451fc51aa608f81f116aa12e482385810b0a38cc15286a906ca0d8c60c8e3b0c161acc3ded0250f411ace0f884b907be38dc5aa811f0b02411c71986a906c638ec3058e4308c61ef471846a99bae07c48238e33003212e408f8b550b0a07cc2c085fd07be38dc46e846308ca390c6be860b1c761364359818b031a1edc60c411f83e22d547188dd7023e411c71986a903e615ec49788dd11ca1dc470b8f7c925f1aa45aa857b03e2047c8238e3308b212d44c946a98972047c1ef8e3703e2411c7198b551c62161c354836506c6306471d860b1c86118c3cf87bd9afa0a0449746a98972047c1ef8e3703e2237423184651c860ff46be411f83e22d542b28e311bae15e42be8e6711ba239444c8e1708f607e446383fb1c6e118c23286051afa1ef4354811f0212209a733cb550af2116425a81f1080638cc4c9c3631c7605ac281495186c638ea1fecb551bae15ec305879f1c7630640c68adc83e312e41ad89e107c238dc0f8905107fa0bc2497c26b11990ff65aa892312da25445aa8e310972082c7aa86df0f220ff42c2824b051d0ff65aa8dd707c60ff485349238b921174484c0db051f0b1c11641f196aa12e44f0828f0b5a082c71884b503e217ec2f8860b04c238ec26c894683e32d5425c89e1051e16942de85b90b5a07c41f08e371bae390c23189230af215ec4c9889f10de053442780c3030606040738f58851f0bc44f084b916aa16ec2d48e31051e082c4a88f550dba24247218619125d25465aa84b903e610042c2492f83e21b6c3d6892f09be1772497c4b913c20f842318e3692132d546eb860b0c4e38ec4a88e3c851f07c425c89e107c238dc5aa891512460f2c48483bd07d107c65aa84b9096a17f40f882611c2e17e4721901f0bae24947c3892f14e507c62fe84b913c20f8471b84b503e217e473388cc83e317f425c89e107c238dc5aa84b51fb6390c2f882c303e2414414785a9125f16ec178428f8456167c8c441f18bfa3f6c72184b9096a17c416189e116aa07c4147822d049609442c1428f96aa12e406d906f08ba0bc20f8c5fd1fb6390c85184b9096a17c471889e107c238dc1ad8b55028a189c71e81f10b5216ec17483bf07820ed457a8e3509ba456c8a483890dc21c9447688c111e620a43f181ef1302420c23d8039051e24ba0f8cb551c62375c25c820b0b3e07c42c086df07c61e4420190a783da38ca851c4b9096a17c4161829d2137042413c506f8b0602ec2c050519a3638c472082312306105445a4fdb8ba612e45aa84b5058209ec14c829b0b0e160c22a90511c763f6c282505187c62d5482884031c65414626b835b0d7a375a812c2c104f5407e718800904c209ac08d8d7ca013136471d4fdb877e0ba2733c4631c85385e13084b9096a17f42ec85f91c8537761858e3496ab2d542268ddc94a70fac5294b559c2e2d547338f330185399e70b84b907ba38dc7ed82090496095c12a8e6701b616a468d84151c813f6e5aa82a301823cce22d82e89cd709ac7214e679c6212e4125825704aa22d406d85a92305385e2298ddd96aa0ba25d7c20b211d2d567188dd71c7e07f400483bd078a2fdc5aa8e3b09b21abc0c5818d00e230625aacbf7096a0ef41db83c316aa38e471f85070a06062c2fe82a9175e184a5fbcdd700320044719832717612ebe6eb8e3103fa1abc0ab84dd0d6a38f43b08ac71fc239025aacdd71c7e38c40fe8145096a0c6c1de83c3064a0cbc71a8e33176229545748e3b0a0e062c804815695d34374510405b80b60bf2566cea9035238ca554c1a91d3128ae0928a2a951300f48a64a61807a44c24cec9e1208d0cd631d833492cb00644b2472389b2452a37cc3ab16a91b1e26c906e87d31004174424184aa0822101c0d102a23d520b4c125017d052e06e8a348007000c2328fce80bb0bd47b7400380ba004c00c8b9f00ba00640a580171826119407c80c7000613746fb8137073643947c2414b8e4601761f4803f02d21b1c0b4803f00ba052c120864d1da23d748808dfa82d32674135826108ca00fc0a581691c8615748ce83eb1c7e080c7d5914d0e4e38f47b684e50c4e292471d42038296322c8d78e3d22a62734563842502d70f0c1744169933a))))) (q (q (q (ReplayFast.packedGroup 6 0x82c08980a307c6030c57281f31eaa1b7c3c88abf04960b1c0588aeb0032259c0b0803106720bf41b28a7e81630c9c19582e88147028c55f811301fe2a7c07380bb0186100c57586db14fe00540a3893f0d160b1c11682e51cce04bc05840bb84162b9405d8af701462c3c55f86db14fe00540f98f550dbe1e4439a83cf08222bc418c82ff15d51b6e57280ff153e039c07f8a9f0146044c36d8a8d058e08b410280c3017e100c0928abf15d62ab400c918e927f00c4398c2c72375028e08980ff153e02ec57b81410286082c1138229145e2b940738abf01460ce44a187310806402a19cc0a906721f3e10382828e6305040a187cd0f9e003482b803316322ab236dc0e70282050c04e80410f9a1f3c00640a381ce2afc0a0813f028629fc00a86db03e6081c7aa82830dbe0b8c54680a3128602f449f46db81ce2afc53f8015018602fc200840315d61a2c14182ab15860604351ca9500611a2e07380bf14fe05040a182e71cce1a2c0f187cd0f9e412a345c03101460bfc54691210e1d044e07f8a9f02260f8c07380c30182092c151820882932c5c398411396122b9408981488673254c8af414981fe2a7c1058ae501762bdc0738acf1eaa1b7c39a83cf07a2101c1058ae51eaa1b6433c8141027e050c0a487f9127e1fdc006807f00662a3403c838306220e2c578414984162b947aa86dd02920ce40978125151a29fc01a8577002a2afa19cc465155903fe1058acf01fe2c2457291e1204e1b644db8abe81ff082c8f090270db203fc0f98f5515c903fe10580bb15ee4784813872f01fe0f8c20083cf148a101c3758af081ff031c19c80cf858e08aa05dc14104162b9405d80ff0d162a7c55f81fd1612156c1fd83dd080e033c34786c1159e08c4880842b1ce62bea345c0ff01762b9407380c307f62c24089c1fd157d03fe1058ae501760bdc0a081430d162a7c0738801017e2504006807f00b2041c02340bb83e62b9417b8141027e082c05d80ff0d4602f43fb868b153e003406c8113022a41044ab89591626128c2ec895c8d47082c572824b03e61a8c3458a9e8d472694147468b82821a2a07fc1f30282039c3458a9e817707cc57282f7027e050c1058aad01fe02ec05b901f08be1a8c080803700763f6c53f8a8d013a1f42351c69f0db63d5207fcae5155a07cc17b8141027e082c82887f71fb62c347aa86df0d4603fc080826b08be2b4c589505185ee02f480f8b0d20c5407e58683daa01700645754fdb806e00ec53f8f6f15192c662328b189f1f051c00c90e906123d9c59083490ead3df61538e669ea311bc5714f159ece3eba0a5c6710f22009c0a582fe9ce70fec2ad83dd22ea1acc21c468b9eaa1a2c0654e67825a02fa70ec41121fd24ee00881651276055270bc46508d23c526eecd871af6118c6b84d8788d238725fbce8708d2361a5aacb551ce611a46c14b5588c611946c449e1882a43ca497c44d086d1ad614386b484db1bbc13646b5847e1bda354cf550db23d9c7a8461f88b2172a1fec5590b0e160422c82570b9d018e00c814700c508962a281718a0e140c1548612828b1394861411f8d5224bc174811f08be089420381451c6e0f4c3968f7b1f2e05c41fe8dd7096a0cbc19283c3176238cc35a8a211c750516112811f080e051430f8d7d08d6390c26f89e114b638d2505cf670615278649782e9063605c235ac01902ae062c4f085068c3f047c07c803f08e608944ce8e3302e224bc08f845f16aa051425a82e90c3e26cc71d461f8a9a182c0b9c9e10a0505c611281711c6e26747198407125e0ba45fb81730d621adc35a8f971ece1e4436e8a0b1c6a10b430f4a0b828a0bf43aa83410619187e112840707fa38c47aa9183085637720b9c92f044a0ba45fb81711c6e375c71c83fd02aa05840ba8bb1153a05cc073831d087105ce5fb8225133a38cc2038145085638d452d830b0e221c6c7bd800706920bf20b8cdd71c72047c1128407125e0ff422f8b551c6212e41e483d30e5a1cdc7cb86e11eaa082c0b8858105d22fdc0aa816102ea2ec454e80e7086e385c2d3417187fa38c408f845f044a101c1e987370dc23d540f782b10e5a3e5c39a83c91bae38e44978b55159e2b440a28a0b0af60ba4061825d0b9e162c2ce88a917ee055c0aa828902e205cc37b846d0f8245242e9861e9417098408f8225125e2d5425c84b50b0e095c2e7859d0be611b2112c92f044a38d4375caf505d10896112838309720f7471b811f08be2d5450586eb1fa6390270bc5eb08d9282e1838225125e0bc41db90470665089625c83dd1c6e047c22f83111c6a08947e78d1a844b0c4471a8a0b09720f7471b892f023e117c5aa822507a6104472082f1208e039c19b86eb8b72475c23685eb0b49089606383111c6a38c425c83dd1c6e0ff45aa872f0e5a1cdc3a687931ef61b840f78f5504160ac470b858b0b5216bc2dc8e391cce10242058dd7125e2b3c56882f1098e411c0b98e33044a1dc43758a789ccf3ef40a28f9b125e23ac178834111b5385e25c83dd1c6e047c5aa8e410822385c30c8f870b2a17ac7c74e1787fa22741308b55097212d448b858f122615ec48a85f30bae390a505c0c109720f7408f810b08dd27264728add09e22382497c4b9125e264e22683dc925f113471b8b5509721acc102892f0b02047c4c985a50b52) (ReplayFast.packedGroup 6 0x3fdc7c88d9b007a34e40978cb096432c846fd811f068a2bd4174831f06420c547688bd31d5a059c008875f095e1ae40a581f3225d2c865048dfb023e0d1422682ef05d229ec1de8313063a0c6c7568bd303060594422884706863fda4c9c4b91325282625c8f7d1d5a37ec00c8345097212d4257875f0e321e4435c82ff0ee20f8c1ad836307ba3b64203844d05d20c2c1e18ebb0a0e0c7418d818b17a6287476849b586b62302480c4b921390d4e0978d38868b24041a284d91db2137476f84df1dce12ec1a98ebb14120bbc1db82e908a6116c4da9062941312d45044901868a136476c84dd1dbe137c77384b50706240475d8a09862228242268b2105d148de2f5850292030e0c1a284d91db2137426f8ee707163b7c25c89011d8e2cf44c9c45313252cf625a82e905e22c862a385030bd614a2480ccb108be0f247e78d39025e11ba1a2c4d91db2137476f84df1dce2c84763834512023aec1a983830682237459e862b05e2116c2298fcf1a7225b411692358496030a59ec4b9096a2cf42f84901868a2c8476384d91db2137c773890105e223741a088ed228b0edc1744feb872a0ba2480c4b908a6240418a8ead07d63b8c30584590b010d1626e8edf1bf60d141a5835106a63aec7f582e9062a45147564feb872a0ef446c4b2189ba3b7c26f8ee71bf612e41ef8ad3089648d42038b2106960d447f587b91d753fae74e811f085a08c469c82e9042e0e544574b2189be3b9c5698e9d023e2c8475d842d046234e410b88b896433fac756835306820d3c5904feb89723faa590cdfb09720f7c91a917a86a7047c6fd83090e223dec1a98ec724760d141a8877116423ab400880b117a50d4e1a983090e36136476c8dfb09720f7c91b83e3246a0d2401c8351212e30c446e83771d590d4e08f83090e2a1c8426f8ee71bf6117c91d8ec708d6366c01f8b21246a0d4a91dc3090e2e3ef438a87210e223dec26c8ed91bf60f441f18353069200e43b88c311d5a48e61bb904686a737ec08f835316420d6c00c90471d5948de6fd84b907be001c91ac01907f23ab2919c01b003e20fc843c4cf03051a06266818287630ec424180970c0e422c34041578032421c0ab5231876a01c24a0c941027548be46b851b10fd48b67c382cf085e04e2915c4e7031a0dac56e4f8180323e02914ce9703fa3b5a27fc2a909fe07840cb522783aa06d2912c29b0235488e0178182a4431524296521f88ca3b2290ec4631b21486e00491028d5b1ab40c2521985324092777c3651ddd485e9098c2aa42b231c47385d71db630cc0c68dfc8bb3176446e521386c6308a908c04d009e218a3a3c3750329067e24483cb087e067c3a35187801201bc8c38072a41f0d94753520d80a630aa2ecc5d91db52fbe41a84f5104d2ede5db8bef04322f62905c247098216d2904c1d301313df61fc899c80bf039c05f805f1ef9481e00580091fe9481618f86ea97db2fb45d381fd17b1449e2ae84e5224d480e5b4804116b5480623983e0a3ff0bdc2b0900ca3fb118c3ac519989b246628fdc7ff0c0222428fcc42723df0c7417451eb87161d124eec03d071627724cec99d07b9476e7e5815aa3ab0edc1e18ac6a36f004c84b51b5807a001a8d9cf7b0ea946be26e91a788ca39ca8cfc4dd0eb146762098aa4a31f10ac820518d85e62d4a8c5d13121cd46261c489b0a3070d6c4ae517f89ae12ba8bec4130f7145ee1f1895ca2f3104c8904963882a448238ec9630e39277626f89dc8e13005c1b283e30e1145ce1f187448cef1ae43af405580aa19dc328515f800e1c3a8aec55d0b51456e0fe89668f1700e426c878a9e8f13647a3507d82ca41f40ae5153880e432a8a6c391229713744c051499eba19328a1cfbd163144c67b38756a25f00640aa5121a1da0f4a51dcabb147544760088165222728bc0aa50ff889243de12485b30cc7198c3d250f389821802876c0070e6d432e00390caa1d70dac52250dd86b2430e3908650926b16c449a50b59316429e3cb8b18a1470c24003871a945f2aec35b42e3945e0b8a4d9ca2f13652ba65178ae893ff28bc4ff5085945e47ba593ca2f164d41be517911c9ffb28bc7fe4b3b945e2cea7f1ca2f1fc5414651791a6a09728bc8ae501f945e450a805ca2f22b53f76517918c9fb728bc8bf4a89945e2a227e4ca2f22253efe51791489ed728bc7b54f9b945e43da7c8ca2f225d2c0e5178b029f1328bc8424f73945e3dca7b2ca2f1f113d8e5178fbe94b728bc52d44ed945e13b23b4ca2f0ed124b6517892c954b28bc5524adf945e2b7a3adca2f0eb52b5e5178ad68eb328bc3ac469d945e1a724cdca2f13351eae51787aa8d0b28bc3424e73945e3d9227bca2f09ed143e517850e918328bc4604a59945e2962326ca2f0c99192651786488ca328bc3284577945e15da3afca2f0ebd2c665178f9a8eab28bc3aa4b17945e3d8a257ca2f095d1d5e5178756957728bc7ee4007945e001a3dcca2f0f711f0e51787c2948b28bc7c84a3f945e28fa0a2c55d028928965178aba92bb28bc7e4495981d6100406043ff87fe0ba24abc4551449250e1fd80c492830b1c06d8136927f036c09c48078b5218c236dc5ed1f0d1a2e11b81eb04010ce60eb8030828f2014403800c8227077c0ca4101854e019409640ff88ca040205dc6330b49028e07f8a9f01ce)) (q (ReplayFast.packedGroup 6 0x1a8e401801f078a1f722cad09d02b2007c1e287d889330da407282df0d46165445485c10c6a2dec0ac84988b2b09742ca80e50d46095c061836913521efc5f649a9894e0394128825d05be17043048631064a1014820893e8b2b039412b825d01860f8c25383690b5e101c5c084990c3216745ce85cb17ba2e840a783250b2a2f5c4d4879889330da4072825105d60b7c24c89ad112618240da4b9d84ae097406184a701ca12e425a825105ca0b7c2ce85cb0c6a18c425f831b0a9628a421c843320c204bc1ea83c500ea09e473385f90092185c2738b9d03d6234407d87de973b22ec07d87dc9703039435184a706d20b7c0d0815916f616742e58a290c692dee1288499118528a625a854b0a591a8e3518bb2935b230c17282df17b21a8c0f58159042e235c449828b04f204bc830449981ca0da424c88a997da2f6435187bf82ce2e7a351cbbd03fa2e7224cc63901ca0da4128825d046a0bac16f84bf0c1206d424c86a3110622bc40582b7038605640a08bb3177a07ec0bb46a38a36144c264888e8c1312d42a5852889332eac24c8bda8bdf116417445c788b2451224cc1fd17e50da612d825d0ff6050412b883f04a22104072823505ca0bac16f85bd076e211c1b4858b078a0ef41e187d5108a214c0e9863f0932167491e85c7108607ac15882870445171e13d85ef2489126642987d5108e002425a88590a52144c0da883b011601dc85c8c8286d3096c12e85bd076e211c24c8257107e094442080e505d60b7c2e58369036a18d441d88590a3620ec4238009078a0c6c3ea808b00ee28cc64c821919e10da61b484bf0ff6050442084b505ca0b7c286831b0a9614b421c885320c218fc1e2812f0faa09e40e98a8710861b5c77c4369897e211c1d387fb0282210425a82df01b6213491e848f0886125c2c988590c6a14342a5852d10a6418431f83c5077a01d43ea884503a62a1c3c183f10e9e0da404b45bd89320ba224ec219093734f42088d3e8933095c4ab44979a86345c0fe8d62892b211442987d5001212d403888390a0e01442798b5e8917086c10b8bbe85172e045bd816716f905be0ba8d2081cb03942e4914481cb1a8c2de85c70aca12e412d825704a2097411a82df0c12125424b816f01ca20fc4238493091e122c42c884d109e18c451485eb0ba6210c2c38857050e26b430280c7223d03962e4860905d2127424d84950b7a159412b8251046a0b7c07288951136124c24588a9113e18c451485eb0ba6225c45382b1051618143df89cf078a073c3ed40e585be08d412e825104ae096c2b285c70b7a1a8c304816f0b920ba417291ad0932124c072449997b222bc0f588c9213602fa072c5c70d46094412d85bd0c12172417482df046a097412b856502de46b45ec8499092e122c1e2900f039e039434c83ed071e02628d6c01f150a3804249848b078a403e3ee87f50fd607ac51487de9c030f143f14a859c0205940ba8e4882df127424d84950012200c40087fb1016124c245881d102218c451485eb0ba6051c40c81eb05620a1c5ec86051c021efc0b789ce8c130974542924110161f341d686091012095c35185c70b9212e48d6900f0b0d46b612e82572359182612e825b0ff6095c40082511006159430491ad8af2030a304c7cd039e050c11a82e505d6206431d82910906387c3fe8197032a139c02486090f761efc1f689cf012e0adc03a90610ffd387e1ad8009096a062c0a6805109ea01c42848c16950b490435185bd0b8e17242b2825b04ae094412e82e505d6387c420883f108e1f541d68a85032a20e4178884500a2030c2bc8857235a13d460e8c350432313a542c25b1c3e211c92087d5075a172454282f110892a16024825b0faa095c41f82511082050435185c70b921594004823505ca0bac16f835b00e2065c8d685790c1613fc424827b10a6111c23e88430c7e074c54251ad89ce0d6c25a8503249e215a70fd24d24821a8c2e385c90aca002425a825704a208d417282eb05be007c3ee87db0fc6387c02482f10fc201c41d4819709ce46b42bc87f30a06493e14884830786182419e87bb05f21cac1b751ad8fb6050425c85870fca182c27f844708fa09ec3f787df0c7e0744542c2b11509387e3ed84b9032a1f5c0a68e0103d61f7c13d8e1f0fc20ef44eb91ad06f9387e3eb835b203615543f784f31c3e05b46f1524da4821a8c2de85c70b9212e400484b504b6095c128825d05ca0bac16f80c3017e100c2bc833d077a0f0c281819700e2399c58881090bf218c49248bd92496485419f88af113607ac464521590c64854472524b9172227c0f588cca493211c923c845248b0cfc4274bd997b22e82921c26b17a9490635185c70b92095c12e80c30806471291fc2870d152f665d9816717b12b160088ac4a47b2104064884c8d47172412d825d0d4548ee68e8d250822347a84ec7fb02b21ffa7e1c4131e692c867e18528941344c418443538eae3d9c7fe834306110d165048ec71bf60d140048b211d760d4c17483bd078a427475690511fee366c01c81f1186142765908ebb06a60ba41de83b7023e28247638dfb068a411c192832707c63b440c18167108e211419f875a86a737ec1a9801900223ab41958bd286a7114c5048ec7068a4274756904706b612a47b28cb11b363e441a9509d94123b1c6fd834520a2) (q (ReplayFast.packedGroup 6 0x8840ae816706462bea011c04b15e200a457b842d153e101c0a08143019a1a2433480228097050402a838114d200040a1804b15d6008c33884af069e1bea1c0c38100ab012c5758055020f006455f4055a2be19347b383090c9a3d9c02a8a7f00962bac1c58a8d0616101c0148af705ee3dbc25c904280ab012c5758017027e050c943404b80522bdc0a0804b01460cb457d832b1efa157c2ad8b0f0b962b945848acf0b6225ec10c8a9f01ce2582025ca6900522bdc1fc802915ee015420383dd0ac22c4c0838a7f208e0d6c26f84a900962a32083c1410286003c011866b0072193202ad04700522bdc1ad805514fe0ddc4ce8b010ac20c2c589871922fd015609f8143001e00e402a404b93de12e44ce40298282012c54f8029020e2bc406690270e5e1a3c38b90e707a60d2c58c404b80962bac0838af100522b3c52383bd06161c6c32e8991079d19b60a180791ff20c3207fc4df23f900a656780290416028c3378a688053041c5788413153e101c8478a69159e05040a180ff0cda25f4014466f82862afc008907c81ff1a7c56780ff12fa29a207fca69020e2bc40a08143005219a43888309020e2bc42098a9f027e0e2c546812f155a00fc07f410780962bac0a08107153e0c6453481490cde1a3c94241498282050c18b802915f605b4567410780962bac3968107062e036c57d820b014629a45678141028605b45a0907b0051041e2188b0f0e5a012c575814102922ab406c87d305e60034083831307fd052620381488fa7047c9468802829300fc09f846502921e02396c0d701aa1ace57a83cf92da0ba20f6c4df071647f2025cacf03da29a43e98b09157e0504009814302ca008433586b11432062c89781f30c9a00cc383872d07c60be41e78b0f0aae1dc41ad804b14fe01c48ba86b323890f3e0f683ce8fa707b453483eb0e5a2afa3d5ca0100451cb60098141028605945008020879f29a4009814102862afc0b280210ce21b0c946815c83db1f4c54f80a3211e039c0f683e3018607cc55f8019079e44bc0b08a9c879f1adc1c08aba83db1f4c54f80a3211e101c1e7872d1ef62afc3e98a9f0146423c20391f915e207b43a283410f5547e605187d3153e423c3e991f9153d4a3610c8ae4a5170b840c047d38fa62afa942c0cb15ca085c56747d3a50a1f4c5345285803205040a18acf02ca0084337868f25094a26337868f23c11f4e00c8141159e0e04326902725090e0609f8143006600f401f8039151a2ab453f809d024a01b43e987d1070201ba943c36500a94a160659283842e2b924c8c0a314d2082c0ae897d82ca2afa2b5c41112fa0c343a2856b13211bee0a081430026008c37d8308a503004c00c8b9e8d53086c354527f89b249524bdc5b10832086c4bd42fb85f61d6a04fc041013d3fd62b082f71fe949f626984ae8f533ad47588d8f1d721ea4750479d89ba1e744ef49b5871600f44da9046a4f7129c1cf52798e3208ca4efc03d09ba277a4f0c21b13c149de215927587ba2bd4939c45305d149c626d84aea4df0a1c0f589a30dde09c2936c23b01920382091c1cb090e048a935c5eb1f6143061da82e894a70c94174476187d6006452981fd05fe430438586e10ec23d542c8857284071a3c36e8202a3cb11548f24acb85ba0b9c0d9475d89ae2c643d7875c8b9315642e484011595417e0eb905f02fd1a6e2d8869b0ead49a6125822d05ba0822933c4df08d239ca919d23302b52c7610c8b40820f041c58e5265862a0ba2275c4eb1439434e8698024a4c7039411385a8a4c3039c4a0525f81ce497601883c50665435e86b80c291f7059c10c88fb225d24d610c8934a087410c17f525b85ce0bac104405b82ca016a92cc4d924af0d8c7c4525586c612a21e6c389079a3efa929c167225d4946050806ea05f0fe4817524f87f24232926c3fb2119492e84a80c0a4831144060523380ee0092904c2cf02711aae06a813c8247048c02686aaa35b189c272852aa23f415c09d50b981063dfa84ec25902fd048624382970241426e166863095df140c5778506a0c31134174500f950e127c5ab477f8ab61dfa77cc1e5099a27f2733c2430b6d358e2bc85d097e700f43ac4bed8b8a0ba25eec3cb09121d025edc25d08ba03da5ecc2c102792ef606a8138974301044e282a700dd2e7622e825d0b992e060a084490e9d2dee2ce8a5696af0ecc9044b379bde3ad40c68c248cc3198430249ad835232ca4d4c4631ce50e162a2838491fb44c47d740d18442106406848ed8026005c5ab430f861e2c62454c593111103962e380e48b7b16f459b8b8290f7220c479851511f92006476924b146516f6245822117b9165645781591105126684e880281cb03942de440d8a4606d21b4c2191a1d039612b825d01ca16544009233078a1f6a072c25d04ae096c35184991002094444a84a7074e0da407284b505d60b7c1e283c30fb6228c0e7887b036a103429484bf0b96167406d889d01920a2a43dc7db1136002443d808b02b201dc5b3440d85d60b7c83081b500ea143420646a3878a00c22cac36904a2097435185951152170408f81651bd608646fd48a9878a097412883690d46129c072800905ca0b7c2e58a8523aa07ac13d87df003e051a3ffc7ff003e1f623dfce7702ea37922cac25d04b60da417582df036a09443518595023d) (ReplayFast.packedGroup 6 0x1d0420d84830e7a24a43cd920aa38b22e448d91bf8b22469e2608d1d9cf6388c0b2900e90af0e9c2e98855108e214c3ea8441091e050c1de8845021a215c19f85eb109d300603a84a70b9e2bd4820812f234e300424e8840980305bc68e83bd1a7212740938ba1115a10443ee8823009e30028d3c913109a24443f3816f0982464600d900ea2bf0e6400484b501160f1c296510f87320024887421da3720b3c57a84a70012031c09c8f7f073208742e790f10506443e0d780a7011543c682082cf045a0b9c0c090e51f4e22d2873c2171c0a059c78050e5818e342c23f83449e4b3bf42098efe88ff031c23f84190936383c7928167108108761cc80c7027208b428684a70ba612fc2a58a29010206bc14187b30b9a1594256860d02160874402c9110fce2454543882d0ef6422c0c247b38a961344197817e843b410457a80c71a160a14181854b097e03e428684a7001212d42e985cd0aca12b4306810b077a0cbc281806f17b60664156857d0902439430287b30f761bb436b821d11762a1c3ee421d8192085c10e82711009439645f80c91031257e0c2848712bd35460eb81b4821b120c31f84ef021a181a68ecd1d1a22059c6a844cb81ca132c4c850e3876e14b2852cde702ea39ea840c91f11ea0cfc4714b0f961e34ba738c1d90365342e91d8d0b1cd2104c7384d0b882a1064730449b8432088424d449da476127469c428b9aae086469f416f851605bc685507d8496093c689d02905d105be0b2816e9a170a2c685816d1a2541ee4a28b9f02da37ca835c3c309a1410e821816d02ea31da821cc7f02ca325281dc11f155232827fcc11f043234e252fc4b90546297c104440d83860744444840d12213e9e08f84b90416085c11085a91d392fb619782e897d7235c2c688d29657363c2088d90962747a437b4b0f8822105469647cf882a1f3a500c58d0b22230a492c9370b2622f2485c91712160f2c4924085957602124abc217023d21ee21f84770c7e2f7241ac57b12ad1d1e2bd8a008dfb140403581988d1b01dc65645c5a3221bf227ac4f309ea24a22a6c87b04fb09f428d851712550ff61cc82e8857f0a7413c42578906121441a412391ca218c0918826837318fc31e89268223156430585810b8e47d408882a10ab2182c2c0825707fa0784141854d0586138c15f84c9037227f22a6c4e30c1615642a642bf859a0afc2f945538582045c09d45438756150a1fec5590c1616041fe85c50c16138c178850287fb182c1fe860b09c6140c8fa8111054215642c085bb0e8e156430585810b76138c281868d0c16138c281811103220ef41bd454d8be618ac3148553094e15342e7455397da154a584c44f0869044680d84e30c1614141df85590b022fb42ac860b0b02406c2718505077e044417a82f30cc31164199447f882a088445a4111a0361984207860b09c615642f9847f079214141df81110b0111fe80d84e30c1614141df85590b0247d412b847f081e2b8c16182990506152417485bb22d911fe2ac84e308fe101c1ee901b0c1614141df85810cc217cc088c11108dd1f3e20c8eb082230444174845d018119862ac84e32036182c28283bf0b0247d412b82e90b8a16ec330862b0a921f3a330d1c90aa511fe80d84e30c1614141df847f087a0ba223fd01b09c6182c28283bf0ab216042b285d305d2113c25e88ff122a21b414a847f0cc1198e59584490cc52c1600b8a2494bb0e2452e8a74960346fc81d4a1b8b3e286a27bc36b09ed2bee2af83e0959f411c1db83fe957f0d6c01f91a6955b00e41b288c0951b075c16281b4944716e48b8915d0c5208aa4bac125207d1c46305837c841f00440b6841321c60e8c388821d041e19a47cb8749004a28740aa84c503960f641468b2292e74394045497185ee157c3da448192ea25c423f848112e525c64ba8971090e288a4bac47d090612144ba4a7f84ea17ca534c2f501060e7a50ac579080915ee152857a9403255c174499d89fa0de24c8c1e5030125f625a8a150aa125ee0e1801f20d5258631c8fa692b715e4852494582ca059c5e547bf91d21efc5dd48e982ca059c5f5470d9be243c46fc46ad83fa1d543a58570856b18e415a870d0d6913ee27d86148af7095c2bd820882431ab409047d3894e10d23d5d08105f91cb601c8e728df73d9c53a468d86e20ba2344c167221d19be17b87b4881f1564271840e8b97157c93b44a987f20f6a1c0c36311d20d5a0a4c55b1ef9041e1de837c819710a417440a386462f12011c02300962bc40148af7028204fc0a1907915ea028c4d283dd07b62c3c2ad8b090b8e0ba418f845b15f616c44ad89450216020c4a040a3819a2bac0518a69002605040a183e30f55028e01180a3211e2a7c5678107151a2b94011804b15e205040a1821701961a3433d8311070600f403c410780962bc401189cd160a1374941814101961a3c58c40cd80962bc418c8acf0046012c57880cd153e0c5c57d802915ee2c6c5848a6907f200a457b89a515ca24d458740cd94d2008c0258af100522bdc1fc83dd0abe2b94587821b25120522011c04b15e2008c575810714d203343448669029103360258af100522bdc2168a9f080e05040664107804602c457540558ac23df2011c10700962bc40148af7085a2a7c2158b0f080e05040118a69019a1a3c3608acf157e)))) (q (q (ReplayFast.packedGroup 6 0x139c0cb861710ed11e617282eb096a21cc48d9237032d0dbe1ad8009096a062c02880710a0e185c27a8c2a84df0d6c0a18af5074e12e400484b508be122423c83e1094a1cac23f818b00a201c42838b370c2e09bc27a82f906dd11fe23f84e7032e185c255c87309de21da23fcabd067e0edc47942d7821a0b3c8dc82d1043a0b94175850d094e0e9c25a85d30fce1fbc23f87d7032e065427383750a061f842f587eb091211e416b87830a161f64513833f1c010b5e07287f1088206e41d3874f17020b5c3e6824f04b241ac39e87d488ff03943f887ef05ca14341d384b5031611fc3f98617077a141a23fc4f1052a267c3bd908b0c0612842b485670fa21f6c05e87e485a30f1c44d421d87860872137c051242614da10ec565021a039411a82e505d646e42868af5074e12e416885eb0c160f840cb821d0fce1fbc3f887d70882073413784c10faa093412c87dd01b61f34221c0c9093909be32985b6843b043417282eb05a2182c0cb85eb0db603940dc8565046a46e428685d3043a12fc268824d04b2094c30284431222232c43688b504de2272221c4410b6e1e8c3d286d70ada2a1c45d926d1029087608682e505d6065c25c83e101ca46e428682cf15ea174c23f821d0496095412980db0d463dfc03a82ac843b174c28682e505d6065c23f814301ca06e411a84430c0a1104255821d1176234443988a30b220a1c15881cb2309087623f823501ca181422081430372074c37185910b661e8c3d386d7157a1bcc42e821d112d1bce0e981430de6218414382b1139d1bce13784f30ddf0ef446346e39172210412c893f01f20edc1de87850c8b0cfc4564605837222f449388d310ea09bc45244ab895622ec4688873114607ac2c8814d1c09110e17282eb032e093412786a30886214c43988a3102a053400f8b9e8887093417282eb032e039411a850d0c0a12ac45288d310ea0a1c0a684428957110426084ab0b6d110e126824f01ca08d428684430c0b213c1db8847077a0cfc42244438c0a205c221801f13f5181622084c11cce12ae3228a8688ff050c07281b9074e244c48888cb10da074c144847f113a09bc45a824d049e2134351880f0982053400f8ba684df0a240e98143056207ac4d186ef04dd11fe0728913046a092c12988b5109a0ac42608fec85a3043407284b9040a160a156c0db02de215442087fb0b22032469c416f9a1605bc23f90e7117a469c45d418581b61f9c3ee87d50f9a03240b7410da37214341678af5097200242e9822d021a12fc2a5889b05a215941568a37127e0e6488782830f660a1430683bd099e081c3bf858708de02e4255806f100a290c3a081850fc212b63f1833f0fd506162568a870ef6422c301818509de209a256c8e110a621cc70f88a285ab1f4409087f2855b0ef48dc810d05a20b3c2a5889b001212d415682d505061834153850300de066216ac1d505a90ab607c91b9021a0b44167854b1136174c83482ad0216042425691b90a9612d428382d10aca0b3c44d822d074e06fc8878f7f01b602dc19280b904e2050c10a819f00a2485a138c7dd0fb61f7c1438270833f067c4364215915a238446382151131067e439886f10c621ac31f8479033d0ab68dc810d05a21594167882f055912062a584d103ae0b561db8a2885a3152c25384b50b9a13443d983b703ae14b2156c00900e6152c25a8507208203e444d84bf0a1a2bd41d385d3100a1d0415682d1104e1f4440f8bef0dc50b46090818524221eec51887ee855b03e425385d3037e0b4416a828306061ecc15688250b9a15f424086f30c09226e25a83bb081a0204296482f80121b6c2f5811a8e8312d428389290fe623943a088768dc72cdc02885368d17208c4af88be84e30ac434581eb0dc61bb4138482591aa231c41289a110c11e1645788f31192226c10ac63f03b30ac4937410d87860b3c116810d1efe036c51b904101f2129c2e791b915ea0e9c0dc81d9042a249c2208785144e3d3c4798873091e0ef4470833f0cb2246c085882e8f0b12d48714215881a129c2e784b5042a1e14871485783ba06023c2cf4f077a21d43f884b511c641a4283874180a213cc59b8537989e1044621440d896a0eec738852c842b08b410a84c1081a164425a83b7077a14b40d98f4f03ae20e483485070faa211402884f3189d10369118840842b08b428684b5042a1f74543877d207a438c22081b315963d3c0eb885f1082091c90585b70aca082444a814d1c32104470842158b223b420ecc1b91efe036c45a891303b22134073818283b308f4488850d074e12d426081d10a6e438c3bd908b0f0a28dc16781b31e9e076443687e7042a232c10ec2b1169508562e985ed0212245441684f10941043625385cf043a0b3c11691b90a1a0e9c03a8399221e0604141828522be1ba40408c01021a22d4489884d12221f9c11e840d0982469c0a18214821b06e442b810d117a249c3f889990e8108567f6900f042a2a124ccc14303a208e41d383bd11c61e6c32d821f023d1e6e1f686d7012e0dac55e47419a3a047c0a181d10472059c0b68e0516ae084c591410d874e1cf408688af237e23ca39ec2470fba1fbc2c884c103a22d1473d89991e0104361de810d115a46fc470410d8286123c22083a70ba60cfc8e285eb08de0f2439e85911176043445f473d8882) (ReplayFast.packedGroup 6 0x14a426884b90b4a130425284f5103a013c1d8880a89eb007c5e544a58fea1f9c700858d0763144c7a041e3896a14a42688937124e1fc440b885511ea007c28986aa809f203c40e858d102d00be00482cf009e162c31383c3005e167c1d881e3241228dc5de80c70ca613d41c183c5011606d491382e7094a04b2331c2490cc51aae5d588e91775194e54683c504ad13d600486530ada02242414257801215b20f1c04f005e189c16781e3025e08ac27a8653076e095a329c08d0776380227ac383078a095a0f1c3b108f60aac08583c3009e00bc2cf86270b160b3c57a83a7036e3dfc35583a5018e0dbc14181e303be1bf40ee8483248e194c27a82450892198c07084c10d321fbc44783ed12f5120e47a880b11e6211c12384c10cc5078e1d8847b05560b3c0278f7f06de0a0c01786ab0212042c820859f0786189c2c584a7096a120c2838ae306e2078a241caf5074a06dc30b8565077a120c379c601097e060c00d86050dc7202c329c811067e2022302c64b210113d627a88e28c03031c30288e30c022022302c60510160cfc40846058c0223d427ac33f123d0ec6027802f0b3e0f0c3138af5001212d42e983c509ea0ec41de906b065e093454683b720e2022c2838a3708f214de0048604876313d41e283c3009e189c1678009096a14dc1d8922703320dc428185eb0bda0edc08d808b146d0ec629b84f5078a00bc1e1804f15ea0ef41d846058bd617b408d43b18c4e0b3c00484b50ba6141c1db832704ae0ec40da808b146e0c0c08d85eb08f10ec60c184b50a0e411c2e982e70762100c30b4569803e038a250c85309e620e21d8c4b50a0e128425584ef0762142c3ea453789ea0f14027802f0786189c1678af5094e00241db83bd066e095c11580d50d462a340c0808b03ba28dc82081e3017e12d428381f301820f8c2bf84a1095613bc6228c1d182e3f7c61c44ef814e13bc40f44f5878a00241de806e857f15a409041e3880a435a017c2bf0bd600bc25c83e1009e16a42bd819f833e0312053c0a7009a13d2053c7d100a2209a017c2bf0bd612e402785a90af617b407283c30c4e0b3c57a85d305560a0c0df80a7146e0e9407c8801005e077c2e88a330dfa078c29b86038fba07ac3ef453782860cfc10a41e3867e2262017caf5009e189c1e182bf097216a405383a5059e06dc07282ab050614dc0f1802e8ba31f8c0a187848b6f0e9447988bb11a2228c0f58a328a6f039416782ab0506120e1e281e8814f12e402785a9057e17ac1f080e5033e189c29b812f0af6129c06180f7014e1594241419f81ca129c6b183251429029e25c804f0b52039416782bf05560a0c05386270a6e03e4092812f037e129c07b80b9033e120e19785d0833f174c25c804f0b520afc2bd85ed04e217ac1e18627022206640a18af5074e0edc1de83270f0a067c10a8b3700a2484c2414537897216a407282cf05560a0c0538009025a14dc913856d876e022a29bc0a7001212961de8070857f12e416784b5094a11ec49f8537057e17e229bc4bb0172418a23dc4b9096a042c23d44f589de1f82255c4f50955142e60e8c1702ca2d7a277d21100a61f5a017c0e50012133c8438181005e075c06d810c894b013c1e1862715ea002425a85d3078a0edc1de850300de11e62508479076312d428181990762207c4148b3709ea014424143b1896a140c0cc9211076221dc47b8b3709ea120a1d8c4b50a0606641d88075036e28dc07c89a110ce01dc42d44a1896a140c004806f03321f8447088d911ca209c56e84f124222cdc241c38918950ec60cc9211052e0ec443984ef18550ec60e584f5076111e60cc87ef0fe61f443eb84ef2419048e09187e086df12e493142d783b606d212bc2cf00120bac11381b5021b022c7bf404f87860b3c8dc810d05d612d402780750941013e08680e5009e249c16b82e505d646e4286825710ea065c0ca84e704df01247a94257821a0394027892705ae46e4286821d077a238a10ec05109e63d4a027c2d70286043407281b9059e46e416882e505d6129c1d3800904de1e0c36b83f106de0d6c2858075073214dc027844120822b4c59e85eb032e01c409682570949013e08682d704de1e0c1f8836f0a1601d429b91b922be0e641ad86d701ca06e416782d1043a0b941758af5074e00240278483009201c41ec818b11e60cfc23c448386b6050c25a8aef032a185c3a08483094b1294247886711e601441ec453785ca0bac48883d9009201440ca886c809f110422484451222203c47f83d90092013c02880b9032a207a285c2cf2372043417584b5094306cc871447f81d248d406d436f84de0b5c08691b905ca0bac28684b506de0ef443188e1032e0654273850300921b6c2f58f5300ea1e8451b436f8ef6422c16791b905a2087408682e50ba60ef41b7447b821217e21b7c18b001212d447080710a0e185c47284f1052a1284303882708f62c4446e426f85ae0b3c8dc82d1043a043417282eb0a1a09bc4888abd09ce065c30b83bd10da13d446d426f85ae0b3c8dc82d1043a043417282eb0a1a129c220826f06de11fc0cb819509ce0dd455e88e088ff0ef4431436f85ca14341d3836f157a267c2738617077a23921b7c3bd11c109be16b810d01ca06e416791b905a2087417282eb0a1a09bc1b7835b05ca0bac23c8abd09de)) (q (ReplayFast.packedGroup 6 0x4cc242848724b600bc174845b017d121e25c84b506060a0c30785f2890b061425d84b901ea04cc05a812f045616a4188904101f200bc17485d300a60de41be809f243605fc19490e50c01014e18884b90b52342c12b843d001201cc243861d014e020424288751062014c4714485801201cc1888d0b0c3a10f431e823d09fa219c40f885b10c621e4249813f056e146c1d4848520cd13f618884fd08b6110c3fb44fd827e0a4c02988d91102239c24982b70a3607044b04487917a22bc461882310be22b416dc63d09260ea432c4185897203d409980b5025e08ac2d48311208203e40178009096a174c31a818508f60fa4141828509fa0a8416d852d0a0a0204036837d014e121c68586450ace22f2322c49b0c3b301410b8c36890f20b448a886d1342236a16dc4fd01ea04cc05a84b9025e08ac2d4863507d20a0c15082850606061423d8311208203e437485c90c7a187445a882d122a232c444886d047a04fc24382b103820b6a30ed041062203d40978133016a08ac25c85a90c6a0fa427e8283054217240c2828508f603e401785d31a16180487885450ace1644302c2171e49159e41188bf10be1a2c4d08567115a3ddc4584601897216a41888b0f1a71172625c85a9122622f42a8cd0b09363e9c69c44fd81ea04cc25c80b5025e08ac2d48635030a11ec01782e909fa115c06244fd81ea04cc25c80b5025e08ac2d48635030a1aaa1f4c009096a06bc7cc4185896a14dc15582830c2e06bc91040f5805e0ba407a8f7f01d603d47bf82cf005e02d406d822d0c4e06141f48551097e13f22cac931024220c22a8c02f05d215442b6c401022113f607a8f7f01b602d4167822d0b3e00bc313818507d2159417484b908a604442c089bf24d60ca44ce860087d30ab4174432b8352047a0c2c0b5005e0ba40c282ad88a6435a0c2c0f51efe036c05a82cf045a167c2c58311005e12e42b283e90b0249ac2f687a10e22411c379860109a20cdc00d8605102e1fec260881482df11dc5ee40f5805e0ba425d80f51f62117422a80c081eb12ec01782e9016a12e425a828f12d204f45ec82dd0be6116c06082bd0afe082205ac0b5005e03d417440b5816a0b7c49f824b0b9102d601792730b92092c06d84b901ca16a432290410ada0bac16f802f018212ec085847b024a18d47bf82e90a1a3d8403a89cd055a0dec823832b09fa02d40b78185101e1874488801f201d0dee25c85a9055a036c7bf833706f600c404090b90b291cf64068849003e1f92395c16903291aae23d80be8ca7182c2c1464584a617260178d128b2b165440784991a1516561888595121a23ac19f88da8b2b342c2ca84430c8a22e2156c0db055915b62b682e5005e12e425a85c90c2e11ec82982e90bf21276480846e855b1fec420884d247a12720b7c0db1efe01d44e6850d097216a426882ad217200c40b78184855b01d44e6850d097216a426884b50a5a020401882ad0309187648984c11221172601785c905d113c640a87fd09e220622f8c4a11089163e12580be809b0024036885d104220fc45188a70fb60134278850a8adb00bc280d04505d100be1e1802e822f12e425a85f30582045a017c3c5005d0af625d80be809f1efc3558de502da3882017c02f009e14d407284a709720af425f85cf0b5a0b1c28083b7022d140601784a7009e039415e84bf0972173c2d682c7045603542bd8d630185045e25c8009096a17cc2f881170aa6414c04582e7036913d625a857923ee12e425a85010be617c4160811714850af61de82bc89df12e425a89d103ba17cc1548282894b0b748a842bd805e013c29a80e5094e12e415e85ad0b9a15e42b681990b1a029c6168af50332029c2528b3709de0edc2a644ef836e13d403a83890fc623cc46c84f301f5129625c85ad10f221b4439885f0b263144252851309ea219a053c0a709de218a2c6c4b9096a12ec096860d053a17ca2b6c00900e201bc15384bb032e0b840ea856d02750af61db82bc8af312d48e842bd805e013c29a82c7057a489c072822b01aa002425a808b027612ec03781990a0615ec05f44bb897212d408581090bf50af602780e5058e08ac0178535097612e400484b50a0e0edc2c6808b025e06d417382bd0be617ec30b857920c5163625a8009076e141c038802f0a6a06dc2a6858d065e3ce4710922b188d1636163813b005e013c29a81b701ca08ac06a84b9096a421c0f48283060617cc2bd82ab017d14d625a8534809f00bc25a804f0a6b0edc294404f805e12e42d2804f0762095c00484b5078a3b7c1db854d059606d40db922703c60b9c17584d1077a01c4283858d064e14d47118c4924563cea29ac4b50a0e00240388ed90a6a1fbc470887300a2484a2c6c02f15ea12e425a9003066e04bc7be8279226d13d604481b6894b21e4439851510b50ec6163908884af0ec44928912809f0f1425c802f0b4a12d4027873101b6129419783b70a52078c12b813d05be4a2a252c4b5076e14a40f18257027a0b7c81c43b19402245c2c788b483c70b2c6a8404f897200bc2d28af5074e12d42e986a3076e0ef429481e3009e21643ea8853109a211c422849103a61634289861d1e5e1f241c5879a809f00bc35183b703c6134425c85a5009e24ac48887ef102a163400f84f5175a059c5df404f805e1a8c1db81e3096a) (q (ReplayFast.packedGroup 6 0x4bc090801b153a0c9c197831d04a60bb40c0850700e2496c0eb8565249a14b4219858b06f6048c32587fd101201443e64123896a14b4091889086f71c8c6158c23184a49545fd4121805e113417483bd0786002425a812124b60dec2818507054a07c40ca437b805e113417483c305de12d4026812f0262048492d81b30a5a0ef42e980971ed211ec4b58635086211e2090c04d026207cc01780d7018e113417483bd0786159410282070af2493414180970332048453d83130636060c16a841b086e0dec3f887d521e61fba21bc875107243cc439441b91c62384879884486f7060c0cc82bf094201446278c39182e307461a88fb18890b560cc87fd0ff6202415f87cc82430664026812f005e035c06382ef089a0ba41de83c304f212e42c591d50b4e06dc0f48183097e47ec090810b0246198c3714123833223d443a892711c61fc402885171859048607c85d3014e14dc2ca86630241025e0929186809b00bc22682e9077a0f0c1d382ef04f212e400484b50ba6013417081bf05ce0bac09c813d01f201d41f4808b027e078c28381230412159492687d3125e0c4c18e858b01ee067c2d3837b021617ac05382d50242165404b868314cd0dee00480712492106c1bd82bf09590dee43a87fd06f61f5a20dc8e310121f841bdc01f0c95067e2be857b08f60302091c009005e013417782e1027a0fa404581e302720bac091819f060612ec80243038b3a18d20cfc02f089a0ba454e832f063a241c926843482470024017844d05d20ef402682ef05c204f409f8071078612d428383e90116078c09c82e7074e41ac0cf801b153a0c7421a908d07f602e430b80a7024612ac6018c4d188a305c60e8fa31869067e017844d05d20f0c0dc8009077a013417782e1027a04fc03884b50a0e0fa404581e3027203e417582e7037e09e42e980f701ea067c10a9005021611ec9248617018615941388403057e217443081d910bd0afe02892130a15067e02682eb05c204e40849004809b00bc22682e9077a0f0c1d382ef080e12e400484b50ba6067c21c8437063a0c6c0c1837b011625cc165829d01f211ac294841b0db609d408483030a0601bc0728197014e110c2c1804d057e12ac6018c4f189a142c6228fc118390afe4718827057e2392221c0a7001201bc25a850303060954924850b09e212ac091801f0fc1048640c81210fed106e0178437211a11ac0c182790972002425a85f90236256c16d8283017202f412f437b897212d409b8f7f17b240aa0cfc02f089a0ba417782790972002425a91d5053a022c09b8f7f17b212ec4b585a70bf615ec235819e853b0b2c0da4279805e2c3406c82310b4612ec163822b049e163a029c4b5241242fc09c402f805e0ba4221841b08a6014a05ac279053a0a6405f4053859e014c25c80b5005e0ba41bd8909090a16a45de858b018e10f486b85650b0217ac87b83ef923e241423b891309120f2c1f7441b859e014c25c80b5005e0ba41bd8909090a16a45de858b018e10f4407845321ae20342b285810bd6204424483cb08ee0fbe20d83ef20621cfa242c2cf08ba167c49f4443816a00bc174837b121212e42d68fb101aa1154243437b80a6482425c84b5226617ec017849d05d10616457887d0a36230a029c02f05d2121425d82cf09de04bc029863508b2110a029c48508f600bc1748835090a12ec05a84ef025e27340c2847b0216014c820802f06f6182c092819886f713fc16782a705060774268822b0dfa0ba430b8193159e116c1bd44ef890a12ec1678053005e0ba405a8f7f24f60e84359862704591216242802f05d213bc05a81850802404c05f44ef818212160178f32830b061401782e908a6285a221c0b509723ec4314822b0b51061601782e908b612ec16780b500a600bc0c28f7f01b608b431383a0830b00bc174845308b212ec16780b505b60a0c0df81090216014c82080f90972174c0978083011208ac2d48635139a14842e481b901ea110c0c2880e88870924242844310da232c14482b11625121645a885f115621f445d88b90fba22c414482b3091211dc1d985f6830b12e42d48551100503d60a181410f99014e01782e9016a03d4099805308ba11540c2848505060fa431a84878b76435a242c02f05d2014c22a845d01820b6e155847a830b00bc174805308aa117425d80c0827f00240ef81d50115014e07a8133016a04bc115904101f200bc174843d0ba604fc0c284850976121c141809f12d61c440298913105a245c475886d05b6236a243c4b9096a183453f4485827e12e407a8133016a04bc11585a9005e0ba431a83e9050618342298580830b04fc25c80f5026602d4097822b0b52061431a83e905060aa41508582830b04fc25c80f5026602d4097822b0b5201d41889041001212d412b84ef090e06e429484d109ea489c0cc808b0a9a012404e8e851e5e357c7158b511e6a3d041078bf4827f12e407a8133016a04bc11585a90622410425a818504ae04fc8098485090e14a4913854d1e5e3f0c6af4487897212d427f81e1060617ca242c4b90b52095c45a889d1f4e125a09fc0f5026602d4097822b030a095c25d802f05d210f42e98485122622d4416891711d621b431e823d027e0ae424982930c421f1c3e5903d139e16d40df81cd097e121c4be8910890b03d40c284bb016a) (ReplayFast.packedGroup 6 0x22a3fbc02f1fe91fce0cb90bd03311f961de92648fa7186c58047c98f923a423e8c3bd06651f2689e8d8e8f7f107c3d247bb8652294a08ec11d01891ece017905c8f4f00bc8ff47a586260ba2213c42705d10fde1fb81108f3b1384381854515dd1e1626c892c8c431c9c310477b9efe0dea3a9c55f1ef918a6008862884070f8c101474f994e2c0c6c84741831a309a39fc631036614c239eceaf0e2340746c646fd8dfa00540078ba28dfb30540088b5c8de705b426246e982ca44ba13ccbfb04f231e2371c09d17411b6e8ba910923ad1afe0eb81808d6710443b944438e923e5c0ba8443154d1aae26f875e8d331964361468b89be3fda331d1411315196601e8aba8c8f00f41c590a28c77114c202460789b23e041b18a068ae70e2c4ca456f87f226d21aec1a9227e1afc4c742d3805e2d4a148c63b06ba29e437f903d21160a442da82d30486181c2ba42918ae615bc14886068c7718ec31e856e8c8b00647fe463580322aea314ca2f1431188638786c68c3b035c09c4617907a20ec006460f85ea4192306c24d20a9180e22684348c030b8409c45f989c2191a2fbc5b1214e165a2f6d16b1ad117ae8da900a8a73131c262863d0b6614e449c4595843216522e8cea909ba2cea2e7c4ff14de1ada2e4c4d91675147e105851e8b47059c2cacb3f149d163e10c85368b1b13643af458780222f122c1c463057d15ee5668ca28af316e489d84888acf07f427f4551805e0bd42ac87b48a8710c493045378022444228dc0870275145e6048c2104d630ca279c4f3169d13fe0ba84fd8022055227ac3eb23d505be21f816e89e300fc8d7413f874a04fa277c22121cd12ee26e8a5c870313641c044a5807e499a250c3910f39127626f89a88873138c21c449989be280a240c4810f650a5e14b895e8913155c8b84487858e2ef223dc01911d911e622982f088ef00a457b404b80962bc2011c023153d111e0668aea87af00641eb44438022406221cc55922d910de2dc85570b020a948ba4425833207745da402d878a00b48e5441b8826296a206cda5042e36121f6ca751b2d0dee2d68b090b4d0c0e0c68a1885b708ec12488bc85ab0e2c46c42c187162cda15fd14307a50af61958df684f306346554271878614b212fc3df125d0856052840c83b30ee429841d182ca047a0cfc1d702fe0b7c0da4191831a3b5209fca332076220a091c44b248104863ed8e010c0628ca08bc42505d1044e1e082e8809b0664026850281f7126408f404d8552044a017c02f089a2a5402640b5982e30d40fe8c4c812f1f6c07d88a2812b1fec87f8854809b025c0178095009a035c05f4097824202d425c84b5012e04b48498a8a812f00bc02680d7012a02d40618121089a0ba41e1809701ea031c25a82ef077a09e42e980f9026204bc16d84bb021211ec09181990c2e15940c4840304e2045c563852d086606cc0eb831d037e492416a8215057e10da08bc0f50c6a06dc08b4123837203d425a85d30a0e06540df8122824302d404a802f009a035c05f810b132e425205ac095005e013406b84b50012113417483bd097201bc03882a7016a12ec82980c3132e17ea05ac009005e113417483bd00e202d40c883c3096a140c273806f054e012404b8095009a035c17782790ba60b3c2f685eb0506097c090813b00ea022c0f1850d027e067c7a988f3067e23820cfc7e3067e1f8209fc7eb1ea6246a091c2150ba20cfc45c889f03b22332090c2cf01ae03d425a80f9025e3d3c2968635022f10c440085b701be085419f85d081bf071c0e987d8816b0024017844d05d20ef4038806f054e0bbc2528197027e049409d4097809a12d4004802f05de113417483bd0786025c0378071054e02d42528197027e075409d852d060612ea05ac0e5005e12e425a85790326295c5bd82c1026210bc89b409781ca0254017804d01ae12d400482ef089a0ba41de83c3012e140c2bc850715de183c5bd819501160b8415e813a812f0254017804d01ae12d4177844d05d20f0c04b82e7016a14a408b86170b1a02fa05ac09705c2039401784b505de113417483c30b3a2dec18185cf0a5a443c18d9091249a29ea04bc0e5012a00bc22682e90972025c2ce82cf16f6173c141831b0c1a29ec1fd8586812f0664017844d05d20ef41e182ef096a14a414e81170a9a30b405384bb055604b204ac009005e113417483bd05de02541e184b50af6140c04b8071009a035c05a857b01ca00bc4b5819f16f5025e252819921b204fc04b813a812b00bc02680d7018e113417483bd07860e9c1778279001212d4090812309ce140c2bc8507054a496c8098753032a0b7c11a8a9d20d60124037813b017a01d4045829d0a1a2b1c1bd81d101be1a641f680950fe21f743ea87ef09822eda0e8c1d10e790dee40b87fb102a1f3426080fa83a3111c07086990dae07443ea8abd10a5074600f87f10fde1f8c0e884c10a85048e090802f089a0ba41de82ef0012048c03884a521b204fc09d4123824200bc02680d7096a0bbc22682e9078602d60918529059e00bc25c84b5249602d44cb90111ed217e2091c02f009a035c25a800905de12e4091808b026a0a7492d924b016a265c7f44123805e013406b82ef027628dc16e82df022e0824096857f01810486017804d01ae12d400482ef089a0ba41de83c30262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c2388874839f038c0f28383039e045c03a802f0566071c11a850d07361f24238823b035620a436a86d107e21de404187eb07662a1c55e809907b20634275423581c6079421381cf005e12e441885150a2208d423883b70b8e0ba489c84530c5e242a11dc0e3104200bc2f64235880e038c21384af0e6a20a41e941e58706073c0718117005e12e411a87c9104e48041ef840708960c341748f67073248b441881e50a221d5a0f2c30d0e32073c2878892839f038c01781e5039e08d43e48383026a223c08b84b9104e48041ef840708960c341748f67073248b4418892b0a321d5a11ac117005e12e41cb841f2401073e09a802f039d079609a80e3096a14b4479883110e609f20e7c4711052246a09ac11701c608d441a8009057204d404581e70972079416b802f096a08ec29888071f0e089c14184870622073c174845307560cdc7c2924a866f079c2aa898924720cda1d5c453086e435a11dc0e305ae045c11a8835039e0ba40f284b910e608ea16bc117039e418215cc0e3046a20d408b81cf05d2079401781351692113425c823b8b4a03ac06d828f0473114c23f4235822e073c17480e3005e031c3008239070608d43e4839b063e27f211cc11f1042085c06380e300a6482409c8831058e061211ac0e3005e12e411a8407082648042134235823e208410b869283f7085c19541e5822e17bc0e7c00907720f1a0a3d2431711038e08b802f09720b5c0f28235039e18b4071915f05d248242148485100d038e410802f050208d445582d7022e06bc0f281cf0c5a12e4071880701ca0a0c14281470a46234431f83b101021f7c0a180750a1a07ec42182390cb6084c08f41fb830205fc25f9190828f00bc140811701021f7c0f282d7039e12e411a862d01c6201c24282e90762149c464852311a20eac28680750f361bba071c02f050208d445581e5039e1674469823d05ae149c464852311a20eac0d0862d0b16045c03a88210012482491683b10102187406384710fbe03d40a380e3119a047c2248ddd042620b449d41cf805e0a0411a88ab03ca162c16b850d022e12e400484b511ae16b42d3863903f60ae4072887f035e06c414182850102187404487df028e232429486250996210c07a823b0f96073c4e74235805e0a0411a88d3161a0eb211ac1e5005e0a042cf823511ad0eb61d681e505ae00bc14084b90b5e169424691650a4221fc0e388d0891b21bc017828103ca0b5c25c85af0b4a0eb411383b1037e12d443f852d0386210c266818087630b5c08b802f0502148c04088d103a61f7a1d6c1e50b160b5c286802f050200241d688d70b3e234c2439209028e089c1d885270a46232446883ab0cca12fc26086bf10850ec616b8117005e0a048af82e9132620ba1d6c1e50972186411a8b0d0b4908d616b8619046a0ba41e18534846b039441281e483f718640f282d7022e12d40d0915f0a620ba441e81e509720bbc2d241e585ae045c410802f050212e425a8f8711ae0eb443f915f0a620aec1748083087a209c3ef88cd028607140f288ab161a0a3c4659201046a03941258ddd11a62fac416889683cb00bc1408f8711ae0b5c25a83ad0a62045c41388cd091a21fc04187df038a050c8af82e9087a0aec29586390a1a208408f8219041a05647f888430f8e1f2c26581e5207a273c46985b50b6612fc0fd818104a6225a1d6c2cb075a031c09c43ad805e0a0408b8089119202043ef83ad00ea002443b83b1051e1cc40a380e51086234c0e7856890ef045c0448081001225cc1e7802f1f0e045c04482d7096a0f0c2944873805e0b3c319482d8c7a07f40fc918485af00bc14082d70972209c900882c90df08c425c9209058e1694072822a907b039441242d7889a0ba41e2802f05020bbc464883d10fe42dc46b811700ea00244b987df026a078c06b82d7153a210c0a388d1003e144c80784bf009d20f6586802f050222ac08b8821107a04d4319844d05d221bc2398219119a0d142178828907b00bc14088ab1042255c41e486f805e0a0446b81a108e623345fb922f0a2a23241dc88d0907b101c410802f1a6a33f469d8ff9107a10ac56d8d2c907b00bc69d8cfd050234bc23384711199109e410802f23423642195cfcb02b9045e437832b10e6047c08b8941084e0e7a08bc32b05de00bc1958873146e20f44108217104e12e49008829117208c425c839f022e171c2d2483d904e00bc1408835107a233243ac829111921ce1db832a90df0cac435c3b71e65219e25a8270865700bc14084b5146e219c298832b119248bc41388cd1dc211a46cb4867896a06dc42dc2cb16410cae51b84b5065614c4418432b904200bc08f832b04d632cc4d6885a865731bc195885b8722220a42acc59071634b241ec02f19fa11a469d4835904200bc67e826b1a7520c6410802f1b2e09ac770482f88ea20b64668829805e20a490e8d9c905311a4017921e904b11542dd845d21ad208641084df104a20a46c590511d2520a6412882109be209c6f584b907be0f8c0314827805e11ca412ce8f016220844128827178600bc23a87bb10510ca619482e89053060c542884e904f118c2348da2904b12e47be4823896a14c409f4821805e3a7a40fc3e31ec5207616381150275206674b91971b29205e2d291350b5920162fe8502900309ac0f743c7878e) (ReplayFast.packedGroup 6 0x32647328e870ae639ba05bc0b30106014c01784b9096a162c2d6863305a214b482f8f4f12ea0ef42838615026a32ac25a850700a625d405b80a7185502de25a85070106014c4ba831101660e9c05b80b90216411c0b7850b00a206fc59b920f05a908e604180d700a604c406a812f016600bc25c84b5036608e42d682710c6508e6029812f01aa035c073909d026206cc0178f870472047c0c2c18504763b7c12f8aa9057a08645e781651081097e44988a910f908ee04180b3078615320c2c083062208ec0c28823043232c211dcb7519e2320c65f81650432210211cc08300a600bc25a81310e7d08d6041802f096a3e1c29440b39e6602ca08bc29d012b00bc04a40b385d2116405940fb89be118c39640d9a09e00c2059c0530a02042c28080b3005e12e406c8f87059e0ba407d813d085229cc1b782ac81f700bc06c82e91f0e12e407d844d0b5103ee0298501024e020c01780d9059e18cc1f4828305d2092c81440d98972045c11a80fb0b4a169c06c82e90496278a11ac053022e04bc17483cf01b2274c11c40fb81f61404059808304620ba411d83111202095c11a8231005e34e416b88bf1156230c2eb8ee6847712e4225825e822f140405982df14be344a07dc05302121402059c02f0e8e02cc07d82e90c62045c11d80bf0946030211dc4b908a216a412780d50455045e1748747005e12e41558613022e115c05b8584822f0ba401782ab0c2610043a380b301f60ba401786310556184c32f843d0c6612e42c2844d0b16020c02984b9096a16a4125822b0506031c09785490a5a39c408b40fba0c212e43a380fb0b4e095c1a242358476245a07dc0b30e8e036493980fa81b312e4116822b01b2169207dc02f09720b9412585850c2502ce79982e100a604cc17480b308a608d486f912281670b3c165805305d20b1c3a3813102663ccc17082df016611340bf84b90b4e020c1888257132603ec69c923d17a6007c6fd87e702ca342a13ec44f0b76248a123cbb91752059c5f440838b8e020a0e7c49f013506fe42f886110c607ac77740518fb62174028889882df213c42487d510a621340a1887a812b0b84173827a81070edc17482ef0106031c029802f097210f422d845312da04bc0988095049a46ec016858b0b4a2d2408bc1b901ea014c06090d7021615940b790f7101e2054408880d022e1f320b7c1b912262414493891f0fe2045e1d9816e812b020c02982ef08b604c44b68453087a031c01784b9022e092c116858b0b4a44e45a4850d21aa0a0c10481bf01821594539810b012a197c27383ef048e16cc87b87a3102a1b5c260853c822f116c8144083810608c425c82ef0b8e1694164822b076e41f2064d07b023d020e17784b90106171c2d4408385de00bc041914508b23e1c12b40838106073c177827d228a264c06482d7240a0c8427790a5022d03266928d170192059c1988d5884fb073c1db802f10d60ba4229899311623e1c461827d11560ae423688b88573176c1e58f3684fb014c08480c08193349468b81651705020e1db82e905de0324420827d0572095c69c88c3039e22f4220845b132608d4401814105b604f403a808301121f7443e81c505760cdc00d83310642342c8168f25105a22547aa82530db226447ae88bb137a18da19bc1c503061a0425f88bb0a2a0ecc33242b9876e00bc83a82350c6103260e783b705de00bc7c382e9057234e44c9845b01921fec16b92050642060a16bc6051a150ae612b859304fa216211ac2df05c208d20e7c2ef005e12e40e789170b8e16a47c3423582fe0cc40c041cf85de18640e785c704ad073e1778235109a073c25c86190b5a08ec4868053005e002408d9219204a227414d829f10da24540a685d51c5d08d60e784b905de18642d6823504fa095c11d427d81ca27aa11dc90d097218642d688b5005e08ec46585db1e1a3a3410b8d66847704240294235876e014c01780090236409407182e702fe060419882e8839f0edc174845b08a603040858052828f30ac09ac4b50a0e12ac4e441178b7a2ecc2de848b16f9038e01782df05ca09ea029c135022e022411d8053039e047c0b381350342046436086dd01c6211c08b8235036200bc0a3884508e649120a3c821077a11e4174845b089a24fc55580c281c7014c09a8117046a06c40d78181049a096449f80e305d204d408b8235035e014c0c0825904a6278a071c135022e08d40d7805303020964126818302c206c40d0811f01c600bc18e87c902b624fc54d86c280a704d408b8235036206bc0d0811f01c600bc0a3816104fa0ba4304831b0c621f240ad86c30e320ae4072859f0b3a05fc02980e7127d0ae601784b9090209345a6880684fb051c09a8117046a06c401784b9096a11642668331089a14a43068806828f08d409a80e3005e12e40a380e509a241ac7b0852305d20c7c4c9844d0b4a1f24213919911fa0d120a3c135022e08d40d881af01c600bc00484b505060204029827d05d2152c1de90bd15de066440c81470be109f609a84b908b225b422684d1051e148c2d24235826a08d40ed829c846b21cc0718831026a078c0f28147823e038c410802f0476059c0b281cf09a21164174832f028d079642988590a26211a0e7c0e3104200bc6c9826b1da504d607184b5026a073c296883110e615320e7c02f03ca)) (q (ReplayFast.packedGroup 6 0x4260b280f78432024207ac165012103961f1811081c729ec84740df86ee291a06bc009236103263af875500c61ae43a483e3232644ba05cc75f00c61ae41f1912f03e645d205bc00905e6039c0068403208e27c4017c0c3054600ba05ac9e51f5d02ce1c981a923b502b633b8302814f282c39740a581ce28d204dc979149a405a04cc1f307c645d203fc0090ea1016600480e7001a423c163803124d208b403f80bf05d601648914097a02e2b848974095861626bc3744087a2923ed2041c55b24e901de2169274803f0f8c22f801e80a72464043854280a30024803404f89b22c62026c6271372115440b402f80c204b200fc42d07b5002605983bd0106014c017800901ea007c027804d09ce01441f480b900e204d430a82a50cbe184414f811b128611b2028c04f009a139c04180f5096a007c2968529059a00bc0048acb1e9e18540388134809f020c07a84b5003e14b429482cd009e0854059404d810603d425a801f0a5a14a4166850d00120134029805103aa3d3c05c807515de025c037810b095a014c041800901ea12d400f852d0a520b340288f4f03aa02e4577806f021614340268075012e3d4c04c405181ea002425a804d00e2141c615401f81ea013402780b3005e002425a801f036e0294165829d244e0b9c03885070c2a051a00fc053001202dc0f880b700a2013400f87d901660e9c027801b01ea223c06f809b07e21e0c041802f096a06642738503157a0aa42a6819505c218ca028c0b3009e03d41938009003e220425a804d00e2141c90b404d816603d41de804d0092013c00f80b3010612d4028888115de025405680a500ed0256024819900a600bc053865f11ca042408585d9118d013602480950106002425a835b016a01340cc850315de0aa4045819505c204f205ac35b00a212d402780b30a0e0c9c9074077836e1dd40d940518092013c04a80b3005e139c0cc81350c2a197c16e80a7014a04f2027c0b30786013c286809501660e9c0418053005e002425a852d0a52426c2c580770306417c37a81d7097e04c403a817f05ca03940718253077a0f14028804920d201bc212810b09ce025c05a853b1ea61df43e6912b0fe102d6041809991e60cfc48d409791c23d4c3f0405181660c941e284b5077a12fc2c583a7005e06545778615026a2b0c04b8051241e06fc40488e10fc2238c0e58664812f02d404b407781660f140598095094e01dc07b8bdb0262038c12a824f019206e402980f910a61f544208843107e050c0e982b1050e07ac13689a280ef013c03b8083096a14b404a90ba80ef01dc04180090166013c887802f096a14b4294909b059a014c1de80c9164a13440728283217a1e740cc8611026a142c09380a680ef02cc027910f00ea020c25a852d0a1a0e9c42987d503a601dc04c83f10f0614fc27383bd0172125203bc7d510a602cc25a83bd108a087408f80b909ce09bc577404f8166020c029802f096a013c07a80d7064a0f141de8077036e045c85b8133053a489c17390690a0e185409a9215241e312c28581e480ef02cc02780f501ae0f14098801f10761ffc03b8bce81af02cc0cf83c5012a020c00480d7011604f205cc0090fe5013e05983c30306007c0598053001202dc05c804f0c2e1f5442981b700ea04cc9138839043a0ef442240b98306007c041802f0012032430b90b703c901de04a8083001204342a6401f8166020c00481a1003e0f14045401f834202cc041801f14520484098813f179e05bc05c82bd03a2025405983c5027a035c03b40b9827e02e20b7c31b016504fe04181a1012a03d47bf854c8263025405984a701ee2f6c12c906a824302cc197801e8173020c0d080b3003e28a4656401f8342020c25a80f50a5a020c00f81a1012a02cc7bf854d064e0c742bd8cad057a00643238eb6803f02cc1de83c5034203d405c8183012a129c0418053096a04f47bf82df0a9a03dc02781210faa41a42838839003e09e207ac3c3016502e6059808310cd025605983c3012901de03b87d4812b02cc1e28094809b02cc1e084b50099025605c8873012a02cc1d3808300a600bc07a812f036e15340b78121097e0c6c197813f030a32b403b81310fc61f543ec87f50f9a1fbc37c81c309260aec12287791fda1f04142862304f609943ef40778106007c441883b0ffe0e2c5f2401f810601dc4058847003e2f3a0c2c0b90106014c09780b3012a06dc439854d02de0484197907101ae0bb40ee82e50e5504860db8083001204840c1804f0faa211c34686168243002404180b3077a0e9c00d86a3063a035c17681dd084a060427382e501c609340ca85b7024201240e981cf0a7d05be04180b900a604bc0db88730a9a02cc01784b5077a41a42838c2d014e197c09a8ed481af02cc16f82e102fe0cbc0c040b9812a031c059808300a600bc25a85290a5a068484d82cd0b16246405c812f05a22b2c0d98f4f03ae41a428386a30c2a04d406b80db0b3a41ac2418cab02de091c24a416f8582047e3fe87d7003e20e206bc0b3005e082c50d906b01ae2da413c90431071035e06b8be31e52384c7318b371589035e08f838b129902e61de80b2816f0f140594095818e02cc0418053005e04bc06a813101ae039c11c82e7012a0f0c05b8f87046a06dc2a681b701060c440178edf04ae2e74843877f030a) (q (ReplayFast.packedGroup 6 0xaaa004c00920010d360048970868f0024337434580122a6219fc009223d0cf6004918c80bb002402e433780124052192c0090bcd0c6e0048b42861b00247b7430380121ed2176c00913550b6e004900c85af002481b42d5801240d2168c0091ffd0b2600489f88583002483b42bd801227d215dc0090f290ae600486a68563002482b42ad801227ba154c009097904b6154812c85571e1c6ca42a983e20f8c1f581111b310a8e065908e853f1dc4874870707061d347dd8ac684bf0f8c4bf41318cee04c20e5cd9104be00248ff82f7168e0a7c6c681e505ee0d8c6c78d970712072a12fc25f01490a7e00491ff1b29097e2ae9276837f0d8c26c80190db60f8c30383d70bfa06e60f98ac2814b35f40528d9a82ff0f8c3ad41518cd64262052c1bf014a35a40a883c90372158c137829f0ebe1b8412f82a90ebe1b840bf816705560a8c85082011b750aae15590a106322e62155c31917150aa63af86e102fe059c3ab8f5d163a0a8e34d8daa853f0f242b1826f0ebe1b84196829f173242845c5429f8eae3d740b2905911fa0c5c6d0425f9b5a42846ea41b98372097c14f82a308c6137c15481670d561d5458c865d0e923ef40ae84c70b2201a2154cb931b7202dc7e78d02854736b46de8dcb0432104478a816706561cbc639875684bf0c6414f8b931736097c5c540f789be03da14fc29f00120bcc201904706b623c424e429f9b5a08648ca80f483730c5c0dc82a308220a7a151c4df0b050a7e14f832d171d0a7e26f80f511fa08646d041b99b7a06e46d681651c39023e30f808f129108e61ad904682a335a40df80a502a208e48ca87571eba0a7c4de875f0dc236945278dc8853f08646d28dab050b059c34d426fa39e084411d4239814a06fc6b48151047237146df8da304bf137c0b380f6847305240524151862e08e40a88dc51b86368c0a3c4df028d05460a881b909be0cb45c78a5b080e11cc25441b9865a2e6a0a8c16500220fe40dc86ab0ce61ae4013815102a906e600881651b5a06e46ea4239829237146d184df02120cb45c8421f8cb231d2108c00905e61ed20dfcd9b014a35a40df821f0422364c0b38d990b2a362a108c009079227d454c84d30eae3d9c1088319047108461088b88843f087c05242118eae3d7413741bf9b3602946b4821f037e0cb4108423996560fb46c74211847208440f281471b1508e6004831713ea2a6426983c90eae2cac6c786fb1b2d08466e78b991b56136408441bf85e6035c196821117322e2c850821903fa1b644bb8f5d0f2613740df4211862e059410885951b7608e420880de842336ac5c482111b1508e66d58b99181e059400880392292416210fc0551b2108460fe858e827f1cbc63941358f7e2c6a085c00905e64032052cd8d1b3600240858135079235a400c80a51b122d5426f82011b0212bc3928951180e0174636803d142635fa052cd69021604d4052813f09be118c3558b190dc23ef41008da104321d6c7f2806901ea0f8c0f98415171e030c0738d008403137c12f413f9b7a465447e40a59ad200640858135027e367426f84630eaa1aac2578f971ef619743928951014a08e4100816714da062c3b8835b06c6196460640a589be1aac32e87550e923dec7cb820117121dc41ad8d9302ce494c536904d098a07cc0c58533014a0324258850684033e5c0b2820120b2110c6d240a58032026c03180a51a0d04fe6ce84df06461aac32e87551f2e04fc2b28b890403059407a86e91432416439d8211043e0a3410081c1156a2acc8114271880e01a2137c16520b2362a136cfdd1b31097e208858284b3137c7ee4135826a366a12bc18b22ae17e2123c16100b108ee26f84d91ba108e625791591b8d08d683c842d072a423c4b6833c801b002400641bf846a2e5a0cac1a1037d04d60858d7d032a46543af86e1026a35a211acf5702ba08760d08161037f2cbc7b086190b5e165a0cad1951ad206546b4821d1b2200248ca87571eba0bdc2ad84bd0f6a08540df8f711811087610c8d8a810710b4041421586ca1cb483686bc83e3006408641cf87d604320e5c00911822ab48708f6f181106fe8e68d96833f07cc374410b8216366a086d08509da25741a889ca8217042c6be810d1ad206fc0cf8daf1b66367c20884d9043225dc3ab8b190122053c7b38fbd1ffa0d34186419f839e15640cf84b31b1e10440f2875716321e4c7de81cb1b15079626c8d94837f06fc6c641d1869641ca0dfc1bf039f363c2088d991b160fac0fe90ce837f363c0df8d8a8397086488a876a837f0f240888f5107c609847db41b98432456a098cdb91b7636840fe9252821b36346b4810d0372067c6c58d951b320864098804e83730bdc0938dc0833f002482e84d3032b04846ca414783fa08644bb410b8216366c6be8d8d028e35a20bfcda5214237220a3c01905ea051c6c58d931b3208640b380d702fe36520c2c407211d05fe26c809082df059c04841479b16364c08fc21903fa059c4b3410b9b363634085811f1ad235f409fcd9907d6006409a86df068e2aea09acd992142362a08fcd9b0216047c6c641318dba293a08fc11f1ad204b66ca812789b204868ac84ae823f1e9c6c18d711b86368c0fe858f06462e4208bc03300a104363d38d908217002417a80d7135636346cb8d691b2a0d8c56b8f7b0ee1) (ReplayFast.packedGroup 6 0x4472220c54515de0c921e8d0ed07a110f626a8f9a886f2aec3618eb302ce416475d44318076195a213c03b010d103600c8ea287e300440b29149045d0fbe00c8015184504fe2088f15043204fc19543ed882245cc08843e985122c4a1efc34f06922b2212fc25f02210f6e0b29058875b06241d6877e87b30fec08843cf807230221e2c03d07160f121e3c4130b050f16201904706b62a8a1d6c40708be12ea075c21b128d00be2018009016e411c1de833b01d600bc4ac43a7882244821cac5450a090dbe55b84ae8683004449642d983fa25da15cc56100ed0a360fe911284e3137c137c0ff095e0e0c39a8271062109a61b28a2480bf017c2844259807a1a2a11ec033001908de3dc8b3521b9088e00c8ff7043f428c1a08a2483ff44c453a41e5807a24b20c2d0b30c9105fe01e8ff682db07f401e8a3a8263086c51d412d86b605fc82341279f020b642ba40a5841625da013c0271af9026617982b8804f049c1e48131014a162c096816d08ea009c6b491950132059c3ab8f5d030a362c8808b191f7a1b743ab8f5d1b3a01a420381e5149e082c8478cfc83cb341c5d7815c830b02643aa8f970eae3d740b38183074e05740ad8185047a118c140828d130d061615b8ab5156636b46d58b8b08c613fc50e823703fe07047e78222813335cc6e48dcb1b4a07f426f84630eaa25dc58c8f97041610347de8d0307a6101c847819f1725009e0b6812d026202640528027030a079426f91cf1b5a37547d183191a122e6c11e91670022087c35b41e583ca009a11ecdd50ace2e6a0f2c3190eaa3e5c6c58d990ace2e220c2c0a5013204c4093812d02da009c1798d6b1af6137c3ab8f5d06322e1c5a0821719f624640068383006603fa013cd731b92372c6d281fd09be1d544bb866904161034681831913d22e4c06e81650022009a0b6c127013202942ae810b02da08f46b48167030a07943ab8d8f03973d747b3862709ca05740ad820b03423ea47c68530830b1574085858b072a12bc39287571eba3d9c0b38d8f039605746c5820b042e0964847912d030908f60988d9282db026405282f305a6029404c8131025a15740858d931ad20e5418c87551f2e059c6c58d990ace2e544cd8b96825b049c052858b013204c42ab816d04de0bcc15484d30aca364c6b481670eae2c647ae874d1f7a04b41088d8b1b3a118c7f1806907c610fc8b4881904ca09a4263815d019a08f429c428d83d613fc5c4412d85e6155c15484d30aca162c14680b702590a360b38b8900220eb2137c2f30552134c08583451b2635a40e587571ece3d746c78d8b220202dc12cc3c51a09072e1b78d9502ce1d5c3aa866b1eba3e5c6c789bd02b609640e582b7041a2e5c55c81c682db0264052813105e6155c15484d302da364c6b481670eae3d743a6826f078e24642188525220a1692137c7570e9a3d740b3828d078d05b618c82f30aae0aa4269810b068a364c0b6816706de09bc3ab8f5d078f362c8808cfc84df10c457a910504dd0dbe3a6875684df0bcc2ab82a91f6217a457f858082db2e1c6ba8d7702da266a096c26f02ce1d5c58c80910e9a3ef4105812d00d2101c1b7412d9b7a34240968dd2878b29d42098cfc875b1d5c257892d0cd61d3432c8039004e009426284c714ce1a0c1ec41c782ce004427f80270de6131c22481c710590e9e6d08dbb171e0e6e33b8566872b137426c8dcc839736a40e58da6868710ac18a86ea84db06a439d425982ce363c0e5c38913e504c66b480a50132072c12c91951b1636640fe875502623e5c0cf4259839608ee17982b9060a100c21b84fb23ad072e179855d05a6042c18b8d8f03ca12bc39287571ece08cc0c2cd951b2e31bc1c482ad0f163022098c32d171104b61c4918a824f029404c87531b210266052812d0476026409381311ada36dc6d88d9f1b6a137c7d181fd0eaa2c6467f89771f2e3ef4105856700d206145c6413184b2006413681cb072a137c3aa875f02623dec57c8a0906860bf21cac1671b5a37546de83eb03fa0e544b2426d803209b41d34127847604b404c80a50aae049c6b68db71b62137c0b387550eae2c643a48f5d1f7a01a420389bd04160dbe88285a8851b44141d64127814a08ec09680991ad2367426f84630eaa2c647cb8fbd1b26059c929812714da01a4203828d02ce137c257872512a21d5c7ae85570aca046404881c10416063c2d686cd0c321b9c91f830e855710c48b3839b01d62502136c46309be00643ab84af1eba1c944a8826d055619641b791011b150dbe5fe805d18a50aae605865900ba31c2136c9190706045c07f4259879235ec6ee82591af1026604c8d8c833f059427e40b989be24b204cc23b025a029404c91951b3a118c13640999ad2006404c919505561d5204cc19f1b3a118c2dc919501323d840b080b8813316e42ab91951b16365c6c7875b01320dba0cfcd9d232a1d547f18f9707c60c8c8ba819f17110eb62189138874f073c6ea41ed807a07b211dcd8d1b220e9c09680a51ad2157c11d8d95162e1c843aa8f7b00320bdc10a83ac8763001c31043ad8d8e302418690e0874f02946b483a71b220d346c78d9707570e247c743a78b963642096c12d1b190e6e21891670a862c7a1cac01900c60d0484b41cb839e3722096c1cb025a35a21b7c4dd13fe29944bb42ab9ef6)))) (q (q (ReplayFast.packedGroup 6 0x1f41b3435d87220d721b3c03b0c9a3d742bb86dd05ee0d9c4db913f06463adc1768eb886cf158417b803b06ce24b2287c561240d12862b0909f05d228dc1db83c3212214ba218c2f705a50476027811d071e2704747438f87163e3a1b3c4d9238e0c0c699411d823a00640278e910c863a3a12fc3271d41047608e8e91009e01442b08e950862481c74c413f885a498208ec3231d2101f62b0909f17d9013e0278ca7009e0474008807d16d102de20880a30f0101f612f804f023a01f41958307003200042328a8f08ee0cb46548167027e02dc3ac80911f460e241058855094232b209fc2f3215a04fc1698cb086570064651425f809e3282096c12d1ce502de73987590eae1d6c1d483871ece11f41858409206501f6027811d0032328c18c8ca4809f013c08e80111792047402780191d460cac1c5800100fa3b0c19680b704bd01f60d4807d065a3afa195c11d009e006475183191d61097e19e8ec6816f0e2c1838ebf02ce0cac69784a1041605747eb8232809f0474027846506ce0e2c7e9825f071e0bcc183801101f2143c7e884070a320cf45e98d39001a128405b92691dc60b1c40e851b134d14660088bcf1a6a02dc847832d1dba082c2d18ecc8a1f0474027846506ce0e2c7e9838f05e6004428785210a320b4c5e94521867a34e228cc3070942082c19682330e3619744de8e948a1f0e2c11987150e42470c4c044a189ca423c22684ef08650e3e0088019071611944e38fd1080e03e45e292611a550d9e1c589c6829f00043ac8fd50e75028e39b86e10e5e3d7482c814f1fc9013e250811d0022028c02782f506ce0d14169838f0a1e0c645e9450f863225142ca8bd0871f0c645e14367809e0d9c17a82d286cf006428e8ead1d4a059c2ca850f0aa23aaa027c4e50032000475085190b16157404c82111d22119423b8af31d663ae475a8fa3009e13645228fbd0eb61d641d483670f020f9c1c785c48a3311940088e911d763acc0b38595178e3ae407c8ebb016e278469640a3823a146418b80110032028a28ec0191d1d146600880191d420cb45e344a1823a097c250451580323a82287cea10b923a9a250c01100323adc7548319179d123675b8323179d097e232914d03520e4426e871f0e4a12843b7850f0a39047608e825f194d11fe1058f57077306848d6853107720e7a238d279095d0a3675f8e930a423b1a03ec1190d8619f403e411d823a097c01f864d08e212341468ffd09ba1364674847f19bd0a362ae803f15f21cdc3268f631ffa0f8c26e81110a26072c0858167051a3322289cce1197e144c677448d807e15dc3508abb0d8611941d38ce502ce26f48898cc303d60412238c03f15f21cdc24684710a2a157426984dd09b21e041688ce9080e332c3139129091233aa28ac03f1ff911c62ae810b007e2aec36f8af90f1e1cdc7b183e3022211c4651448d807e11941d38cb088b31044865425f8c8e047608e803f04be112e3c28ec0886f1544762425f823a097a155c2f50605097e271803f1d620bd43d983370a4d047608e825f21a200fc496425f823a097a146d12919c5097e2718ca505ea1ecc271833701f2438422c411d823a112c12f803b000e1c9c8a6828d0f0a00ec7658ed502ce444c1a29228851b00ec3c2803b000e1c9c8a68abb0d8603e47658ea71daa3a5c0b3800320b234cc1558ed884bf00ec0038727229a3adc272825f1d2210dc759809902ce0a3475c444b88960c5c01d80070e4e453417a848d1eda145474784ff9d560c8c0fe911d1789123601d80070e4e45342bb8fbd1d4e3b5489482ed1dad112e01d80070e4e097c8a682f300762aec36f8eb7068a0b4c28c425f8076001c3938eb51eda3a8208ec44b0a6a112c12f848d007611942bb8fbd0d422aec36184ff0a7214ec7dc8167023a3d8a29dcea522523b3a246c535007615dc7de8f6307c6044475c91291d41097e12f831709c60bd419b87b3007615dc7de8abb0dbe1b0c1918539091a059482c8ead22523b8a29cce9b22523a3a12fc25f0a6b0ddc40f904684bf00ec2bb8fbd0c923dec750912904be3ae2225c44b05e603e4023800c8a4f2aec36f8480823b057488981f303d60472292c55d021514860b3905887b73bec79883db17cd14667488eb921423aea288c36b0a21145617a82ed1d51142626e892c8897112c2848ea08883138c2208ea88a27059c146426d89ba09b2288c4d91ec9142e10c91ab20b23e747f2859b02c60ad2225c44b0a1303e402380508a0313747fb44ff85ea035a225ceb1089615dc00387271f7a13fc8948f6d188230fc40f811089ff112c13444fd802e24b2274ceb91d6a13a474844fb8b5e16aa277c55d05a113b64bb814f012113ae10c856a89ab04bc695821708261a4a265c16523b5130610b8413129d12f670480031a2112ee609800f173d12e61f181110e1912d61568ea28657088420c832a896341fc26343cb886234d208ec3e307960472256c0190b0d12ae10c8a3a889f113c617449f802a193433581650c521b2482544958e323eba249c1cb1d5912365e990a117a1121e75690a11d55121600a8bfa890700640b29233061112067498ec721423b1223fc167039511c66508fd9195d116655d86df196232848508cae884f109c7664451978a3aa41f88ca2889f0444615444b806e00ec5fd444983fa) (ReplayFast.packedGroup 6 0x444c76f81fd068a3b8a1f4c5d3043212ac82c8f9d1eae07e40b18167034a09cc0668afd071f1bb435a418f816a023c01e804f0cb21b0c36f818f071e0c8c17983e924fa0cda1f4cbd307e23b7c17684491dc50e3e01e800705e60b6e75d855d05b6163475a418f85e6174c10c84ab20b246ac8508f9d1eae07e40b18165034a09cc066848d0dda0bb458586b4816b02d4651804f004e063c1c782d7194d02ce05990ac871f2fec653803906ca45ec846418f821a0f8c1f58caf0222434492b8caa81a3174c5fd8caf0072015c0888caa816b013c01380b501a2063a14bc2d71d45063e15d829681a3013c01380b5011e034432c86b7031e00f4021838f03e607f4092879f07c625741ad8073031629b40b38ebf249a3b3a068c0b5011e013c013803d0c9a409c3248669000e1c6c32c86c3031e0e3c0f981fd07d21dcc241840720822f24762816901ce03c42ac80dd1a5e288c0688ec687d307f415d8eb1249a3ae21c7c03d000e1c6c7b9818b0466010c3db835b12ba0f8c84680511d61063e01e86590dbe01242e9818f03e60a263cf83e30219063e0038f73222628ec0f7858d02c6084c144818f0d9e09ca089c7b7022625d21b0cf5503de084c1f443258f3e3e4c3d043138aba0b6a05ac0b5184600f41898c270ac20ec43d38c2a862700f4189864718490c4e003870f062625e4617431385ea1ecc2698ff6816b00d4047804f0ba6015c05a42e3979a04445e842d19d72044475a40b5811e0b8c36f80b51d4e0a4414bc6471d41015e3248675000e1db426c836b031a13e47b9805703fa0a5a148c2f509c6035c19b8486816b00d4003870f06ca1dc2047c04f004e023c28e82f305620054610408f9942023c16840af8722117c86e408f99420a440278027011e3a5405783130aba0844749918f01690c4e7498e9d0ac211ac820908d080e0c4c74d90a91a5226341fc80b4862715441fb80b4815f3a540b391c315521cea047c08f015e1574192821106263a6c0e78e8e8627154405ace8f071e3a42057c2911d29023e027802705223a540b383611d3a102474d808f016a3a42047ce9d1d3616c417a82b11842026c74783190626060c5e180af011d10262a881111d220f8c1c5894a86c33a54192caa90d320462180ce9d09de3a3a148cca105220b4601e87851d2d0a4621387f708a23a4c2a284e309ce12fc2e983250b16157431382d1158e05cc6508ae51d1e0e0c74d83eb0e2613d438387890812102c180836105210c96650854509120e2c1838e9d1d36104427a8e8f05e60cb41928bc30342132a244c4e30222182c1a283e30a060d6c74e8e8f0dca1aca0b9c4e30c1605cc24444518c823a42213cca1007a470c4964421a2621aca192c7030b120c921fac389233d0f2e26186f6871b00fc28443678712452a12fc4070f0107661c884dd210502ce18190d080fb0eb4666404f80fa0064059804f0ac23df4651407d809e02cc03e803f0ac23df417b825f027e2aec666830303b1097e01f856105ee04fc55d83b104be0c0c86884ae84bf1e9c674423796f22dac5b8905883b3332c26c84ae827f0e2426e823680fb02cc027856100fa05940088ca5027e0ae401f8abb03b21b0c12f8f7d196a4404664425f98b6317482c838c83b30be401f801102ca158455d911d07621b0c12f904d0796076421583dd009a0d9a1e5c3d90efe10ac676425f8ac2316c12f81fd07b2319a1c6d02f18d10d9e00885090a2504fe02780b300fa04fc652425f807e31741d88c62827f15843d38317002200fc65183b1195501f603e80190166013c17b825f027e00342878643199215ec0b390ad0e7504fe00c8561027d097e00c8561027e0c5c651413f9efa331a03ec0b3009e01f45b7803f027e2dc415c8b6304fe2daa09fc03f0ac20c5c3d38b6d07622dca03ec0b3009e158407c807d04be014409f803306ce49dc0ecc38d03b22aec13f86df02ce26dc671438d98b63184634811f18cd0d9e027831d87f60c741c6425f81f232dc66a803f02ce09fc62f80e7128210bc66d821912ce07cc0fe80c307f6336203ec04f01660c8c2b08f7d196e331c01f807d18be2aec1d886df19ae26dc1ec8cd883b3330c65d8c5b02ce452482640b3809e15847be80b3095a013c05985611efa07643d3803b07e215843fb845107623b520ecc5611efa00ec3d38bc507622f3208ece9d209a34a2059c03b009e03e408e836700320f2c12f838b07ea109c058838b0ac202cc10b835d0d26101c1ee877f03b2013478b8fa31e3d076678c8fa31e4102ce1c58d491a9a059c2508407084202cc8ed82e91a960684272862703b246b2250c56107ba0f843bf804d08be2a246a5442787160c1c2c591191a560fe459943f58ac2427c25082e9064e15ec7fd425f809e04741b3801904be15847be80190a2a01442878d2b06ba3aa212fc56101f204fc84f825f05d10f2e00c856107960e2c03e8427042e1a4c20383dd07ea2fb2213c5611efa34aa1e5c5611efa0c8c28a43678c8e013c08e8367007619347ae85770dba3eac07c85190a360f2c01d864d1eba14821e5c0510a1e00ec3268f5d0796085c880842687970f2c69845219d664404696451b827e039c4a0842f1d75146610c91ab20b2163452781670a3201442878f3f07b23ce228ccf2907b23caa1b3c64706cd11062208ea686cf)) (q (ReplayFast.packedGroup 6 0xb6c7c88337825e34aa12bc04500a23a8409785771a56104c10b82030e6506fe0228125228d0666027808f066e066402280511d6200340a78c27024a0cc404e897500de062c1ad837504ae3b040738d2f086a085c5068ec5037e3b1c1188419116d066619b808f009e066408683e307d6053c1af811106fe3e442578791025e1e1c699437fa3e613646998c2b06c304944f8435f985e02743cf90df12ea03c48094199866e013c0478045001a01440cc8c25024a0cc404e897500de062c1ad837504ae3ad40738d2d086a085c5068eb9037e3aec1188415116d0666024803906ca458c16884e703310b461f183eb05a10cde027808f008a01447498e91066e30840928331013a25d4037818b06b60dd412b8e9701ce13647c88d28866f3a4c195c365007225743c283e307d63a5c0888e9a86030f8c4aa4199831a066216dc34f09a90af6748826380ba30820a7c36500722892047c14f011e013c13185611efa013c0a7808f04c60bdc18683ee84c7005420682f302c70c34613414f829e01540a7808f004e00fc55d86df0a120bcc76182ed05a612020a7c26302c6053c013804f05ee0c3401f8007027e158417b826706fe1634220426786063aa2131c163029e009c01f813f0ac20ec41318abb0dbe158417b84e306060cdc74c8edf0432293c1ec8edc84c71fdc76a4163811e3a8c013808f02c5095e04e90f883330dfc0cc886482c700fc225803f1d26095c11c854503fa058c7624257a37a3fda11cc0070e1e095c7b9416389c6044430583e32306140a0a7c641004e053c3fb838d1d6d053e0478eb0814f001c393836512a241b44ae40a585ee0032047c04f00ea029400a8011011e0bcc19692030019023e052801100322f1401380a5011e08e402780b708ca00640008ead15da0fbc0148f710662029c75581fd07ea3aa431382971d4e13645228f950eb21d6c4bb814f08fa0d7c1338263070e0f9c10681630e010a5e1fe8384814f11942dc83f51d5226e420380a70f0108e605281ff809e03f600c8ea100ba0fba052c08f004e029407e8465007e0bcc0ff8af9074e1c9c2c68367065a08e41698ee308922f4a11ccedf0aba042c76a41ff807e0bcc0038abb0d861b7c196831705b6162c85083da81fb029401382f305da00fc7b1800707c61c9c0888465007e1c8c11c8356814b023c013803f08ca029407e8af91ec6476455d83a70b1a101c36f81ff03360f8c14b8eab03fa293c88e820b178a423c69542978222178478d41ff807e2be439383671d52066e01f8af90e1e1c6c56c8ffc814b023c013804f03fe139401f80a5033613fc750419b88ca066c4e6840723b1066e1e48eb90f5207f41f58a2d0a8a066c1ad8804814b1394232855900fe3a8414b85450222182c05242979d42119401f89b31d6907fe0ff82970ba23a8214bc03f052e14045e784491db90a5e232827309ba3f741918eb884e73adc76e805d145a0d9461641ff8ab2159401f81ff00fe134c0038f9e83ff3a842328eb709ba407c3ad83e305a105ce2ac807e81a301745b0408f809e023c00c80a3802a3a3c1568c20811f009c027803f01460be457c808f0e6e1e141f1853902223a5a059c9b31d2d02961f18fa10a05028e232803f1d1e0ab461083171d220e9c288830109c63a5a047caf90e1e25fa027c04f004e02cc04780a305920caa051c08f090a02ca047c0a5009e009c059808f059200549278c26811f023c0598173009e009c05180a505920bcc00a80010ba603446148c3102ce09b40c7c2d3185905ce05280b3009e009c16480150022033661280b586322d6a052c0b50166005400c804f014a009a05ac08f016a028c05980110032000402780270ba60334068838b060e3a945e28ead02ce09b475484e50c4e0ee42ae81250982476c695840701ce27c44dc81690afa0132068c38b08221acc7e9866d0e2e1c6c23086dd0f2e197428540cd87de02ca051c0b3009e009c05182c9002200541968b5a814702cc02780270146005400c80a5852e308a051c0b3002200645e2804f004e02cc00c80cd011e028c00a8c231d5a0e2c06880a5231634aa052c12501ce27c40b483e303e61d1420380a5211d034626e84d91d523a9c3138545165e05cc0d084c11a56039c0b482cb24b606ca051c3c9060e005400c858b0146086420891df1eb60f4c1f1845f184604942a0879f13e23d6492d843b1d5222dc17640cd816a02cc0088015009e009c0668317178d033617983230562309205ac0b30032013c0138ea105760fba059c0d1031e02d4047804f004e0af417980b306c2329c82087f7080e07fc65640b385e602cc10c85d31f5a1d7c04889770cba058c0fc8f57056609cc0668a8f071d02ce653856101650af602782f3057a08f4179808506c3134c19b8cb0857b174c15e88fd06a30d441a78fd281a30d840c780b5009e009c0688ca5196232a4292816721a232ac3af86b9140a0aec5fd40d1811e0d840c780b5009e009c10c8ca902ce259c2ca81f3195e100c3cf80d086c302d40c7831719490af610c8abb09561b0c36f81f920b23d5c7ce8163125a0acc13984dd03561b4c378418f8c8e063c05a808f009e00f432c86c30dbe0fa400385d3019a0fc429282bd081207f45278f73222608340b1816715fa0d82204c58d1dad0af693e82bc87e300f476881670bd6) (q (ReplayFast.packedGroup 6 0x11a43e940cd8436441a064cb030c4102d61588c1281370ec471d408f9cb22b7c647405f807a02e2029c42d00a60c4202dc7e51f05015e2168af5074241e2029c31f1fd5013e0018dec804737c4001c0030046013c17b80150032015404240038046005400c80030136013a011c04f00460b5402b402380b6008c029808f004e00fc02b813f016a12ac02f40b580ae016c013803f00a6008c04781fd1d9e454c3bf405f9da210c4766405b8046023c027805705ee0cac759805d007e001c2b0892d0b1a137412b8f7d04d23a9202bc05b004702d4029804f00ea015c17b802300bd015e02780c902ce014c001808f00ea11dc0668057004e01140048ea301fa3b1c14682190d86408404840fd87563b0c0b381cb053e1ac4383836502aa0bfc1808c2680af00fc02b40cd82ce3ac4066805d0432166434480910e8207f48de84371d8103367588ec700ba459c61391bd007224b2064c0b5000634ba05bc2f7061902d602991010d861a4410b868903e616640c5816704fe3e8c001804f007e00e401380b52082101c06940b59d8a309c3cf89750f6e100420180a106ea0de2059cfbf1d85026e25a8c2680a7014c027809b05ee028e1868c2081370bdc027832b0ac23df4747803706ca2c12042c30d1845016e001808f1d7d014e0018e92805311940964003809e00a400a80030146014c00082f3061a0b0401380b708ca30c41fa818e8053028c02d800305e6013c03a802900bf015c01f832a80b7000c004805300060bcc047804f0066011457c80270e4e11941b383a71d9a0b4c768405380060bcc0278053002a004418680cc80a700a402980030146013c03a820f00af059c8898abb03ea07e435b86c30eca3efc0a9811902ba070410981ab0da20f2a029c00305e6023c0278053002a031a029c04f011e028c00180090066011401391d9080e021426e8eb3139a3b32001c0030032028c047804f01fa02d40b380531a56085c209910109da07ec0e886c280a70c1c70e83cd1d5a3aa48ea83330cc243f2001c00300b6015c051804f1846014c75081991a56017c01f814e80bf059c55d864d1f7e0642029c05d009d000e02d816700ae000c92c819b021a009c1f183eb089e1e7c0f9912f0d621adc7cb8f670f222b643aa400380b6059c02b80a300a6085c001810d1f46259c048802707c607cc26c8289089d014e02d8057009e02cc02e8bff00a62d6c574810d07c60fac22740538146059c0278051008a009c029901f186230ac10c809b09c6259c617844f03e6182c4eb805e8167016c02b804f184a059c18684b701660b4408640b389ce136406484e880b7023c75280570146023c059819b033204340138d3107c60fac6148ecf024a1e7c08889f103e63b2c5e5836300b502ce027808f00ae30a402e8eb280af028c04780b3007219347ae9101147a07f42e98ea51d9e0d94001916300ae0472059c03901662be4326818d02ce088c80581919e2a124c754418d8166023c0278d311d4a066c0a7c12f004d02ce01c80a30166053c5e28ea1089218a449682f51d56063426e855904ce3a9a059c0b31d42039619091ee8167013c01c836501660a4407282f5139a101c17e870b1f7a1e0419540e585a2458a059c0a30166059c1b2804f03fe0bd413182c1004e06ec232819113960394139426386ca013c278835f004d07fe1b28eb709ba10f416886bc823b0f8c0888eca8167013c01c808f1a623acc75282f506ca02cc76691671da21d84767915501ae3b2a059c04f09e20caa051c04f03fe0be405180b2818f0c3461440b383fe02cc047804f1d2a059c06382ad184200e455d8f6b0d86063408e85251d2d083e019800883ff14740ff80b3009e01d40148ae71d1e098c20982db03361eac1078c21004e0d6c0df8bc284c73a4413182f502ce031c01c8abb1ed61b0c0c6811d06263a5a12bcc3d188a0aac62340b383fe02cc17182f3009e0ab461080150072095c195c2c1004d095e0b38465071a0e9c12b864c857f104415f42e39d1e02cc0cd8027009e04bc694419b8032066a16dce8f002a0caa0ffc08f1d2902d600c8ea48167013c0598015002207fc16d805d01690b6e0ff82f301660054027830d184907fe0ff80b381663a4402782ad184200e417982c1004e2aec2328fbf224245bc74c40b39d1e013c15e804f01660dfc01340b386ca00e42328a2d13960f8c74d811101650a4626c8f9a80a7014c028409593aa06aa047c04f012a0b540474199a3e63e420a8c03917fd025604a804f011e05160228008812b02542568095009e023c00c800101fa0fbc7518125066202740df903f06b60dd40c58ea709b21da434e88fd1ce617f41c48ead08be05147544095809e023c0cc809505c6054475180f905223a8416d816504fe0cda148c5d300ba308c01c805715763a9c36f829082a3023c027838502ca01141a78c27071e0d6c02d877103e61c1c0a88168870b023c0278045021a2ba41f183eb069e113c1c7879f06b607cc02d42e3978a2f2408683e307d6496417140959d1e0664749808f178602541c2438f82ca04943db806f031602348698a18812b013c04a8c21069f00e424f4095825e34a42098a51060202521a4c34f069229c21c2c08f009e0dfe748835f85ea0b0212bce9d03963a620ccc04f011e066402280511d463a84747825705b7) (ReplayFast.packedGroup 6 0x69403b8e251c5e38b42d8898b0b2e105c4b04077a20207f47a1405381ba328403b80dd00a62cb422f8adf0abe479c03f40dd80ee157c03f84d30bea017c0f2808f18b101de2fa805f00ee065406e8077032a358402f81e518d2319c62a81fd0b1e0c8c5b1419580ee017c0ca8f0903ca330c63d822101ea0c8c5b5419580ee017c090819509be47720cac08f00bd048610b803d010e28f46fb81fd1e9a24b203bc0771a5201dc02f8121026331a46338c55028e31aa090c05300ee017c01e8121043204c426f8d191aca07f42c78323170904c63af8757012219743c98161032a3d5a090c3171a2e125c11c8d4c80ef014c02f80770262330c66284df0d561d5c32e8793024104c6029807700be00f449684df1e1a1964361879902430884531821d209901de02f805300ee3f9c047c217026101de02f803d0cb21b0c10b827f1eae05840d08f61165e0c7c2e682df0c61014e12b80530abe01dc1338c5880a7014c12b805f011e3f1c12c842d00b612bc3c8824704c608dc0908cbc84c732043c38c7c848f33b43c38cce846f1d5c7ae82f5043203d411b824720b109666308c6918b6319c6318c5518d616c42ff86ac811f014c12b805f007a099c83c838300b6098c12c808f003e37fc77682851de1098e0f284d909be098c79e8f491c523c740fe88fa84cf079426c84df1ab903766a08c5b1a8a350c1c881a90d09014e0298057062e3d1c12b81e518ca318c62a8c6b18ba4564938405380a6095c02f80dd198a32f48bf8323062e1e445b58a211969037612c803d04ce082c694842d01b60c8c18b80dd095e007c3388dff21562f5a133c03d04ce343c00f83171bfd099e01e826706460c5c07a801f17ad023e782808f1de5099e07a832316fd014e2e5805f00a608641398267190d09ce02f805304320794131c4d909be3d2a029c25704c63f1c139805318a909ce02f8b1901ea1b741918a4f16ed099e67a8ced03fa0c8c18b8b79199e28844fb86e884c7017c0f284d909be3d2471481fd064614dc5f8408f86c6023a12bc5cb04ad04860908cb484b3136426f8f0684af017c12b821704423a7212bd19903ca04c465041ff807200f45fd418d862a1e920c2c4df1c8505b651f84ae827f186c2fb413192ee32bc0fe8c788217137c00f409b89be3b4a04bc4df1d3d007e257879120f20e0c17f801f0eb1023e4ed82fc8107001c3558e4280bf017c041918f004e00fc04b8c8d18ee026c64a8abb0d6e023c6478135063205b204bc05f0106025c08583431bb5042e8c78027007e15841d88de3069a17ac6f2409780be020c8c78027007e025c04783431c89025e02f8083231e009c01f842b013638e43bf86591f7e023c32c86df0d6e10ac04b8a4f0ace082c7d48e5906322eea04bc3431cb5020e645808300be158404b8ddb007a24b426c810b1bc5025e02f8083012e00f42f580070b1a04d472c85511cad025e04d805f0106025c2b081311c8a00f4003858d0216392a098c03d026206347444131807a158432c85eb000e24b436f878d0b1a134c09881fd13da292c7f0826107c617f42f9908d146d04c672d8e83042239f204bc03d1bc2392473d8e55012e39e41fb87851ce9025e01e80968107322c6eb8e3101060be402f817f09b213740c2877f080e10b40988d2303fe04fa0c2ce7f0aa23a12098c1110aa20f5421c408380be020c0bf84dd00a23932041c13100be020c20f842d1c7e196435b86df0ace293c0c291ef16f906168f7848a827f086c7ed80268107158401e808280a3143c0284131807a017c2b0809b1bc2392473d81310a020ec473b85511ce904c601e809b1cf2025e0fe81310572348202fc5cb00bd023e2af842b01070f741f1818480bf04fc02f80971d1a379c64e8e4f007a020c744808f031b07f472e85cf06322efa047cc9d09be023c6f3409780be10b409f8097031a137c6f48c9f1cbe394401e831916362f0474581fd0b9d063604b813f00be10b43af86b903ca32346478c7706322c6c0b6cb670ace326a04bc13f00be05b421682f509be37a464f8e51007a020c74581fd0b9e025c1238bc082db04fc02f842d0ebe1d5437081e5191a31dc0c68a4f0886082c8478b6681930bd402c81610d35023e01e84af0e4a1e4483c838312fe007c1ac405f80be136404781e518ad023e02f84d9011e079464e408f82da156c3bf83fb080e095c10d893d143e25da02fc2630192017c12c816d0ab60aac2ad81891efa117c047405f9d02017c64b40c98192098e693805f18ad03260648263234a12bc32c8c8a82db05b412b42638556156c12b816d04b33a3402f8c9c84af323402f8e5082db086c12b8de9193e05b474542578436137c35584af0dc2196463b8a4f193503266f18e8104b2325a04dc09b062e1e9c2b081ff004e00fc71d8e330192322a0ffd08d07c638ec7198c8b06c600f44ae404d8aba01320fdc043145507d61f7912483a30fcc17441bb807e0f3a0d5c47b0df9066627191f68323094c42b418f877629a20a5c013029504fe71c809b862e026c216831115ea0e84029809a824f17fc093409b9916172c09f8e31007a0bdc68d8e411bae38cc10d8a3b03fa38fc2ad8303013504fe2e5813f191a315c64f8c77193a326426f821b164e25dc20381fd031b1dfc64d413f807a375c8d2811d9fee38ca08cc4df01fb))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe426f8463095e1c9432c895101a22de202cc01900060bd410c805902ca03d482c84df0d862aec01f8039043a009a02cc0e505ea05cc01f803900b105ce00180e51fee137c5ea405996b60ac45c4400181f2000c02c8f2309be039400082f5125a00fc01c81c3004d016607c80e50432000c04780f5178900060018001002201645ef84df035503e6072800705ea03e40c28b3b095e009c5d882b101d629ba07cce3301ca02e400380f909a605cc0e78e3e81f3039405c8e33000e0bd459d84af004e0ac487a8365034603e210ec2b11865070e1588c3a830700e427e40b3807e2aea012c01102ea28744628025098a13cc3658abc800f007c6f8801f000e38dc0728bc903063b0415d8c27007200440b282f50892193455d8ec51eba4164763831b016506e601c8ff68307007c71b8003234603945e48007057602b46134007803e37c4013801f01ca00fc71b8bc90892000c0b280111d8a11d476482812346001c2bb846904d61ec436e85e3130e3e7440085fd030606e4763417992ee05e402f41ab822e24b20d3c36b0939068e257879100be25e41f18111183d013e027808e827f119401f8e7305f6442a09ad1810516347a090c3031be9016e07390d680a3070c15a401f80b60c7c0289079072e007a02dc12100b60144216801f163e114c0978762824301442168311003e0c841cb41198032005c60840fd89ba38f207ccfc5235101462e5805081d700e460c40d38072308a066c2eb0369015e26f8c3280a319040668d29003e0b54066801f01d6273420382f51c623a5474e8d8b044200fc0288e9f01a6025c2348e8f216a26cc02b8e9a81a7007c3df89cc814f005c05340cd846e007c07589cd080e1fdc06680f901a634dc69c8d312382086485a40d381d6007c4e684070fee033407c840701a6026c20380d323363e8c06e40f99c7e346c71c8e41030a4312066c01f139a101c17a855b0606466406680d319fa34e40908d3a81a7085c257869101a503367218d1b1afa39040668e3a81d703ac6948e311d3a088474a8e9901f2470c02a8e9f026a186c2fb8e9a81d703e400f8145027e03e40758edf1b2e01547708077024103ae09f81a309ba03f4075825681fb046467e40eb89ba03ac7698d9304d603f2075c4dd043203ac04881670bd9068e32180f8827f38f468d80f91c82086c0a48643027d03e607c8e99046e03e400f83071d1e362c7df906f057903e607c8d35046e03e469c8d1b043233f426e894704d634ec0018d0c81f303e471e801f05aa08740018df681f308dc07c81a7034639046cd8ee709b6091a0d1c0f9034e086c09f821b09ba068c131861b1b2617dc6cc413f827e390a0d3c01f034e366c26e803f04b1069e2e981ab0347086c26e8fad01222c643ab8977047e1a3c7ae828723c2298c0d381a304c62abc5894263807e137400f8259925a01740fa41ab9c7e38e47198d7d0ac2007c26e803f218a101c02e83e11ebe306422f870881f308dc07c404f809e38ca07cc4dd01f2007c02e81bb035624b207cc31d01f2390412bcd9b1dce091e10b865481f30c742ad801f00ba03e4013421d9b2e3b8476f8077043908e616a8d8a846f0b5400f411989ba34a469c8d3b04d6186c234830e81f3046407c80eb22d6085428b411981f21cf475781191d1d04fe26d8e391c8204fc71f42359f4a3ab210ec26b01d5069687d8146832b353400c8d16815f376c00a8c1a803f172c00f40599c1a00445f0401f815e007c21682f5211e1dfc3988058803f016c00f9281028f2f140088dec8173295405c413186e60ba2090c26b1f59045e10c84ec82170b5c01340b99f16376a057c18d003e04dc16b81f4810f005461d405fa3660bfa02bce970ab60c0a00fc05f003e000c63c803d00be02e400f80030ac2015c215918f0572009c0578d0f1a2a3eac26e83910352021c3bb851e815f00f400186510cf603dc0578e0281ef00f41c89160815f463c013800306ba37da02bc05f0172007c001803d0ac2015c07b8d171c56263426e80ae81ef000c6f5803d043203da02bc05f0172007c001803d00ae088407bc0871bed015e70280571c5502560e182b3050e08fc04a40c9800637aa05cc7f7003d023e26f8eae80ff0d8c252407789ba137c770405389be3b9a00fc01f0ab60bd402981171259015e0d4815e80a7134c154401f8b96014c02f801f00ae01dc784875f0cba07946618cbb18f62ca462d407780fe04846b081e4803f014c02f8077003e330c65d8cc518f633040b384df0d35007e029807700be00f4047805b003e381c0858dfe803f02e40b3801f09be3c3478590170ece19747d98234803f1d5400f87491de6405c77840b99e06042c776408f807a023c05c8e06811f023c0b381e509be351478686992099023e01e80b91e0501de029805f00ee10b402d808f01ee321c63f8c85191224d426f80c916c903de02f813102ce03dc0fe81550d623e5c3a68755202e137c67c40f780be33dc07b8cf48263017c6728ce7028e338a047c08f023f079406ec4df1bf9023e01e808f03fa079426f80dd0d12082c11a40dd89563d12047d19b03c901de02f807700ff04c404784df19ce33dc7d18c8880ef00f42868077125a137c6b38d191ab6047c6b24077807a085c51e8ab10cb2193414386c30f32409c8f0892d04fe057c26f823f0386) (ReplayFast.packedGroup 6 0x16540488bc91a5e07ac76340578f7604b4179810902b6466c04d809700ae07f40b38015047a444a0adc12d05e608f40aacffd002a08dc61941098146138491c837702e2151c1ff40f9984e005401c8ffc81c307fc11b8ee104da32ca056d23905920f8c4c18026814702b417c84472332055409687550ebe2c643348f970e9219747de80a31d963a5c76d8ec11d6a059c8808201137a056c0348d330416084c1068407038e423c5e640a3815a466425787250eaa3e5c0aa812d05e6028c7648eb11d7e059c5028c27061a329c15882871b21028e8cc80ad16323ef43af865d0eaa3e5c0aa812d05e6028c182835b018e059c50280e102120bcc11e849c81c34664182835b077a100c083833b08b6437c117803f004d031e75980f90836008469840a3a3322c647de875f0cba1d547cb82f3033e031c0b38a0502121d547cb8167140a2c643d78fbd0ebe1b8432e874b05e6118c07089bd078e1f0c10580a3040201a4203908f035234da051c0a3194103867488eb92142293c0708eba82133a7c6199101137a34ec10582b1211e097c6ce40c79d663b4c231811f0f86031c65440ad865a466417980ad03b23b6a056d19902aa04b417981091d622f2423880ad02c6329a084d1990eae3d9c179819f047604247d782431dcd04265e38e9102123aea0cfd1990eaa3e5c0cf820f034e08741798243847a08da10ec2f31dca2f5411e8448834f0bcc74f8463061a069a107c20f11fa2c643d787550e9611c46598b69195e32c423180e101e9083e2388ca0833f3ae45e38e9103fa067a0aac317025a4664072820f020f25143aa821d1f2e0554083830482ab090c00a8a0524520552121cb5b18420e6c617420f81ca4664096820f179a0d0415d914e841f039409680d904860c141ad820f045f12741174243841e12bc07282c9045e090c1a08bd121de2e22121ca6f178508be1a08bd4843b2f2c76580ad185107ae10581ea81f33b4c07c8ca883d70c9c15141d9801a00cc11b8ec0825b037400e82f3058237746f882f3001a00cc09641a99a720386105917f0e6a17fc26b875d07a617740f584070c3203820d3c11f1841008617980208243051400e40f9807a03e208fc03921d504662ac825881ef00e40d340d9803e0872057c5570af101ee27191d080b70464057404d848620b200ecc7904ce375c0268def01b2016c072801d1bee069401e864d0cf203da00ec0e5007a0c141ad8df703520e440ec811f0e3e19e47ae807b045e00745cf411f860a0d6c01e90c303b10366072805b01b215441a281a50556079206cc0dd023e04846b480d900b6047c0908d6901ba2afc182412181ca0aec25d405b809a37bc02d81211bda1c340728b9f027f004c08640d9827e37b202dc0d909b2016c6fa8df901ca37ac2928b9f062e37ec49a8df281b30aa401e83190571016e6fe826f1bde01360908df11bae013416d805b07160af41e28251007a0e2c21080d8857b0aac128c3ed1bf503667058a591c4d016e6f58083009a0b6c27286270ab2016c155860b081e154c2f9405b8106016c22f912704c20dbc7f9894680b7189c272803d07160c1c1ac8a610e3e101c7ae847f1f51013609082bd0286375c6f5838b05f60e2c15e82fd01060484313805b009a37e45978ded0e1a0684323801309ea193c1688b9f080e34340468fa901ce0362026c083071637b432380131bf21c345cf84f50c9e101c0268d0c80b70aac238404d93723ea4026825100b50bf615e81210286375c6f582bd07160b8c17dcdf909d637ea171c2f305a6020a16dc38b007a03fc6fe42679be20486090826685a300f41c5807b0cf61c5411941218242015406e856e8243007c6f782bd0ac2048215ec0dd08e104866f682f701060e2c01e8a5902410ae625d892c856b02a44ba42b39f220d444b1834b22f900ee01d8d8c84df137c01e826e85532cec15440f9871603e2155c4d91be90aa61648026853f0d6c7c14291871600f41b78f750eb10a3601e838b08c6137c86e428983fa2002143c38b1361090686f82410f3d0a16350810484ff1f142f18fef0d29052e0f9814a84e7116c19d410584d6119c08242718f3e115c0b44207840e254a133c01f1bdd021e00c808684c711940134259840a194a12bd0a70b35091e1c4878a847f0ddc1824029807e00a211bc463025908760038e928387020c70741a3807230820bac0831bdd05ce04e80308287008c6ef40f989320f8c4da40e189f615c206bc30d1825034600987571ece0c2c824805e816b00e405a802681070f346fb4059885e2bea017c03918250086160802e8003008400180070002137c77384df0006016400881650b1e41640f986c30d821cd455d86dd007e00e47ce919504c20c9402b405980060162000c08300420004003820f0682000c072827117f1020e000820f035600860688001004206140038083041e09c2041c2f5193e0b0459d802680430084008803d01060346000820f01a2000418b81fd0042173c71c40d18042000418b8e3f05ea035c1a28e391c7638f40ba899a80b303945ea402181ca2ec2000c0f90006001c183800100b203447738019021a0f940b284df08c61d5407a84af16321cec3348f970426085c10687350f5e1ba450c806903f207ac0e0830f0bbe124420e87430cce273c07081430041034600c800301ca)) (q (ReplayFast.packedGroup 6 0x23c7208e391afa38c420a84650436198c1e9408b8116004c0e7400f8116003c0098096801f015c0c28e33001e015471b400f80ae001c68d818505e603f406c82d31c82106404582b3001e037c60c4097843e0d24045404f835238d2003c007009e015c07e818501b2025c0b08e36812f022c009810c80af015c6f580570006025a003c02101fa02d4071802101b20374085818d06ee0bcc00382d30376071c71a40b58042036406e8371021602d471b40e38116003c01080d901ba0ddc60c40b585d2108c05a40dda08e042c01083e3000e022c02a80271bae38dc01f846500220f42003c0e3000e015c0c240078116038c06e8011011e0144719814f191604fc0038e371c6a0454846414f81c6014404580dd0022023c719813f05aa38da09fc051021b036403b810c811f038c04780dd81ba01446eb408f81c6042c02880fd01c6042c028808b00220bcc16980011c8238d4047924f1c6d042e17c81e30309038e04b8deb000638c206cd00903d6466206bc5570b7245d42d4832f1375022e04580d7000637ac045805101af022c02b8096816b15840e883dc812b006400e408b81fa2ec404a8e37030a136471d808b1c6601dc0f88dd6812b03f417b84d91c7605740c2408b811638dc02a818481170c6471a8185068a38fc26c8e3b042215747208e3108220cb471c808b19162a9400e80df03b1022e7208411060e0bcc0458781058235f2045ce4107921cbc3c980e280ef0f8c1f581111c7d0116022808a805f014402b8dfd16323ef40178df11fc601a41f184131a1a00846f6807720a2060c6b48361182500be00e805705ee0084017892d061a07d2017c03f021600ba03bcded034a0d4c7c4405180ae01dc00180b51be2020c56083070096143400e80750ba61d5c58c8fbd00a237ec0e580950416085c7d48d0d080e1e040a740958eae3d744a3809512ed014658c86dd0eae3d7410c82bf08223eb482c8fe51eae11840288256812b02547ab40b58ac20bdc02b8003003a00846f6809b01ad01de001801d0ba606a403b813f1bee273420380211bea036407282f51bda06941b191d9016a289209fcdf501ca007401081a51f9201740174077800603945cf80d9003e00846f684b9027d015e26f84dd00ee000c02b81a91bee0364155855101ca37e40108ded034a073a02bc07700060aac02b80770006020c6f8816185ee05762b0830280af015c03b800302b5015e03b81eb0792000c041801d05f212e408681f5034a3de46fd862703f237cc02b8fcd02c2057468641f986620a5a0f5c0030555023e1a8841123e101de0f180dd003201dc26f8ebd07be088a03bc07705ea001c26f80211bfa000407281eb2332023c18d81cf233507de0108cd083df09940fc81ee83d7000c00c801100422f820f1c021011d076600a8c1881c7262c105821b01c6346a0e3c4591c8106a66f780031d79069e26f905081931c8c257872501923264648836718d9032613180c8833f39847368e5324fe324a064c723095e1c9406489df1cc90476391802703ee04720b8c42500e1058e0b180e702e6078c7c283b70739058e04e8163066205c40df8975033e43047c2419f83aa0a720b8c33102e23e1409c82dd05c20ba40cb83b5138905c614e81d5138a0cbc1bc4163813a05c40df82b112ea058c86d8f8482c7058c9134171816e0c3425b80ad827248240564163896e0b7c16282cd025a279c2d685bb0c1d0576073817282b700846f6414b82ca052c374415982723e140df839906f100ae3ab8f671eba3d5c0d0802a82ab103c1618ae2825b0b14864411587c60e2c8db41098082440a083c84b1166056444340fb83760b540ff40af885e02ba070c01f1d21016617b800d00b2045407040f9a22e05a2070c47300b103261c58bf2818f0e2c1c88f0e8163005c55d40ad858e0dea053c36501f5028e3098504810b0214651409b8072029a04cc0211945018604e8974806b308c01a8ca280af1574313805704163ea42d384070b5e270c185405782ba0e8c35d84070e9212c2011cea10043008402a818d004600840018dee8047008c064802080a701041b992508047008400182f300460bb404140238042000c02987bb004637e46fd8219082212543cc898b1be5014e010800305c5011e001801c8043011c15680b10042007c02b80dd00a63e0c1b8835b06520cec22684a908be00bc739405380a6008202bc0b10042011c1fc801f05e61eec02b8f8306e209cc160924a80af02c43dd809880a73e0c1de8056808f0184058802107f23e0c1b89239003e002402387bb00a60cec060844d021e12a2030c01d00421eec058806101320dcc7c14061816200843dd801d07f2014c0608099001201847c14099a332041a02bc37d1f05014e00f8272806f005401b8ffc80431eec09680a300ae08fc04c8053060a0d6c04d80ad00ee12bc3aa875f018e1c6408487490cba059c2629101004234b469a910d0611026e072894501ca01dc179809b058206ec117409b80ee038204cd1a301f1014e2708099060a0dc41ad823f015a055404d805302ce387493291d282ab08fc2708099031a0c141ad80ad095e1d7c06387190cba440408480211a5a3ebc69c410983fe0552056ce9f01f6308202bc0a30212015c03b8b191f7a02b40ad41098f7604b48d18ebf1d263b140b3839b1f46) (q (ReplayFast.packedGroup 6 0x94c0b4813a81df11d45aa810280db055c719402b800e01b401582f705e63a3c7498deb00063a7c0d38063004e0f8c1b040cd85be0332036c05100da00ac0978027021a00ac036812f004e03bc08a819b05ee12d208ac2f705ea3ac2077c2f71be1035e0b98a7d01b6035c14740bb85ee0bd4073817314f602ea036c06d05ee011c00e82f501de045408d8efd1dfe07b4786411b800e0bdc17982f5007a3fdc7748ef50ae63baa08ac2f705ea32dc65c8cc50402330a077c007003a03bc0bf806d1962001c00e80ef003200ac073821902f103be1798ca3000e01b400e82f305ea00f407684711e2103b600381aa81af03b412680da8147028c53e80bb8e62423a051c0e705e60bd492f844d08a6437c4a0406d80560bcc25b82f500da0b7416f82e10452028c104908f08520b3c2d385b90302497a051c02b00da08a4051806d05be0b8405d818100560bcc25b82f501ae03bc2c240d780da0b7c1708181005608a417984b705ea479492f40bb805601b411480d700da00ac11480a385ee0bcc25b80e701864794202406d8056028c08a811b022a028c023802b01760a0c150806c817700ac11380ed04a62a7406d406d81ce0bdc17984b7001612cc172820702560a9486b806d00e602ac20283790b7e10a41ca80ba8237039c4a98283044e04248f64115808e00ac08a811b05e60bd425980e702d2437c4ba87b7094602ac1bc8b310a09046e0159261000e009c01f804705ea101c3ab84af1ece04fc18587c8822b04ec051804705ee002c08a8283054e0a6c236811a822b0bcc01584b705ea089c07681090b5210a408a925c81df09f492f40a3805602a405181dd1481028e05482e70146011c01580ef026a05ec09640ef85ee03bc214846d0f7a250209ac0a9001601c417982f50fa102460038090825b0bcc17a800b03d201c41e187d10a9e0de2051c04700560bcc17a800b096606cc17380a903aa075c0ed803100e203bc3e883bd164a028c1bc41178fa201c208ac25302d10116003873a8057011401580cf05ee12dc17a877b008a092c1279029008a093c126810b806202ac174410985e60bd412d825d0b86170492e40cf85ee12dc17a806101c6180c2d4406184b609740b9402b85ee0bd421d82310056042c01582f7046234bc00382f705ea10ec0308d3d1a220864001894712ee355458c826104d607cc7de8325004d0186208812d116e000c1b4402b9a72001c17b823105ea10ec022802b00c23bf470a821702de000c45b8f2d022a05f407881728057001c17b82f305ea3c9c77f8f131c36085c7fb802b007a3372022c00705ee0bd4067843b046204240228d39022e3c9c77f82170055045e17a8ebb00c3104c45b82171d390116003806105ee033c022823105ea10ec179810b022e04b469e8d111a8e0864031830112ed04b620888b7043208046a24117800e042417b80cf05ea353c145802a82170bdc17a82210f9e22da084c2f7019e011411882f50876007408588b7022e04240968419082a3bda096c2f705ea316c0968d3e822f001c17a8115022e04d40a68411125a00f462f414d85ee34ba09ac007022e0bdc17a8419082a07946694115800e0bdc1798115026a33740bf8f12826b001c17982f508263c440bf8cda822b0bdc17a8d5318d2359c0f68d5682170bdc17a810b022a086410b81351aa631a44ee8d66822b0bdc17a811504422ce4145812d9a7a15cc6a2411585ee0bd477f8efd1e1a07b4661410b85ee0bcc17a849b0212085c09a8d5318d2359c0ca828c82130bdc17a8f251a85018600382f7004e0114179803f021a37c43228ea2808b011409c8045004e000c17b82f305ea042c0308083097a070a030c2f7096e12cc3159133226d01160238133008e018404e8193022a01140ea81970dc60ef40844115808e04541da81be822b011c030819305e60de40df410985e60de437140cf85ee0bcc25b82f50016045405680cf003a3e14099822b06f604243138163073a064c866410980160422067c0ad0016000c0678109825a042409687bc819f033c17b84b705ea1dea096c2f708d902b617b84b705ea02b2094c2f305ea04a409641158342053408a812d836e04b40d98f4f056904b617b84b705ea0b14316812d161216b20a6c1a105e60bd408a814d025304a40b18133013a064c4ba412985ee002c0d781b108da0a0c084c129244a04220a6c2f7096e0bd4001814d0106189c0d8822b06f5053617a8dee827f009c17b82f308ea0a044678d870c6a385a08ac02702160bdc1798051007e04347518d2f02be00646f8410d85020bdc23a82f308ca233c06e873c82170bdc17982f5007e3a4c7478d291bd63a44232801922f1040e4508851029a21c207ec0071fed038e127824d02e5037e12a825302e50376003905081b30bdc71b40b5800e11c2040c0812175025e003816c811f001c7c4407f800e1d5203ec007095d015e6508007011e09ac234803f00ae143400e8c8b006e3eb458b91070eb20c3c34f87ad04260e1c7f8827f0205015e01f8057012e0eb403e807f19e5025e0038c8b003a00fc02b8caf162e1c8404b90ef1fee07da04bc057198a462465f4037800e00da047c057196501f60a4807c8117001c52d4057808e322a007c92d000f003c02b800701b2061407e8d1b1c6a007c2a88e371c7e022c7198525062e) (ReplayFast.packedGroup 6 0x6e16b801b00ce03a410290df059218ea033c01b03e600147a7818b024a0824141895901e6078409882bb00c20ba41ad801d076a014c023811b191629548bb80670e3a024a029c2d70229006e15d806105ae00147a7801d008605a413880e905d20a0c00482b101e6078425983b50a5a006c02381148037322c52a801b0c8e01aa002c12f05ae040c0f9805d031604940218117020203d417483e300a60284202806f040a0d6c1da83bf000a046c0ba800307ae38ca08dc4e50a59040608b81030542129c080856d08a6090208cc0ad0285040686c82c90201045e16b81030542045623687bc820700b40928169020604bc8028bdb05d60b940cb811904f60452081c2c90f3e0b5c081411585ae11b43d041118f420a643de410d92ea0f043db410b9c6a38c468d86a91c8104263cf8103960e05a2080c37901e503d609e802d0d8903ce092804300de077c3db40f185e60b0406f40efa1de375a073cdd701ce0c5c71940e7802a01240758268818b04ac4f890c70189038e163822b049e092c0b440df816a322a003c0070371026e003809a8053001c01440db800e0a42068c00701a10366003816e80bf001c02f40d7800e42ba06ac0070841033e00390dc819b001c10a40cb800e03d2031c00700c5032600385a0818f001c7fe40c3800e442a060c007216102fe0038f64817b001c4bb40bb800e3e52056c0070eb502ae0038e728153001c58c40a3800e2c5a04ec0070d5d024e00383548113001c1ab407b800e0d6203ac0070bc901ce003894680e3001c504406d81d603f2032c00705b1018600582b08063001c3af402d80160c32015c00b0019006e64582f5074a019c442400b896600b400d802b00ea019401580751efe039c036802b00ea002c01882271efd00c6036800b021200c425b8a970b51002e01880a9005a01b4316800b0506081c09589530182404c23c8072806300b4259801b00c214b403682f3096e0bd41e18071012600c419986611322113412685a880e300b4259801b00c214b422d816a80c300b4036862d005601d400581b303aa0224054807108b60bc2015c06d003600b401582f70092322c04e8f8500f604bc0308627014611d45aa87ec80c301ec016801b1f0a06bc04e84b30a52018407180d502e6024c0c04061896600b400d852900f604bc7c281b100da12dc2d685a70c3a0184264899102e5028e013850d05ee0bcc3138523050211d45aa80ab119d01ee016801b1f0a06c403682f7096e0bd4067822b06f6189c094920880db00ac17b82f500da346c21d82311a1622dc03d8e47043639a203dc0071c62106c8c0406d817601ec03680a3059e039c17b82f5066210cc06d822d049605a451b4093899a00c2044c2cd036602a419c407b9efe01b600d802d0966019642d8530803701b400d806501ce0222032c01b00da0194016802b009201ec03a809d073202b40658092815b009c28682f705e62a0c313847505022d5446787ed0157247439e8e6b1ea6376401f838081270bcc25b82f5096614ac2d284c90cc101ee00d806d20b6498200dc06d015a01b4032802d0a1a00ac17b82f50092006c21d82311a16222c09b8075013a01ea044c0d715022502036c18f00d901ee17b82f50876342c3f488b7038a024c15b81ad0cfd01b6036813312ea01ec0c980f101be05a203dc06d00ca04cc097802d05e60562036c2f5001604942c4806e80cb0bd400582cb031e02247a79231073d00b6015802d01ce03cc68d8065013a01b416581b503aa25d409c406d85ee12dc17a84b31f0a0e7421a83b5037e02b4904913308de342c2fd8b55121d019617a801d19160e940db80650032019c06c8885233a01ae0de8e6480cf0e2c1c88e6480cb06dc17a83a519160bcc2bd80c7110900b617a806b013a0e9401582f71916007405480ab019203341798049003600b419984bf00ca01ec1ad8067017e03040f983e306f210142738565040e15f42bf828309a20abc299806d017a061c0e480c3147203bc40d8933106e0504122863d052605da077c2f7052a0cd441987f91c6e192c5078696818720ac19a88f8817b322c8bb810080db0bd41d28c8b003a0bcc4348739018d01960c58065017e03040f983e300d901ee03580c905ea027401683a500560bdc645801d019a002c3db8073004e01ec86b80bd022211d41408b55119e23bc7358a38817b0bcc08e407b85ee0bcc05e840500f6406c08e407b85ee03ba035c0c9019a0bcc17a800b006201ac0c087d1154101ae06680c900623be4035802b05ee0bcc00584b30092006c26780c300de01c40b881250326140c202860b08ea01ea061c031019a032477c847900d501ee17b815516aa2474490881312de1fb2035c03100560bdc17984b705ea002c024801b21be030486b80c302060cbc267858100f601ac53b847516aa24744908813120621c43f681cd0766042a03dc2f7001601240b8807b08ea2d5446f891d1242204c48187ed075e074c085c249088a1c12081c191022d032606682f5094e0e7406484530062437c226833103022a444a040c980560bdc17982f5096602a404e84530662437c06089fd019104062bd8e59018e1a1a066c103019a040416f810b049625b409e410ba052040e066810302030b7c7c280df01c60bbc0b4893e8193040403385070192067a081c2df0216)))) (q (q (ReplayFast.packedGroup 6 0x3a3a006c0210003003400b801115a2012c71d80011c86005400dc0a91f7a3f8c24e80ff00d211f424783a9087e1bfc3948b15001d005600a8017801238dc7188d7d002e02a401f8284802f390c013802908ca003471d8e3300ee02b200ac00501d500460048e36801b002400b8e3d002a004c0068e331c6e01f4392824706ce30646be82ad00c245dc0088508802f002400a8e37001a38cc03e8725002e390c00d82ad028a30646be836b0181006e00480131c6e322c06a833d1c81005e0048015002638dc0068e3308c607b408f803719150056004801b1c6e005c60c801509ce446c0068e3301ee390c1a28e3f013a07f4718401b802e30640738e391c7a139c88d84f6802f0034719807d00ba322c01e831914de2ec2006c009001a306471b80dd01d1003617c805b00190046008807a802737bc0098c25002a006a009ce350042005c0098e08802f005c048401380fa00740168ba5002600140598d6e804b001c6134023804207d200fc009004238da00bc0d71d41002600480b5003d002600f80390056002402b8c6f002e001413c4017814200e4019801f005600c435c805718de28645b4806117f6005c062401f81c2007c019802300a200944d283e3085e007c027803901421dfc75c81fd024d00960158033008e009201cc009003e3ad4015800919560284019803d0012036c2af8e9701da3b62019c01f1c6a037c015c0b7005600cc01c8c13002e056a01cc0b7005600ec01c80c6807700841f74039816e0b540dd4033801237d405b80091856005401c8092805702dc01982f7058235f471881491c7e00ac0778054806b00b45ea4033801238ec71980171831009600f8ebb004a37ba015c0091c75005e00b800d86da023a004c00d01c200243d3801f1c6a37bc750801900fa009475d855f019a196461280b71949009605486dd00a2007c10c8f9d00ca032c3e48eb901722f1a006c0a1001a01f438c802504663282012c00d04720034012800901623a3a006c0250012003401583470ab6157c75580531d5900ae03580fc801b0094004802b001a012c0b380d9008a00c403f82130af61ae43a4801900c6022c9298153098e10fc0e0804c805700ac0068ecd007632a2012c0091c6238cc03e8719004a00d471e8a93191500963d38e4301521b740f7807f0e9201f43c880310d7219cc273850d09c200cc5d8802501a21dc471c855b06b60892019c08100d9002600f8009004238d2004c02101be1e9c00480331c860b546be8469053e02aa01bc2ad183100d601a800d85aa016404182f7001a00cc020802700be052401b405f81da021c007405980b2020c16a8051134a0f8c217802100ce0bdc186877f006f00dc02f406780c6363202fc0030a2e02ec617405980a2269402c83f91c65016602889a507c60bdc02f8017061a3062015c035010600ac00c806b018d00ee1c98070806b0f3471e402b8106016401a803b1c662ec41568011005500ee02c808300de00845e2816500763aac0fe80668077000c0b28051015e0234756403581be026402c80df00de0084063803b000a00d2037c021028d01661968e3300de01440418003004215ec03c873d00b208d203cc06f0042020c030803501da014400180591d5901be037802d010600841f7809e80df0cb4719406b80660292028c06b003e38d46f7805123c603b475d855f0136008a028c01f00a2033c06480050f9101ae050806b00de03ac03c8c1880df01ac0718081176101ae0678089042e00bc03280511dca01ac01080a900fa02f40138eab0d1e01bc0f980f9185d016e02d809481c7033c05080e30022003c075803f01d300146be40e3842e032c017405580aa390a067cd1b019e008469540cf814203f40a8803f0121031617b8021058202d465140b985ee00341fd8189021e27c204dc01f0136309204fc0d3018d022604f81490312001422f81f5000a007c17b82c101f619440678721011202e41b28ca307163a8205cc01f184a0e2c5fd409f813e009c06b80a08163006401f80c68143007c6eb802f1bdd027e0a48ded0292009c7198e8f1a56000c0358eae8127031c71d4091800a009a046c2190121013610c804c80b702e4016805a810300b406f407b800a2d6203cc015001d01be01c80b08097012c00f847680d709ac0644067930a01fa017c02f1bd5014e10c80648003000400180511bd5010e37e800e80030014000805b005703ac007401ba3c6003a000c52500360084090802b000238d2015c0211c61006e01080f0800b006c002811280370b5c00d827108da044400dc02b025e0b5c002810d00360ba41388125057607cc091845f01c6010c1f1845522ba0464001810a80870b5c0718005021a1edc17482c906f20494015809f005a0aec13881f3024625d486f845d213a0204158915d0216000c25c810680570b2400287b7021a0ba4138804306f215b492d802b03f5006e02982c90035014e002810d04e20ba200dc01b0f4209dc13a8005021a1edc4ba8053050608240f3819906f1014e00282eb03f6002c19f401b824a0014086809f05d2114c2a04005800a0b74170819700a609dc27182cf0592006c2ac8a4880370b7c16e82d704120422002c005027a001416b81250086018415d801b053603143d0845f08da011c6458e3522ee0e2c03d871f0cf201e404689d900dd) (ReplayFast.packedGroup 3 0x3634000800301461eb401886e11d5e3a3c388828900e601d4755820b0c322b5200ac0010006004401886a50032001401380c3002a00b46598ca121c2041200ac0010006005400b8bd4802b005400bc03f012d00560518721009629ac01f8f6d003500460048ea3001200640188011179200b4002874e802300c435c807d02960002005c00900163b1c03e8ea3003200445e4802d0cb2329a008c009000200c432e816520b23a4a005c0010006002c7578ee7003201f474f8659043232cc06580348017002c0d380908017012475680a91f7a00440058085007a07b403480ff1422004a008c001006219745e2816520b2)) (q (ReplayFast.packedGroup 2 0x85c09781508007003c00580050002000c5ad80a717a9002e00080050016004400281a28023003c0008005002202a40728013037607fc097815108263f3410b820280230004002800a801f007c0048ea3000a0092005c023001d001600080210022002c0008003002a3abc05480051f7a3634233819d080e) (q (ReplayFast.packedGroup 1 0x304c1b280be800b00240008df08007000c0008dec800700040108dd680030034000800501a6002c0214001800a00040018007184203f40ff81bb0196) (ReplayFast.packedGroup 0 0x18013000200bc6eb4003800a000c0008dd7003a0d7c02e8d690046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34702 : (runProg 6 (evenMask 217) (s34702,get4 s34702 0) p34702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h79 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s34702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4070,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1330 u10 10),Z5697,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2178 74),Z6925,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3179,(R (R Z7516 u82 82) u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u79 Z334 79),Z4386,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6056 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7090 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3393,(R Z7626 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R (R Z640 u9 9) u15 15),Z4654,(R (R Z640 u9 9) u15 15),(R (R Z640 u9 9) u15 15)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6473 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2780,Z7298,Z2780,Z2780⟩,⟨Z3619,(R Z7721 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5338,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1976 u110 110),Z6773,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2993 u114 114),(R Z7414 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3830⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4138,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1380,Z5794,Z1380,Z1380⟩,⟨Z2218,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2218,Z2218⟩,⟨Z3234,(R Z7553 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z383,Z4452,Z383,Z383⟩,⟨(R u96 Z1556 96),(R Z6252 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3446,(R (R Z7643 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z695,Z4700,Z695,Z695⟩,⟨(R u100 Z1853 100),(R Z6528 u89 89),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2821,(R Z7326 u83 83),Z2821,Z2821⟩,⟨Z3665,Z7766,Z3665,Z3665⟩⟩,⟨⟨Z1148,Z5477,Z1148,Z1148⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z6795 u82 82) u89 89),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3041,(R Z7435 u89 89),Z3041,Z3041⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4266,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1425 32),Z5852,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z7006,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4509,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 (R u79 Z1601 79) 96),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨Z2646,(R Z7125 u89 89),Z2646,Z2646⟩,⟨Z3503,(R (R Z7668 u21 21) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4738,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u37 Z1874 37),Z6656,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2865,(R Z7349 u89 89),Z2865,Z2865⟩,⟨Z3719,Z7838,Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1203 32),Z5529,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z6817 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3087,Z7469,Z3087,Z3087⟩,Z3880⟩⟩,⟨⟨⟨Z282,Z4326,Z282,Z282⟩,⟨Z1466,Z5942,Z1466,Z1466⟩,⟨(R u37 Z2306 37),Z7062,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3333,(R Z7598 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R Z588 u10 10),Z4606,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1645 96),(R Z6444 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2708 113),Z7159,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3561,(R (R Z7684 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨Z989,Z4999,Z989,Z989⟩,⟨(R u37 Z1929 37),Z6729,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u113 Z2936 113),Z7394,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3793⟩,⟨⟨(R u96 Z1242 96),Z5580,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2135 u73 73),Z6847,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3128 u57 57),(R (R Z7495 u82 82) u83 83),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4086,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5707,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2191,(R (R Z6934 u21 21) u85 85),Z2191,Z2191⟩,⟨Z3184,(R Z7522 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z346 79),Z4398,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1521 32),Z6092,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),(R Z7094 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3422,(R Z7630 u83 83),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z647 79),Z4666,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R (R Z6481 u21 21) u85 85),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51)⟩,⟨(R Z2785 u114 114),Z7306,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3635,(R Z7729 u89 89),Z3635,Z3635⟩⟩,⟨⟨(R Z1041 u82 82),Z5371,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1989 37),(R (R Z6781 u21 21) u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2998 u114 114),(R Z7422 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3843⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4158,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1405,Z5812,Z1405,Z1405⟩,⟨Z2225,(R (R Z6976 u21 21) u85 85),Z2225,Z2225⟩,⟨Z3250,(R Z7560 u82 82),Z3250,Z3250⟩⟩,⟨⟨Z391,Z4466,Z391,Z391⟩,⟨(R u96 Z1560 96),Z6288,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2482 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,(R (R Z7648 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z705,Z4714,Z705,Z705⟩,⟨(R u100 Z1858 100),Z6556,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2834 u115 115),(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3672,Z7782,Z3672,Z3672⟩⟩,⟨⟨Z1167,Z5484,Z1167,Z1167⟩,⟨(R u48 Z2032 48),(R Z6801 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u115 115),(R Z7440 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3866⟩⟩,⟨⟨⟨Z247,Z4286,Z247,Z247⟩,⟨(R u32 Z1432 32),Z5861,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z7025,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,(R (R Z7582 u83 83) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z522,Z4522,Z522,Z522⟩,⟨(R u96 Z1605 96),(R Z6380 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u100 Z2671 100),Z7131,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3510,(R (R Z7672 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4796,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 Z1881 37),Z6672,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2870,Z7356,Z2870,Z2870⟩,⟨Z3759,Z7847,Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1212 32),Z5537,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,(R (R Z6822 u21 21) u85 85),Z2083,Z2083⟩,⟨Z3094,Z7476,Z3094,Z3094⟩,Z3884⟩⟩,⟨⟨⟨Z289,Z4340,Z289,Z289⟩,⟨Z1479,(R (R Z5981 u21 21) u85 85),Z1479,Z1479⟩,⟨(R u37 Z2315 37),Z7066,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3351,(R Z7603 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z594 74),Z4620,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1651 96),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2742,Z7163,Z2742,Z2742⟩,⟨Z3572,(R Z7688 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z996,Z5055,Z996,Z996⟩,⟨(R u37 Z1933 37),(R (R Z6736 u21 21) u85 85),(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨Z2959,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2959,Z2959⟩,Z3810⟩,⟨⟨Z1250,Z5586,Z1250,Z1250⟩,⟨Z2141,Z6869,Z2141,Z2141⟩,⟨Z3133,(R (R Z7500 u82 82) u83 83),Z3133,Z3133⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1369,Z5742,Z1369,Z1369⟩,⟨Z2203,(R (R Z6946 u82 82) u83 83),Z2203,Z2203⟩,⟨(R Z3205 u110 110),(R Z7533 u82 82),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z366,Z4410,Z366,Z366⟩,⟨(R u32 Z1532 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),(R Z7098 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3428,Z3428⟩⟩,⟨⟨Z654,Z4678,Z654,Z654⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6488 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2791,(R Z7311 u82 82),Z2791,Z2791⟩,⟨Z3642,Z7739,Z3642,Z3642⟩⟩,⟨⟨Z1137,Z5411,Z1137,Z1137⟩,⟨(R u37 Z1993 37),Z6786,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z3009,(R (R Z7427 u21 21) u85 85),Z3009,Z3009⟩,Z3850⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4178,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5816,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2235,(R (R Z6980 u21 21) u85 85),Z2235,Z2235⟩,⟨(R Z3260 u111 111),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z403 u80 80),Z4486,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1573 32),(R (R Z6304 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2515 113),(R (R Z7116 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R (R Z7653 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z762 79),Z4722,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R u100 Z1864 100),Z6580,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2839 u115 115),(R (R Z7337 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3701,Z7794,Z3701,Z3701⟩⟩,⟨⟨Z1194,Z5506,Z1194,Z1194⟩,⟨(R u48 Z2045 48),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3054,Z7447,Z3054,Z3054⟩,Z3872⟩⟩,⟨⟨⟨Z263,Z4296,Z263,Z263⟩,⟨(R u96 Z1446 96),Z5866,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z7032,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3321,(R (R Z7587 u83 83) u89 89),Z3321,Z3321⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4538,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7136,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3536,(R (R Z7676 u21 21) u85 85),Z3536,Z3536⟩⟩,⟨⟨Z904,Z4900,Z904,Z904⟩,⟨(R u37 Z1891 37),Z6693,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2887,Z7364,Z2887,Z2887⟩,Z3763⟩,⟨⟨(R u32 Z1219 32),Z5564,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6826 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3104,Z7482,Z3104,Z3104⟩,Z3978⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4352,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1489,Z6008,Z1489,Z1489⟩,⟨(R (R Z2344 u110 110) u111 111),Z7076,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3357,(R Z7616 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z605 74),Z4633,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R (R Z6457 u21 21) u85 85),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2749,Z7168,Z2749,Z2749⟩,⟨Z3594,(R Z7694 u89 89),Z3594,Z3594⟩⟩,⟨⟨Z1002,Z5158,Z1002,Z1002⟩,⟨Z1962,Z6742,Z1962,Z1962⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7404 u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3821⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5649,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2162 u10 10),Z6877,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3152,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3152,Z3152⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1375,Z5749,Z1375,Z1375⟩,⟨Z2209,(R (R (R Z6959 u21 21) u83 83) u85 85),Z2209,Z2209⟩,⟨Z3211,(R Z7546 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z378,Z4434,Z378,Z378⟩,⟨(R u96 Z1546 96),Z6160,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2458 48),(R Z7103 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3436,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z664,Z4692,Z664,Z664⟩,⟨(R u100 Z1848 100),(R Z6508 u89 89),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2802,(R Z7319 u82 82),Z2802,Z2802⟩,⟨Z3649,Z7757,Z3649,Z3649⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5453,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2013,Z6790,Z2013,Z2013⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7431 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3856⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4254,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1418 32),Z5833,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2240 u111 111),Z6996,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z498 74),Z4494,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1579 32),Z6333,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2519 113),(R Z7121 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R (R Z7657 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z4728,(R (R (R u79 Z773 79) u80 80) u111 111),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨(R u100 Z1868 100),Z6632,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2853,(R (R Z7341 u21 21) u85 85),Z2853,Z2853⟩,⟨Z3708,Z7833,Z3708,Z3708⟩⟩,⟨⟨(R Z1198 u85 85),Z5524,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2064 112),(R Z6813 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3080,Z7455,Z3080,Z3080⟩,Z3876⟩⟩,⟨⟨⟨Z275,Z4310,Z275,Z275⟩,⟨(R u96 Z1456 96),Z5871,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R Z7056 u21 21) u85 85),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3326,(R Z7593 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z557 79),Z4590,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1636 32),(R Z6424 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 (R u37 Z2687 37) 49),Z7142,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,⟨Z3555,(R (R Z7680 u21 21) u85 85),Z3555,Z3555⟩⟩,⟨⟨Z941,Z4916,Z941,Z941⟩,⟨(R u37 (R Z1897 u33 33) 37),(R Z6718 u83 83),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u113 Z2924 113),Z7386,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3769⟩,⟨⟨(R u96 Z1235 96),Z5576,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,(R Z6833 u89 89),Z2121,Z2121⟩,⟨Z3115,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3115,Z3115⟩,Z3994⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u15 15),Z4366,(R (R Z322 u3 3) u15 15),(R (R Z322 u3 3) u15 15)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6028,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3384,(R Z7620 u83 83),Z3384,Z3384⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1712,(R (R Z6468 u21 21) u85 85),Z1712,Z1712⟩,⟨(R Z2759 u50 50),Z7172,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3615,(R Z7701 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1015,Z5191,Z1015,Z1015⟩,⟨(R (R Z1971 u101 101) u110 110),Z6746,(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,⟨Z2984,(R Z7408 u82 82),Z2984,Z2984⟩,Z3826⟩,⟨⟨Z1312,Z5679,Z1312,Z1312⟩,⟨(R u74 Z2171 74),Z6883,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3156,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3156,Z3156⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4074,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1333 u10 10),Z5701,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2182 74),Z6927,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3180,(R (R Z7518 u82 82) u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u79 Z335 79),Z4390,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6064,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R Z7091 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R Z7627 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R Z643 u9 9),Z4656,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u100 Z1749 100),(R (R Z6476 u21 21) u85 85),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2781 u114 114),Z7301,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3620,(R Z7722 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5339,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1977,Z6777,Z1977,Z1977⟩,⟨(R Z2994 u114 114),(R Z7416 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4142,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1383,Z5800,Z1383,Z1383⟩,⟨Z2219,(R (R Z6972 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3235,(R Z7555 u82 82),Z3235,Z3235⟩⟩,⟨⟨Z385,Z4454,Z385,Z385⟩,⟨(R u96 Z1557 96),Z6256,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2465 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3447,(R (R Z7645 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R Z697 u10 10),Z4702,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1854 100),(R Z6532 u89 89),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2822,(R Z7327 u83 83),Z2822,Z2822⟩,⟨Z3666,Z7768,Z3666,Z3666⟩⟩,⟨⟨Z1155,Z5478,Z1155,Z1155⟩,⟨(R Z2028 u111 111),(R Z6796 u82 82),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3044,(R Z7437 u89 89),Z3044,Z3044⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4270,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1426 32),Z5855,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z7017,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7577 u21 21) u83 83) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4510,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1602 96),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7126 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3505,(R (R Z7669 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4744,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u37 Z1875 37),Z6664,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2866,(R Z7351 u89 89),Z2866,Z2866⟩,⟨Z3724,Z7841,Z3724,Z3724⟩⟩,⟨⟨(R u32 Z1206 32),Z5530,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3088,Z7471,Z3088,Z3088⟩,Z3881⟩⟩,⟨⟨⟨Z283,Z4334,Z283,Z283⟩,⟨Z1472,Z5956,Z1472,Z1472⟩,⟨(R u37 Z2312 37),Z7063,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3335,(R Z7600 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z590,Z4610,Z590,Z590⟩,⟨(R u96 Z1647 96),(R Z6448 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2712 113),Z7160,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3563,(R (R Z7685 u21 21) u85 85),Z3563,Z3563⟩⟩,⟨⟨Z990,Z5001,Z990,Z990⟩,⟨(R u37 Z1930 37),Z6732,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R Z2942 u89 89),Z7395,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3794⟩,⟨⟨(R u96 Z1244 96),Z5581,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z6851,Z2136,Z2136⟩,⟨(R Z3130 u57 57),(R (R Z7496 u82 82) u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1360,Z5728,Z1360,Z1360⟩,⟨Z2200,Z6940,Z2200,Z2200⟩,⟨Z3189,(R Z7529 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R Z349 u67 67),Z4400,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1523 32),Z6096,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3424,(R Z7631 u83 83),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z648 79),Z4670,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),(R (R Z6483 u21 21) u85 85),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51)⟩,⟨(R Z2786 u114 114),(R (R Z7307 u82 82) u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3637,(R Z7731 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z1095,Z5372,Z1095,Z1095⟩,⟨(R u37 Z1990 37),(R Z6782 u89 89),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2999,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2999,Z2999⟩,Z3847⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4160,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5813,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2229,(R (R Z6977 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3252,(R Z7562 u82 82),Z3252,Z3252⟩⟩,⟨⟨Z392,Z4470,Z392,Z392⟩,⟨(R u96 Z1561 96),Z6292,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2484 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R (R Z7649 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u74 Z714 74),Z4718,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u100 Z1859 100),Z6560,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2835 u115 115),(R (R Z7333 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3675,Z7784,Z3675,Z3675⟩⟩,⟨⟨(R Z1172 u21 21),Z5499,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2038 48),(R Z6802 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3050 u115 115),(R Z7441 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3868⟩⟩,⟨⟨⟨Z257,Z4288,Z257,Z257⟩,⟨(R u96 Z1440 96),Z5862,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z7027,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,(R (R Z7583 u83 83) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u15 15),Z4530,(R (R (R Z533 u3 3) u9 9) u15 15),(R (R (R Z533 u3 3) u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1606 79) 96),(R Z6392 u82 82),(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨Z2672,Z7132,Z2672,Z2672⟩,⟨Z3528,(R (R Z7673 u21 21) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4804,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u37 Z1885 37),Z6680,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2872,Z7358,Z2872,Z2872⟩,⟨Z3760,Z7848,Z3760,Z3760⟩⟩,⟨⟨(R u32 Z1215 32),Z5561,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R (R Z6823 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3099,Z7478,Z3099,Z3099⟩,Z3886⟩⟩,⟨⟨⟨Z293,Z4342,Z293,Z293⟩,⟨Z1485,(R (R Z5983 u21 21) u85 85),Z1485,Z1485⟩,⟨Z2340,Z7067,Z2340,Z2340⟩,⟨Z3352,(R Z7604 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z595 74),Z4626,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1652 96),(R (R Z6453 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2743,Z7164,Z2743,Z2743⟩,⟨Z3575,(R Z7690 u89 89),Z3575,Z3575⟩⟩,⟨⟨Z998,Z5056,Z998,Z998⟩,⟨(R u37 Z1934 37),(R Z6737 u89 89),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2962,(R (R Z7400 u82 82) u89 89),Z2962,Z2962⟩,Z3813⟩,⟨⟨Z1255,Z5597,Z1255,Z1255⟩,⟨Z2144,Z6870,Z2144,Z2144⟩,⟨Z3134,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3134,Z3134⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1371,Z5743,Z1371,Z1371⟩,⟨Z2204,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2204,Z2204⟩,⟨(R Z3207 u110 110),(R Z7534 u82 82),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z374,Z4418,Z374,Z374⟩,⟨(R u32 Z1533 32),Z6136,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R Z7100 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z658 79),Z4682,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1845 100),(R (R Z6489 u21 21) u85 85),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2795,(R Z7314 u82 82),Z2795,Z2795⟩,⟨Z3644,Z7752,Z3644,Z3644⟩⟩,⟨⟨Z1141,Z5414,Z1141,Z1141⟩,⟨Z1996,Z6787,Z1996,Z1996⟩,⟨Z3018,(R (R Z7428 u21 21) u85 85),Z3018,Z3018⟩,Z3852⟩⟩,⟨⟨⟨Z194,Z4180,Z194,Z194⟩,⟨(R (R Z1412 u83 83) u89 89),Z5819,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2236 u111 111),(R (R Z6981 u21 21) u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3261 u111 111),(R (R (R Z7568 u21 21) u83 83) u85 85),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z404 u80 80),Z4488,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1574 32),(R Z6305 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2516 113),(R (R Z7117 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R (R Z7654 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z764 79),Z4724,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u100 Z1865 100),Z6584,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2840,(R (R Z7338 u21 21) u85 85),Z2840,Z2840⟩,⟨Z3703,Z7795,Z3703,Z3703⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5507,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,Z7448,Z3075,Z3075⟩,Z3873⟩⟩,⟨⟨⟨Z267,Z4298,Z267,Z267⟩,⟨(R u96 Z1450 96),Z5867,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z7053,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3322,(R Z7590 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),Z4542,(R (R (R Z538 u3 3) u9 9) u15 15),(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨(R u32 Z1632 32),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2681,Z7138,Z2681,Z2681⟩,⟨Z3540,(R (R Z7677 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R Z906 u50 50),Z4902,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6708,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2891,Z7368,Z2891,Z2891⟩,Z3764⟩,⟨⟨(R u32 Z1221 32),Z5565,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6827 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3105,Z7485,Z3105,Z3105⟩,Z3980⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4354,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1490 u21 21),Z6012,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),Z7077,(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3359,(R Z7617 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z606 74),Z4634,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6459 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,Z7169,Z2750,Z2750⟩,⟨Z3596,(R Z7695 u89 89),Z3596,Z3596⟩⟩,⟨⟨Z1004,Z5163,Z1004,Z1004⟩,⟨Z1963,Z6743,Z1963,Z1963⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7405 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3823⟩,⟨⟨Z1307,Z5651,Z1307,Z1307⟩,⟨Z2164,Z6878,Z2164,Z2164⟩,⟨Z3153,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3153,Z3153⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨Z1376,Z5750,Z1376,Z1376⟩,⟨Z2212,(R Z6961 u83 83),Z2212,Z2212⟩,⟨Z3222,(R Z7550 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z379,Z4438,Z379,Z379⟩,⟨(R u96 Z1547 96),Z6164,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2459 48),(R Z7104 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3437,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R Z669 u73 73),Z4694,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u100 Z1850 100),(R Z6512 u89 89),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2807,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2807,Z2807⟩,⟨Z3651,Z7761,Z3651,Z3651⟩⟩,⟨⟨(R Z1145 u85 85),Z5455,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2022,Z6792,Z2022,Z2022⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7432 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4258,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1419 32),Z5836,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u111 111),Z6999,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7573 u21 21) u83 83) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z501 74),Z4498,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1581 32),Z6348,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2520 113),(R Z7122 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,(R (R Z7658 u21 21) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z4730,(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R u100 Z1869 100),Z6636,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2861,(R (R Z7342 u21 21) u85 85),Z2861,Z2861⟩,⟨Z3710,Z7835,Z3710,Z3710⟩⟩,⟨⟨(R Z1199 u83 83),Z5525,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2065 112),(R Z6814 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3081,Z7458,Z3081,Z3081⟩,Z3877⟩⟩,⟨⟨⟨Z276,Z4314,Z276,Z276⟩,⟨(R u96 Z1457 96),Z5872,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z7057 u89 89),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3327,(R Z7594 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4598,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),(R Z6428 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 Z2692 49),Z7143,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3557,(R (R Z7681 u21 21) u85 85),Z3557,Z3557⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4918,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1924,(R (R Z6719 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u113 Z2927 113),Z7387,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3771⟩,⟨⟨(R u96 Z1236 96),Z5577,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2131 u73 73),(R Z6835 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3121,(R (R Z7491 u82 82) u83 83),Z3121,Z3121⟩,Z3998⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4370,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6040,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3385,(R Z7621 u83 83),Z3385,Z3385⟩⟩,⟨⟨Z628,Z4645,Z628,Z628⟩,⟨Z1730,(R (R Z6469 u21 21) u85 85),Z1730,Z1730⟩,⟨Z2768,(R Z7293 u82 82),Z2768,Z2768⟩,⟨Z3616,(R Z7702 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z1034,Z5192,Z1034,Z1034⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z6765 u82 82),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z2985,(R Z7410 u82 82),Z2985,Z2985⟩,Z3827⟩,⟨⟨Z1314,Z5686,Z1314,Z1314⟩,⟨(R u74 Z2172 74),(R (R Z6889 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3157,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3157,Z3157⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4078,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u74 Z1349 74),Z5704,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2183 u110 110),Z6930,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3181,(R (R Z7520 u82 82) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z336,Z4392,Z336,Z336⟩,⟨Z1519,Z6076,Z1519,Z1519⟩,⟨(R u48 Z2363 48),(R Z7092 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,(R Z7628 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R (R Z644 u9 9) u15 15),Z4662,(R (R Z644 u9 9) u15 15),(R (R Z644 u9 9) u15 15)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6477 u21 21) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R Z2782 u114 114),Z7303,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3632,(R Z7725 u89 89),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5362,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u37 Z1978 37),Z6778,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R Z2996 u114 114),(R Z7417 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4146,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1385,Z5807,Z1385,Z1385⟩,⟨Z2223,(R (R Z6973 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3236,(R Z7556 u82 82),Z3236,Z3236⟩⟩,⟨⟨Z386,Z4458,Z386,Z386⟩,⟨(R u96 Z1558 96),Z6268,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3449,(R (R Z7646 u21 21) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R u74 Z702 74),Z4706,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u100 Z1856 100),Z6536,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2827,(R Z7330 u83 83),Z2827,Z2827⟩,⟨Z3668,Z7776,Z3668,Z3668⟩⟩,⟨⟨Z1165,Z5479,Z1165,Z1165⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z6797 u82 82),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R Z3046 u115 115),(R Z7438 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4278,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1430 32),Z5856,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),Z7022,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7578 u83 83) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4512,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1603 96),(R (R Z6360 u82 82) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z7127 u89 89),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3506,(R (R Z7670 u21 21) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z830,Z4748,Z830,Z830⟩,⟨(R u37 Z1879 37),Z6665,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2867,(R Z7352 u89 89),Z2867,Z2867⟩,⟨Z3756,Z7842,Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1209 32),Z5531,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R (R Z6819 u21 21) u85 85),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3092,Z7473,Z3092,Z3092⟩,Z3882⟩⟩,⟨⟨⟨Z287,Z4336,Z287,Z287⟩,⟨Z1473,(R Z5976 u82 82),Z1473,Z1473⟩,⟨(R u37 Z2313 37),Z7064,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3337,(R Z7601 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R Z591 u10 10),Z4614,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1648 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2718 113),Z7161,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3564,(R (R Z7686 u21 21) u85 85),Z3564,Z3564⟩⟩,⟨⟨Z992,Z5046,Z992,Z992⟩,⟨(R u37 Z1931 37),(R Z6734 u82 82),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2946,Z7396,Z2946,Z2946⟩,Z3799⟩,⟨⟨(R u96 Z1245 96),Z5582,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2138,Z6852,Z2138,Z2138⟩,⟨(R Z3131 u57 57),(R (R Z7497 u82 82) u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4094,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1362,Z5738,Z1362,Z1362⟩,⟨Z2201,Z6941,Z2201,Z2201⟩,⟨Z3191,(R Z7530 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z353,Z4402,Z353,Z353⟩,⟨(R u32 Z1530 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3425,(R Z7632 u83 83),Z3425,Z3425⟩⟩,⟨⟨Z652,Z4674,Z652,Z652⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6484 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2787,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2787,Z2787⟩,⟨Z3639,(R Z7732 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z1114,Z5389,Z1114,Z1114⟩,⟨(R u37 Z1991 37),Z6783,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z3005,(R (R Z7424 u21 21) u85 85),Z3005,Z3005⟩,Z3848⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4166,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5814,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2230,(R (R Z6978 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3255,(R Z7565 u82 82),Z3255,Z3255⟩⟩,⟨⟨Z398,Z4478,Z398,Z398⟩,⟨Z1570,(R (R Z6301 u21 21) u85 85),Z1570,Z1570⟩,⟨(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R (R Z7114 u21 21) u85 85),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112)⟩,⟨Z3456,(R (R Z7650 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4720,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u100 Z1860 100),Z6564,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2836 u115 115),(R (R Z7334 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3697,Z7785,Z3697,Z3697⟩⟩,⟨⟨Z1173,Z5501,Z1173,Z1173⟩,⟨(R u48 Z2039 48),(R Z6804 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3051 u115 115),(R Z7443 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3869⟩⟩,⟨⟨⟨Z261,Z4290,Z261,Z261⟩,⟨(R u96 Z1444 96),Z5864,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z7028,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3319,(R (R Z7584 u83 83) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u15 15),Z4534,(R (R (R Z534 u3 3) u9 9) u15 15),(R (R (R Z534 u3 3) u9 9) u15 15)⟩,⟨(R u96 Z1607 96),(R Z6399 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u100 Z2673 100),Z7133,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3530,(R (R Z7674 u21 21) u85 85),Z3530,Z3530⟩⟩,⟨⟨Z894,Z4812,Z894,Z894⟩,⟨(R u37 Z1886 37),Z6684,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2878,Z7360,Z2878,Z2878⟩,⟨Z3761,Z7850,Z3761,Z3761⟩⟩,⟨⟨(R u32 Z1216 32),Z5562,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6824 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3101,Z7479,Z3101,Z3101⟩,Z3974⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4346,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1487 u21 21),(R (R Z5984 u21 21) u85 85),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R Z7069 u83 83),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3353,(R Z7613 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R u96 Z1654 96),(R (R Z6455 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2744,Z7165,Z2744,Z2744⟩,⟨Z3589,(R Z7691 u89 89),Z3589,Z3589⟩⟩,⟨⟨Z999,Z5101,Z999,Z999⟩,⟨Z1943,Z6738,Z1943,Z1943⟩,⟨Z2965,(R Z7401 u82 82),Z2965,Z2965⟩,Z3817⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5624,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2158 u10 10),Z6871,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3135,(R (R (R Z7502 u21 21) u82 82) u85 85),Z3135,Z3135⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4106,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1373,Z5744,Z1373,Z1373⟩,⟨Z2205,(R Z6949 u82 82),Z2205,Z2205⟩,⟨(R Z3208 u110 110),(R Z7537 u82 82),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z375,Z4422,Z375,Z375⟩,⟨(R u32 Z1534 32),Z6148,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2456 48),(R Z7101 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z659 79),Z4686,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1846 100),(R (R Z6492 u21 21) u85 85),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2796,(R Z7316 u82 82),Z2796,Z2796⟩,⟨Z3645,Z7753,Z3645,Z3645⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5417,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2009,Z6788,Z2009,Z2009⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7429 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4182,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,Z5828,Z1413,Z1413⟩,⟨(R Z2237 u111 111),(R Z6987 u89 89),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3262 u111 111),(R (R (R Z7569 u21 21) u83 83) u85 85),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z405 u80 80),Z4490,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1576 32),(R Z6307 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2517 113),(R Z7118 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,(R (R Z7655 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z767 79),Z4725,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u100 Z1866 100),Z6588,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2841,(R (R Z7339 u21 21) u85 85),Z2841,Z2841⟩,⟨Z3704,Z7828,Z3704,Z3704⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5508,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),(R Z6808 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,Z7450,Z3077,Z3077⟩,Z3874⟩⟩,⟨⟨⟨Z269,Z4302,Z269,Z269⟩,⟨(R u96 Z1451 96),Z5868,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R Z7054 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3323,(R Z7591 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z544 79),Z4546,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1633 32),(R (R Z6408 u83 83) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2682 49),Z7139,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3542,(R (R Z7678 u21 21) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R Z907 u50 50),Z4903,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6712,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2892,Z7369,Z2892,Z2892⟩,Z3765⟩,⟨⟨(R u96 Z1229 96),Z5571,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R (R Z6828 u21 21) u85 85),Z2110,Z2110⟩,⟨Z3108,Z7487,Z3108,Z3108⟩,Z3986⟩⟩,⟨⟨⟨Z300,Z4358,Z300,Z300⟩,⟨Z1502,Z6020,Z1502,Z1502⟩,⟨(R (R Z2347 u101 101) u111 111),Z7081,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3372,(R Z7618 u83 83),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z607 74),Z4638,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6460 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2754,Z7170,Z2754,Z2754⟩,⟨Z3613,(R Z7696 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1005,Z5176,Z1005,Z1005⟩,⟨Z1966,Z6744,Z1966,Z1966⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7406 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3824⟩,⟨⟨Z1309,Z5652,Z1309,Z1309⟩,⟨(R u74 Z2166 74),Z6879,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3154,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3154,Z3154⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨Z153,Z4118,Z153,Z153⟩,⟨Z1377,Z5751,Z1377,Z1377⟩,⟨Z2214,(R Z6966 u83 83),Z2214,Z2214⟩,⟨Z3232,(R Z7551 u82 82),Z3232,Z3232⟩⟩,⟨⟨Z380,Z4446,Z380,Z380⟩,⟨(R u96 Z1548 96),(R Z6244 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2460 48),(R Z7105 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨(R u100 Z1851 100),(R Z6516 u89 89),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2810 u51 51),(R Z7323 u83 83),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3661,Z7762,Z3661,Z3661⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5473,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z6793 u82 82) u83 83),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3031,(R (R Z7433 u21 21) u85 85),Z3031,Z3031⟩,Z3859⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4260,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u32 Z1420 32),Z5837,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z7003,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7574 u21 21) u83 83) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 Z504 74),Z4502,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1599 96),(R (R Z6352 u82 82) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7123 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3500,(R (R Z7659 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z4732,(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨(R u100 Z1870 100),Z6648,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2862,(R Z7344 u89 89),Z2862,Z2862⟩,⟨Z3716,Z7836,Z3716,Z3716⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5526,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6815 u83 83),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3082,Z7460,Z3082,Z3082⟩,Z3878⟩⟩,⟨⟨⟨Z277,Z4318,Z277,Z277⟩,⟨(R u96 Z1458 96),Z5926,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z7058,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R Z7595 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z565,Z4602,Z565,Z565⟩,⟨(R u96 Z1643 96),(R Z6432 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 (R u37 Z2693 37) 49),Z7156,(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3559,(R (R Z7682 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4919,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1925 37),Z6721,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u113 Z2930 113),Z7391,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3773⟩,⟨⟨(R u96 Z1238 96),Z5578,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2133 u73 73),(R Z6837 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3126 u57 57),(R (R Z7492 u82 82) u83 83),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4002⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u15 15),Z4374,(R (R Z326 u3 3) u15 15),(R (R Z326 u3 3) u15 15)⟩,⟨(R Z1515 u89 89),(R Z6052 u83 83),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2359 48),(R Z7085 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3388,(R Z7624 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z638,Z4646,Z638,Z638⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R Z6471 u21 21) u85 85),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩,⟨Z2774,(R (R Z7295 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3617,(R Z7703 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z1035,Z5332,Z1035,Z1035⟩,⟨(R (R Z1974 u101 101) u110 110),(R Z6766 u83 83),(R (R Z1974 u101 101) u110 110),(R (R Z1974 u101 101) u110 110)⟩,⟨Z2988,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2988,Z2988⟩,Z3828⟩,⟨⟨Z1316,Z5689,Z1316,Z1316⟩,⟨Z2176,Z6917,Z2176,Z2176⟩,⟨Z3158,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3158,Z3158⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z4080,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u74 Z1352 74),Z5706,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2189,(R Z6933 u83 83),Z2189,Z2189⟩,⟨Z3182,(R (R Z7521 u82 82) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z341 79),Z4396,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1520 32),Z6084,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R Z7093 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7629 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z646 79),Z4664,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R Z6480 u21 21) u85 85),Z1765,Z1765⟩,⟨(R Z2783 u114 114),Z7304,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3633,(R Z7726 u89 89),Z3633,Z3633⟩⟩,⟨⟨(R Z1040 u83 83),Z5368,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u37 Z1988 37),(R Z6779 u82 82),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R Z2997 u114 114),(R Z7419 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z4154,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z1396,Z5809,Z1396,Z1396⟩,⟨Z2224,(R (R Z6975 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3248,(R Z7559 u82 82),Z3248,Z3248⟩⟩,⟨⟨Z389,Z4462,Z389,Z389⟩,⟨(R u96 Z1559 96),Z6284,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2481 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,(R (R Z7647 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u74 Z703 74),Z4710,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u100 Z1857 100),Z6552,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2833,(R Z7331 u83 83),Z2833,Z2833⟩,⟨Z3670,Z7780,Z3670,Z3670⟩⟩,⟨⟨Z1166,Z5480,Z1166,Z1166⟩,⟨Z2030,(R Z6800 u82 82),Z2030,Z2030⟩,⟨(R Z3047 u115 115),(R Z7439 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4282,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u32 Z1431 32),Z5859,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z7023,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7579 u83 83) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z512,Z4518,Z512,Z512⟩,⟨(R u96 (R u79 Z1604 79) 96),(R Z6368 u82 82),(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z7128,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3509,(R (R Z7671 u21 21) u85 85),Z3509,Z3509⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4767,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u37 Z1880 37),Z6668,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2869,Z7353,Z2869,Z2869⟩,⟨Z3758,Z7845,Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1210 32),Z5534,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3093,Z7474,Z3093,Z3093⟩,Z3883⟩⟩,⟨⟨⟨Z288,Z4338,Z288,Z288⟩,⟨Z1478,(R Z5980 u83 83),Z1478,Z1478⟩,⟨Z2314,Z7065,Z2314,Z2314⟩,⟨Z3339,(R Z7602 u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z593 74),Z4618,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1649 96),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2734,Z7162,Z2734,Z2734⟩,⟨Z3566,(R (R Z7687 u21 21) u85 85),Z3566,Z3566⟩⟩,⟨⟨Z993,Z5053,Z993,Z993⟩,⟨(R u37 Z1932 37),(R Z6735 u83 83),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2958,Z7397,Z2958,Z2958⟩,Z3800⟩,⟨⟨(R u96 Z1247 96),Z5585,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2139,Z6853,Z2139,Z2139⟩,⟨Z3132,(R (R Z7499 u82 82) u83 83),Z3132,Z3132⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4098,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,Z5741,Z1368,Z1368⟩,⟨Z2202,Z6943,Z2202,Z2202⟩,⟨Z3193,(R Z7532 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z354,Z4406,Z354,Z354⟩,⟨(R u32 Z1531 32),(R (R Z6123 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2406 48),(R Z7097 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z653,Z4676,Z653,Z653⟩,⟨(R u100 Z1796 100),(R (R Z6485 u21 21) u85 85),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2789,(R (R Z7309 u82 82) u89 89),Z2789,Z2789⟩,⟨Z3641,Z7737,Z3641,Z3641⟩⟩,⟨⟨(R Z1119 u21 21),Z5410,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1992 37),Z6784,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z3006,(R (R Z7425 u21 21) u85 85),Z3006,Z3006⟩,Z3849⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4174,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1409 u89 89),Z5815,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2231,(R (R Z6979 u21 21) u85 85),Z2231,Z2231⟩,⟨(R Z3258 u111 111),(R Z7566 u82 82),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z401 u80 80),Z4482,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1572,(R (R Z6303 u21 21) u85 85),Z1572,Z1572⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7115 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3488,(R (R Z7651 u21 21) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z761 79),Z4721,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u100 Z1863 100),Z6568,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2838 u115 115),(R (R Z7336 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3699,Z7792,Z3699,Z3699⟩⟩,⟨⟨Z1184,Z5505,Z1184,Z1184⟩,⟨(R u48 Z2044 48),(R Z6805 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3052,Z7444,Z3052,Z3052⟩,Z3870⟩⟩,⟨⟨⟨Z262,Z4294,Z262,Z262⟩,⟨(R u96 Z1445 96),Z5865,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z7029,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3320,(R (R Z7586 u83 83) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R (R Z535 u9 9) u15 15),Z4536,(R (R Z535 u9 9) u15 15),(R (R Z535 u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1608 79) 96),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u100 Z2674 100),Z7135,(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3531,(R (R Z7675 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨Z897,Z4848,Z897,Z897⟩,⟨(R u37 Z1887 37),Z6692,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2879,Z7363,Z2879,Z2879⟩,Z3762⟩,⟨⟨(R u32 Z1218 32),Z5563,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6825 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3103,Z7480,Z3103,Z3103⟩,Z3976⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4350,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1488 u21 21),Z6004,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R Z7070 u21 21) u85 85),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3355,(R Z7614 u83 83),Z3355,Z3355⟩⟩,⟨⟨Z600,Z4632,Z600,Z600⟩,⟨(R u96 Z1656 96),(R (R Z6456 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2748,Z7167,Z2748,Z2748⟩,⟨Z3591,(R Z7692 u89 89),Z3591,Z3591⟩⟩,⟨⟨Z1001,Z5137,Z1001,Z1001⟩,⟨Z1950,Z6739,Z1950,Z1950⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7402 u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3820⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5627,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2159 u10 10),Z6872,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3147,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3147,Z3147⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4110,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1374,Z5748,Z1374,Z1374⟩,⟨Z2208,(R Z6954 u82 82),Z2208,Z2208⟩,⟨(R Z3210 u110 110),(R Z7538 u82 82),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z377,Z4426,Z377,Z377⟩,⟨(R u32 Z1535 32),Z6156,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2457 48),(R Z7102 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z660 79),Z4690,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1847 100),(R Z6496 u89 89),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2797,(R Z7318 u82 82),Z2797,Z2797⟩,⟨Z3647,Z7755,Z3647,Z3647⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5422,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2010,Z6789,Z2010,Z2010⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7430 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4184,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1414 32),Z5832,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2238 u111 111),(R Z6990 u89 89),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3264,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z497 74),Z4492,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1577 32),Z6324,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2518 113),(R Z7119 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R (R Z7656 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z4726,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u100 Z1867 100),Z6592,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2852,(R (R Z7340 u21 21) u85 85),Z2852,Z2852⟩,⟨Z3706,Z7832,Z3706,Z3706⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5513,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6812 u83 83),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3078,Z7452,Z3078,Z3078⟩,Z3875⟩⟩,⟨⟨⟨Z272,Z4306,Z272,Z272⟩,⟨(R u96 Z1452 96),Z5870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z7055 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,(R Z7592 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z545 79),Z4550,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 Z1634 32),(R Z6412 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 Z2686 49),Z7140,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3553,(R (R Z7679 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R Z908 u50 50),Z4910,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 (R Z1896 u33 33) 37),(R Z6717 u82 82),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u113 Z2921 113),Z7381,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3767⟩,⟨⟨(R u96 Z1232 96),Z5574,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2112,(R Z6829 u89 89),Z2112,Z2112⟩,⟨Z3109,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3109,Z3109⟩,Z3990⟩⟩,⟨⟨⟨Z310,Z4362,Z310,Z310⟩,⟨Z1508,Z6024,Z1508,Z1508⟩,⟨(R u48 Z2349 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3375,(R Z7619 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R Z616 u80 80),Z4642,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6465 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2757 u50 50),Z7171,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3614,(R Z7698 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1014,Z5189,Z1014,Z1014⟩,⟨Z1969,Z6745,Z1969,Z1969⟩,⟨Z2982,(R Z7407 u82 82),Z2982,Z2982⟩,Z3825⟩,⟨⟨Z1311,Z5662,Z1311,Z1311⟩,⟨Z2170,Z6882,Z2170,Z2170⟩,⟨Z3155,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3155,Z3155⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨Z158,Z4130,Z158,Z158⟩,⟨Z1378,Z5792,Z1378,Z1378⟩,⟨Z2217,(R Z6968 u83 83),Z2217,Z2217⟩,⟨Z3233,(R Z7552 u82 82),Z3233,Z3233⟩⟩,⟨⟨Z382,Z4450,Z382,Z382⟩,⟨(R u96 Z1549 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2461 48),(R Z7106 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3445,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R Z694 u10 10),Z4698,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u100 Z1852 100),(R Z6524 u89 89),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2813 u51 51),(R Z7325 u83 83),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3663,Z7763,Z3663,Z3663⟩⟩,⟨⟨(R Z1147 u82 82),Z5476,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R (R Z6794 u21 21) u82 82) u85 85),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3032,(R Z7434 u89 89),Z3032,Z3032⟩,Z3860⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4262,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u32 Z1424 32),Z5849,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),Z7004,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7575 u21 21) u83 83) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4506,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1600 96),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2628,(R Z7124 u89 89),Z2628,Z2628⟩,⟨Z3501,(R (R Z7667 u21 21) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4733,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u37 Z1873 37),Z6652,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2864,(R Z7346 u89 89),Z2864,Z2864⟩,⟨Z3718,Z7837,Z3718,Z3718⟩⟩,⟨⟨Z1201,Z5528,Z1201,Z1201⟩,⟨(R u112 Z2070 112),(R Z6816 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3086,Z7468,Z3086,Z3086⟩,Z3879⟩⟩,⟨⟨⟨Z281,Z4322,Z281,Z281⟩,⟨Z1463,Z5934,Z1463,Z1463⟩,⟨Z2295,Z7059,Z2295,Z2295⟩,⟨Z3331,(R Z7596 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R Z586 u10 10),Z4604,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1644 96),(R Z6440 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7158,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3560,(R (R Z7683 u21 21) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4957,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1927 37),Z6726,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R u113 Z2933 113),Z7393,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3774⟩,⟨⟨(R u96 Z1241 96),Z5579,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2134 u73 73),Z6846,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3127 u57 57),(R (R Z7494 u82 82) u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4006⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4378,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1516 u85 85),(R (R Z6053 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2360 48),(R Z7089 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3392,(R Z7625 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R (R Z639 u9 9) u15 15),Z4650,(R (R Z639 u9 9) u15 15),(R (R Z639 u9 9) u15 15)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u50 50),(R (R Z6472 u21 21) u85 85),(R (R (R Z1736 u33 33) u36 36) u50 50),(R (R (R Z1736 u33 33) u36 36) u50 50)⟩,⟨Z2775,Z7297,Z2775,Z2775⟩,⟨Z3618,(R Z7716 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5335,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R Z1975 u101 101) u110 110),(R Z6768 u89 89),(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,⟨Z2991,(R (R Z7412 u83 83) u89 89),Z2991,Z2991⟩,Z3829⟩,⟨⟨Z1325,Z5692,Z1325,Z1325⟩,⟨(R u74 Z2177 74),(R (R Z6920 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3163,(R (R Z7512 u82 82) u89 89),Z3163,Z3163⟩,Z4066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34702 ok34702)
