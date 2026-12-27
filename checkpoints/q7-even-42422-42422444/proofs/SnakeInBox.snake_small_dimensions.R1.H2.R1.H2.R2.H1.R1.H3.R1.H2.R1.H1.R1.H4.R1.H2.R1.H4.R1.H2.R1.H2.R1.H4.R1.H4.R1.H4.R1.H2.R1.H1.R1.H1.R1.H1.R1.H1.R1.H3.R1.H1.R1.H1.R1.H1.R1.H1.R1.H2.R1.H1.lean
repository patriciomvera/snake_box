import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s15027 : Store4 := (node (node (node (node (node (lf 17314627594) (lf 179225630400578) (lf 3473695) (lf 1146892)) (node (lf 47830836387863) (lf 134704738771155) (lf 3539325) (lf 135255500439656)) (node (lf 1433647) (lf 1769680) (lf 981874339568369694) (lf 1433647)) (node (lf 9150418326558640242840) (lf 1144050661371822294) (lf 1144014371850010678) (lf 9150418326558640242840))) (node (node (lf 122891) (lf 15638077577) (lf 3522881) (lf 1163278)) (node (lf 118759605084296) (lf 135804116066455) (lf 927831143100301328) (lf 118759605084296)) (node (lf 7583703081) (lf 1957999) (lf 1080956280485314600) (lf 7583703081)) (node (lf 12685107357) (lf 2056315) (lf 954876381639639118) (lf 12685107357))) (node (node (lf 43433863553039) (lf 114363102445710) (lf 3408225) (lf 130851950936086)) (node (lf 10537353356) (lf 16711885013) (lf 837759151089598488) (lf 10537353356)) (node (lf 134153036562613) (lf 132506789224625) (lf 139649520787582) (lf 134153036562613)) (node (lf 8523341879) (lf 16980541628) (lf 1080983768276009050) (lf 8523341879))) (node (node (lf 114908697059469) (lf 1712273) (lf 3482023) (lf 134153572876356)) (node (lf 2392116) (lf 6241820701) (lf 954852741669879836) (lf 2392116)) (node (lf 8120639543) (lf 139104933028053) (lf 954862087988478004) (lf 8120639543)) (node (lf 1564861) (lf 3318163) (lf 82472499068936) (lf 1564861)))) (node (node (node (lf 873787397950750852) (lf 14027382981) (lf 3326245) (lf 9076680866765797359628)) (node (lf 118208171548823) (lf 134154915848388) (lf 3473791) (lf 8560235114981610897478)) (node (lf 909359) (lf 1990819) (lf 1144003926154002462) (lf 909359)) (node (lf 104466222637210) (lf 2039929) (lf 963872585778118714) (lf 104466222637210))) (node (node (lf 10403045515) (lf 1679437) (lf 3211591) (lf 8560172033800502018062)) (node (lf 50031738724379) (lf 1108004270018969750) (lf 1080953530431176720) (lf 50031738724379)) (node (lf 11879702673) (lf 69826438094895) (lf 95669055676462) (lf 11879702673)) (node (lf 16980091061) (lf 140204713140411) (lf 1117005968225271886) (lf 16980091061))) (node (node (lf 113810124972175) (lf 1712209) (lf 3514795) (lf 135249997512726)) (node (lf 1302559) (lf 16711884953) (lf 1080953530968047640) (lf 1302559)) (node (lf 1499191) (lf 1085498367650955440) (lf 918829992434565166) (lf 1499191)) (node (lf 12819325103) (lf 14093884496544365527102) (lf 1135039058432458864) (lf 12819325103))) (node (node (lf 114910844559501) (lf 1522263958689046594) (lf 3424633) (lf 130855172161606)) (node (lf 335881) (lf 6376087639) (lf 1134996726765027356) (lf 335881)) (node (lf 8120639529) (lf 9298276040563618513108) (lf 1116991674574110772) (lf 8120639529)) (node (lf 1548465) (lf 3482023) (lf 107761266884616) (lf 1548465)))) (node (node (node (lf 1122313) (lf 15638143175) (lf 3359031) (lf 9076743917160580661260)) (node (lf 963857191877664914) (lf 65426781003799) (lf 734172510832263184) (lf 135255500439656)) (node (lf 130854635831471) (lf 1908841) (lf 810740302842593320) (lf 130854635831471)) (node (lf 1548349) (lf 136905775554793) (lf 1144016570873266234) (lf 1548349))) (node (node (lf 112711552966797) (lf 13960323268) (lf 3457359) (lf 9002956941965119864846)) (node (lf 120409073885339) (lf 5973401625) (lf 734172511369134104) (lf 120409073885339)) (node (lf 16174686381) (lf 1144046262788374734) (lf 112161730093132) (lf 16174686381)) (node (lf 9298010295745849426076) (lf 9372081034555501134010) (lf 1080980469741125716) (lf 9298010295745849426076))) (node (node (lf 927837190414786698) (lf 7583965201) (lf 3228003) (lf 9003083047152732979222)) (node (lf 87421577519247) (lf 16779010258) (lf 734173611149213724) (lf 87421577519247)) (node (lf 135802102669463) (lf 16846348531) (lf 1080959579020197934) (lf 135802102669463)) (node (lf 12819292319) (lf 140204578824383) (lf 7822338307344378200092) (lf 12819292319))) (node (node (lf 14161207443) (lf 8929188018558074372242) (lf 3539321) (lf 1900648)) (node (lf 127555698294953) (lf 6376054863) (lf 783715955963707422) (lf 127555698294953)) (node (lf 12416639129) (lf 2023543) (lf 918834390481076278) (lf 12416639129)) (node (lf 581699) (lf 3440913) (lf 8781532959386884407304) (lf 581699)))) (node (node (node (lf 11342651529) (lf 14027366537) (lf 3375425) (lf 7748308128972945932302)) (node (lf 10330573028832560988168) (lf 135804250415255) (lf 783715955024183312) (lf 9076897078030818508882)) (node (lf 3288719401) (lf 16712016041) (lf 927833893154439208) (lf 3288719401)) (node (lf 8389107765) (lf 1121531563521933528) (lf 981896879892283468) (lf 8389107765))) (node (node (lf 7527046286980775231620) (lf 61028197523471) (lf 3424599) (lf 108861718052886)) (node (lf 8043618171440365453450) (lf 1777879) (lf 107213927677976) (lf 8043618171440365453450)) (node (lf 8855234388183685070992) (lf 7584211049) (lf 119858311487578) (lf 8855234388183685070992)) (node (lf 4228341791) (lf 139105067245757) (lf 1080981569252753494) (lf 4228341791))) (node (node (lf 10035389090457605750792) (lf 14027448465) (lf 3285391) (lf 134150754304026)) (node (lf 104464276209814) (lf 6241869901) (lf 810737553593761820) (lf 104464276209814)) (node (lf 135252279746710) (lf 68727597867093) (lf 819754099167117364) (lf 135252279746710)) (node (lf 17114325151) (lf 140204243271870) (lf 76974940848136) (lf 17114325151))) (node (node (lf 5704687641) (lf 64327135158341) (lf 3391869) (lf 134154512400466)) (node (lf 103365905588364) (lf 6375989279) (lf 878304192522305566) (lf 103365905588364)) (node (lf 16711622837) (lf 69826975031351) (lf 981884785264377910) (lf 16711622837)) (node (lf 1728707) (lf 3490077) (lf 78074720927756) (lf 1728707))))) (node (node (node (node (lf 1335429) (lf 179226167271490) (lf 3490079) (lf 130851279847436)) (node (lf 47832447000599) (lf 134704470319301) (lf 3359103) (lf 135255903092846)) (node (lf 401455) (lf 2900034) (lf 1080953531370700830) (lf 401455)) (node (lf 11585104751533025091610) (lf 1144050661371822262) (lf 918836589504331834) (lf 11585104751533025091610))) (node (node (lf 221195) (lf 15638143113) (lf 3547567) (lf 127552879132686)) (node (lf 1269787) (lf 1108004270019068102) (lf 954852740864573456) (lf 1269787)) (node (lf 7583703057) (lf 69826572574799) (lf 1116985077504344104) (lf 7583703057)) (node (lf 16980091067) (lf 69827377979451) (lf 963883580894396494) (lf 16980091067))) (node (node (lf 25840603750411) (lf 130855844044942) (lf 3440993) (lf 134150485868566)) (node (lf 12617752730) (lf 14564368537) (lf 927831143637172248) (lf 12617752730)) (node (lf 16376070325) (lf 132507124957392) (lf 810743601377476654) (lf 16376070325)) (node (lf 4228243487) (lf 2089087) (lf 1117012565295038554) (lf 4228243487))) (node (node (lf 114908697059465) (lf 16174948497) (lf 3506545) (lf 1622086)) (node (lf 3691372585) (lf 8389369933) (lf 963859940924637212) (lf 3691372585)) (node (lf 3825639465) (lf 139104933028021) (lf 963869287243235380) (lf 3825639465)) (node (lf 1564857) (lf 3326211) (lf 8559964864919107715080) (lf 1564857)))) (node (node (node (lf 9463472261) (lf 14564253893) (lf 3211559) (lf 9076689873965052117004)) (node (lf 118209782161559) (lf 1761367) (lf 3506559) (lf 9076870049835984470086)) (node (lf 7449468943) (lf 1597603) (lf 94569275613224) (lf 7449468943)) (node (lf 137451705696443) (lf 13872496543863466033208) (lf 981886984287633466) (lf 137451705696443))) (node (node (lf 1155085) (lf 5167947789) (lf 3342663) (lf 8781532962685419290638)) (node (lf 50031738740763) (lf 1777753) (lf 1116982327450206224) (lf 50031738740763)) (node (lf 16174686383) (lf 140203907735759) (lf 98967590559796) (lf 16174686383)) (node (lf 12684992669) (lf 139105067032763) (lf 1144027565989544014) (lf 12684992669))) (node (node (lf 113811198828687) (lf 5436465229) (lf 3539297) (lf 9002956946363166375958)) (node (lf 10551960982613777399830) (lf 51133398278171) (lf 1116982327987077144) (lf 10551960982613777399830)) (node (lf 4228309015) (lf 132506722107568) (lf 927837191689322542) (lf 4228309015)) (node (lf 12819325087) (lf 14093884494345342271550) (lf 1144046257687216240) (lf 12819325087))) (node (node (lf 936845489248256136) (lf 1522266157712302146) (lf 3449251) (lf 134153707094086)) (node (lf 860201) (lf 6376087631) (lf 1144003926019784732) (lf 860201)) (node (lf 8120639513) (lf 9298276040563618513076) (lf 1135006073083625524) (lf 8120639513)) (node (lf 1515697) (lf 3514795) (lf 1114120) (lf 1515697)))) (node (node (node (lf 22541666230281) (lf 14564253833) (lf 3359035) (lf 9076870017950147264524)) (node (lf 963870386017198226) (lf 65426780905495) (lf 734173610343907344) (lf 135255903092846)) (node (lf 130853696299150) (lf 66528037642281) (lf 819747502097350696) (lf 130853696299150)) (node (lf 4094124085) (lf 136905775456473) (lf 927853684363739212) (lf 4094124085))) (node (node (lf 6346382602072256233604) (lf 13960323212) (lf 3162451) (lf 9076842997451894620174)) (node (lf 120409073901723) (lf 8120901717) (lf 734173610880778264) (lf 120409073901723)) (node (lf 11879653521) (lf 1144046262788374702) (lf 113261241720910) (lf 11879653521)) (node (lf 1564735) (lf 9298289549712696230074) (lf 1117009266760155220) (lf 1564735))) (node (node (lf 927837191354310794) (lf 14027448525) (lf 3260771) (lf 9076870023447705403414)) (node (lf 105014032031895) (lf 14698561690) (lf 756694358065217564) (lf 105014032031895)) (node (lf 135802505322647) (lf 16577880275) (lf 1116988376039227438) (lf 135802505322647)) (node (lf 17114325175) (lf 140204511772910) (lf 9298077833243826683932) (lf 17114325175))) (node (node (lf 14161240211) (lf 8929206032956583854226) (lf 3187075) (lf 1949806)) (node (lf 127555161366664) (lf 8523604055) (lf 810737553727979550) (lf 127555161366664)) (node (lf 16711622839) (lf 69827109511255) (lf 927841589735833654) (lf 16711622839)) (node (lf 680003) (lf 3457297) (lf 8781695088973470040072) (lf 680003)))) (node (node (node (lf 756688309946753156) (lf 15638143173) (lf 3408193) (lf 8781325797102559870990)) (node (lf 118757524684936) (lf 135804116164807) (lf 810737552788455440) (lf 9224480037820018114642)) (node (lf 3288719377) (lf 1117024664621449384) (lf 954855490918711336) (lf 3288719377)) (node (lf 8389107741) (lf 1121531563521802424) (lf 1080976071694614604) (lf 8389107741))) (node (node (lf 1171471) (lf 12322920488879407095822) (lf 3359067) (lf 1228822)) (node (lf 8043618172539877081226) (lf 16711885015) (lf 783715955561054232) (lf 8043618172539877081226)) (node (lf 1482805) (lf 13577312605488242360368) (lf 131952939393136) (lf 1482805)) (node (lf 8523341883) (lf 16980590836) (lf 1117010366271782998) (lf 8523341883))) (node (node (lf 10035389090457605734408) (lf 1712333) (lf 3375473) (lf 135250265948186)) (node (lf 104464276209806) (lf 8389369947) (lf 819744752848519196) (lf 104464276209806)) (node (lf 135252682399894) (lf 68727597867061) (lf 837768497676632116) (lf 135252682399894)) (node (lf 516157) (lf 3195139) (lf 9076428662987640897544) (lf 516157))) (node (node (lf 5704687645) (lf 5704933445) (lf 3416479) (lf 135254024044626)) (node (lf 12617908397) (lf 8523603999) (lf 927831144039825438) (lf 12617908397)) (node (lf 12416524441) (lf 140204444672215) (lf 1080963977066709046) (lf 12416524441)) (node (lf 1613893) (lf 3359007) (lf 78074720927756) (lf 1613893))))) (node (node (node (node (lf 1335435) (lf 1468220762757849154) (lf 3522847) (lf 134149814779916)) (node (lf 47832447049751) (lf 118761551708356) (lf 3383707) (lf 135256305746036)) (node (lf 3288719375) (lf 1876131) (lf 1116982328389730334) (lf 3288719375)) (node (lf 138001394393243) (lf 1117028513516011702) (lf 927843788759089210) (lf 138001394393243))) (node (node (lf 9597722763) (lf 1044949476048404616) (lf 3178821) (lf 130851414065166)) (node (lf 32437673631771) (lf 972895731106496662) (lf 963859940119330832) (lf 32437673631771)) (node (lf 11879702701) (lf 69826572574767) (lf 1134999476013858856) (lf 11879702701)) (node (lf 12685058221) (lf 69827243499579) (lf 981897979403911246) (lf 12685058221))) (node (node (lf 43433863667727) (lf 1071971074416623758) (lf 3473761) (lf 135249997512726)) (node (lf 103364630364300) (lf 2040025) (lf 954852741401444376) (lf 103364630364300)) (node (lf 16376103093) (lf 132507124957360) (lf 819750800632234030) (lf 16376103093)) (node (lf 8523341855) (lf 14093884496544902529118) (lf 1135026963804553306) (lf 8523341855))) (node (node (lf 114910844559503) (lf 1728595) (lf 3252619) (lf 115462009143366)) (node (lf 19730448424) (lf 6241755165) (lf 1080953531236483100) (lf 19730448424)) (node (lf 8120639541) (lf 136905641074869) (lf 981883685752750132) (lf 8120639541)) (node (lf 1564849) (lf 3350935) (lf 8781325793804024987656) (lf 1564849)))) (node (node (node (lf 13221568645) (lf 15638077639) (lf 3326247) (lf 130851279847436)) (node (lf 118209782210711) (lf 65426781003847) (lf 3539327) (lf 9076897071433748742214)) (node (lf 131403519221903) (lf 16443580645) (lf 783718705078321192) (lf 131403519221903)) (node (lf 137451571470490) (lf 13872496543862660726840) (lf 1116994973108994106) (lf 137451571470490))) (node (node (lf 42333143965709) (lf 12249052440094493409292) (lf 3375437) (lf 115458251046926)) (node (lf 102815008792731) (lf 5973401685) (lf 1134996725959720976) (lf 102815008792731)) (node (lf 11879686313) (lf 140203907735727) (lf 100067102187574) (lf 11879686313)) (node (lf 16980091053) (lf 140204578660539) (lf 963886879429279828) (lf 16980091053))) (node (node (lf 783713206245908618) (lf 7583965263) (lf 3162467) (lf 9076743922658138800150)) (node (lf 10551960982613777399822) (lf 12765696389844770185242) (lf 1134996726496591896) (lf 10551960982613777399822)) (node (lf 7986405399) (lf 16846332147) (lf 963865988708352046) (lf 7986405399)) (node (lf 17114325179) (lf 140204578889967) (lf 1135043456478969976) (lf 17114325179))) (node (node (lf 936845489248239752) (lf 120410953392339) (lf 3473785) (lf 135253218738246)) (node (lf 7046766601) (lf 8523604059) (lf 756694358199435294) (lf 7046766601)) (node (lf 12416639157) (lf 9150688575524852891828) (lf 1144013272338382900) (lf 12416639157)) (node (lf 104466222612656) (lf 3547567) (lf 127552476479496) (lf 104466222612656)))) (node (node (node (lf 10268844169) (lf 15637995657) (lf 3391803) (lf 7305586271203111387150)) (node (lf 963870386419851410) (lf 103367511432038939215151126) (lf 756694357259911184) (lf 8781695129655400267858)) (node (lf 130854635823246) (lf 136905372803241) (lf 837761900606865448) (lf 130854635823246)) (node (lf 4094124061) (lf 136905641238713) (lf 954875282128011340) (lf 4094124061))) (node (node (lf 7526974222789667537028) (lf 114362968211596) (lf 3277139) (lf 84672461881366)) (node (lf 6862900449933387776138) (lf 8120901657) (lf 756694357796782104) (lf 6862900449933387776138)) (node (lf 16174686377) (lf 1080995317913600174) (lf 116559776604244) (lf 16174686377)) (node (lf 4228341815) (lf 9372076526007534436538) (lf 1135023665269669972) (lf 4228341815))) (node (node (lf 1187857) (lf 1712335) (lf 3309923) (lf 108861986488346)) (node (lf 105014032031887) (lf 16779010202) (lf 94568940011548) (lf 105014032031887)) (node (lf 104465954168982) (lf 16846315731) (lf 1135002774548742190) (lf 104465954168982)) (node (lf 12819226783) (lf 140204511772862) (lf 9298113862040845713436) (lf 12819226783))) (node (node (lf 3557007385) (lf 8929206034056095482002) (lf 3219847) (lf 1998964)) (node (lf 127555698237576) (lf 6376054815) (lf 819744752982736926) (lf 127555698237576)) (node (lf 12416622761) (lf 69827109511223) (lf 954863187500105782) (lf 12416622761)) (node (lf 1614019) (lf 3490065) (lf 9003083039456151584776) (lf 1614019)))) (node (node (node (lf 1138699) (lf 14564237449) (lf 3440961) (lf 9076473702282449567758)) (node (lf 118759605084310) (lf 118211661586583) (lf 819744752043212816) (lf 9003083092232709718120)) (node (lf 7583703087) (lf 16846282987) (lf 963862690173468712) (lf 7583703087)) (node (lf 12685107381) (lf 1121531562716496056) (lf 1117004868713644108) (lf 12685107381))) (node (node (lf 25840603766799) (lf 131405666967695) (lf 3391835) (lf 115458787917846)) (node (lf 1286173) (lf 14564384921) (lf 810737553325326360) (lf 1286173)) (node (lf 958517) (lf 132507192074449) (lf 136350985904248) (lf 958517)) (node (lf 4228309039) (lf 139105000128700) (lf 1135024764781297750) (lf 4228309039))) (node (node (lf 79724190736521) (lf 16174948557) (lf 3408241) (lf 130852219371546)) (node (lf 104464276177038) (lf 6241820749) (lf 918823944650850332) (lf 104464276177038)) (node (lf 1515577) (lf 66528305913909) (lf 918833290969448500) (lf 1515577)) (node (lf 499761) (lf 3219847) (lf 7305550239107557474312) (lf 499761))) (node (node (lf 1237015) (lf 7852433491) (lf 3473789) (lf 130857453863016)) (node (lf 11812577420) (lf 1585318752055656528) (lf 954852741804097566) (lf 11812577420)) (node (lf 16711622825) (lf 140204444672183) (lf 1116992774085738550) (lf 16711622825)) (node (lf 178126521409602) (lf 3408159) (lf 8781289767206029213708) (lf 178126521409602))))) (node (node (node (node (lf 1335443) (lf 117661570228418) (lf 3178789) (lf 135249326424076)) (node (lf 100615985504407) (lf 134154915848402) (lf 3441023) (lf 137455463252086)) (node (lf 385039) (lf 1925283) (lf 1134996726899245086) (lf 385039)) (node (lf 138001528610971) (lf 1144050111280234678) (lf 954865386523361338) (lf 138001528610971))) (node (node (lf 10403029131) (lf 1044953874094915720) (lf 3162439) (lf 134149948997646)) (node (lf 50029859676187) (lf 1108004270019068054) (lf 981874338628845584) (lf 50029859676187)) (node (lf 11879702697) (lf 62129856700463) (lf 1144006675268616232) (lf 11879702697)) (node (lf 12685058205) (lf 140204713140443) (lf 1080977171206242382) (lf 12685058205))) (node (node (lf 96217938927759) (lf 130855776862350) (lf 3490145) (lf 9002893895968383074326)) (node (lf 12617752716) (lf 1777817) (lf 963859940656201752) (lf 12617752716)) (node (lf 134153036562613) (lf 132507124760752) (lf 837765199141748782) (lf 134153036562613)) (node (lf 12819325111) (lf 14093884496544902398014) (lf 1117024659922944112) (lf 12819325111))) (node (node (lf 114908697043081) (lf 50033618231379) (lf 3375481) (lf 127556637229126)) (node (lf 1384489) (lf 8389369885) (lf 1116982328255512604) (lf 1384489)) (node (lf 3825541145) (lf 139104664330421) (lf 1080962877555081268) (lf 3825541145)) (node (lf 1548473) (lf 3449251) (lf 9076473698983914684424) (lf 1548473)))) (node (node (node (lf 13221601413) (lf 14027382921) (lf 3244331) (lf 135249326424076)) (node (lf 819742003801809042) (lf 47834326425623) (lf 734170311808974864) (lf 130857453863016)) (node (lf 104465417232526) (lf 16443547845) (lf 878297596123529256) (lf 104465417232526)) (node (lf 137451705688218) (lf 13872496542763149099064) (lf 1135009371618508858) (lf 137451705688218))) (node (node (lf 95118293082253) (lf 114912724033677) (lf 3359055) (lf 8781596013080202592270)) (node (lf 120407194837147) (lf 8120901719) (lf 1144003925214478352) (lf 120407194837147)) (node (lf 11879686289) (lf 140203773255855) (lf 102266125443130) (lf 11879686289)) (node (lf 16980091037) (lf 9372081034555501134042) (lf 981901277938794580) (lf 16980091037))) (node (node (lf 927828394321764490) (lf 5436465169) (lf 3195235) (lf 9076843001849941131286)) (node (lf 10551960982613777367054) (lf 138003407855771) (lf 1144003925751349272) (lf 10551960982613777367054)) (node (lf 11437512784544570728470) (lf 16443662547) (lf 981880387217866798) (lf 11437512784544570728470)) (node (lf 12819292335) (lf 140204578889919) (lf 1144050655733727352) (lf 12819292335))) (node (node (lf 10403111059) (lf 8043744303020015894674) (lf 3506553) (lf 1720402)) (node (lf 101166882300040) (lf 6376087583) (lf 94568940027934) (lf 101166882300040)) (node (lf 12416639145) (lf 9298262528114529304756) (lf 837769597188259894) (lf 12416639145)) (node (lf 565315) (lf 3375377) (lf 134149546344456) (lf 565315)))) (node (node (node (lf 11342585993) (lf 15638077637) (lf 3350935) (lf 82472901722126)) (node (lf 1677910025) (lf 119311441649815) (lf 94568939913232) (lf 9076870056433054236754)) (node (lf 1450033) (lf 16175145129) (lf 918826693899681832) (lf 1450033)) (node (lf 8389107771) (lf 136905641107641) (lf 963882481382768716) (lf 8389107771))) (node (node (lf 7527046280383705464964) (lf 1695823) (lf 3359063) (lf 107762206408726)) (node (lf 8043492070650799079562) (lf 14564384981) (lf 94568939978776) (lf 8043492070650799079562)) (node (lf 16174686353) (lf 1144045712696787118) (lf 117659288232022) (lf 16174686353)) (node (lf 4228341807) (lf 14020088513050675216444) (lf 981902377450422358) (lf 4228341807))) (node (node (lf 10035389090457605750796) (lf 16174948559) (lf 3342691) (lf 1261594)) (node (lf 87421510402190) (lf 6241869909) (lf 783715955829489692) (lf 87421510402190)) (node (lf 135252682408119) (lf 2007157) (lf 1144009973803499566) (lf 135252682408119)) (node (lf 17114325167) (lf 140204511707326) (lf 9298113888429124780108) (lf 17114325167))) (node (node (lf 5704491033) (lf 1744981) (lf 3375485) (lf 2015350)) (node (lf 19998818314) (lf 8523604047) (lf 837759151492251678) (lf 19998818314)) (node (lf 12416622745) (lf 66528440148023) (lf 963870386754863158) (lf 12416622745)) (node (lf 1630403) (lf 3424537) (lf 9076870015751124008968) (lf 1630403)))) (node (node (node (lf 106507) (lf 15637979273) (lf 3473729) (lf 84671925010446)) (node (lf 972878684850667656) (lf 135804116164759) (lf 918823943845543952) (lf 9076870068527682142312)) (node (lf 3288670225) (lf 8389533773) (lf 981877088682983464) (lf 3288670225)) (node (lf 12685107373) (lf 1121530463204868280) (lf 1135019267223158860) (lf 12685107373))) (node (node (lf 43432789811215) (lf 131405532684431) (lf 3375457) (lf 127553416003606)) (node (lf 10478164998020038606860) (lf 1777877) (lf 819744752580083736) (lf 10478164998020038606860)) (node (lf 12617973941) (lf 132507191877809) (lf 138550009159804) (lf 12617973941)) (node (lf 4228309023) (lf 16980590780) (lf 1144031964036055126) (lf 4228309023))) (node (node (lf 97316511015053) (lf 1974481) (lf 3457393) (lf 1605700)) (node (lf 2392104) (lf 8389369941) (lf 927831143905607708) (lf 2392104)) (node (lf 3825655861) (lf 68727329169461) (lf 927840490224205876) (lf 3825655861)) (node (lf 1441185969646010416) (lf 3293443) (lf 8559928836122088685576) (lf 1441185969646010416))) (node (node (lf 30238650343447) (lf 7852433477) (lf 3506557) (lf 134155988795496)) (node (lf 12617883788) (lf 1777873) (lf 963859941058854942) (lf 12617883788)) (node (lf 16711622809) (lf 140204310192311) (lf 1135007172595253302) (lf 16711622809)) (node (lf 8412670172895966150788) (lf 3440927) (lf 9076473701182937939980) (lf 8412670172895966150788))))))
set_option maxRecDepth 524288 in
private def p15027 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12dc004471d839e1c7227cc4f709f200223b2c1a103111d8e094810e834f069c09f4761835607b4096812f00351d7e0d380c68ebb070c066471382da1c4a3adc2b9054d1d5e0c987568eb3098c1a4475782c610623aac1e901851d4e0e7812b03d91d4614b874f8142023a3a6c34f050609c23a5c1d102ad1c8e1b58385034e1c8a3a4c1450316072c05b4747833a04fa3a2c6e103fd1d0e0848624840307c4100422d849a08b2232c19f0311102e232840a8e830adc1c2473f82de055a39ec1d907b117ee00f85fa8e770da40d4813e886f0c6421b47398796033c246c3ed09191cde1c883808e6b0a141b6473383ae0cbc1eb473183ca03ea397c2d307651cb600f86008e57043c19a472983de03da393c1cb01b11c9633780730cad10be217823a8e4705b409f472180ba006a38fc05d00651c7609481ec8e37075406c41fd84f607f2101c28f04051c6609780fa8e2f0b1c04e4715826204dc01b4269834a03ea0fec1fd04d11c4e0e381ec85130bfc1444711806a06ac01b470f83aa0372386c13d0c4d1c2e0eb83d68daf1b5c01b470985820e62318c27f04f618c2383c1ef0605111614784448dfb04ac0874279858609e2367c1b50df9106e0c9841a845b0474367400183e2000207fc24b045903d617380fe81e703d40f580f28de70c7437943e1856a0f8236cc3510db100c60d580308e0b07641ea470383b2037231bc17f0c6d051e0ce81468e0307940f581548dff049408746fd8326057c0ef46cf864e0cea228c127083b073c087440f83d607a409f416b856a05ac20e40f788a2103c07b430d861a0e4418d447582d60ad423a441185f61b3a1b1c3630781053e20c8411029d1bee20f843905291be61f481de81ef008407b444583e21112018c031018d1bde01180008deb09540fb4429834a04fa135c0fd0a61002e005842883e707cc13546f3879a0cc2378c28506dd1af617d81c5019903fe0cd83b6805300a4068806f0d7903f607e81e901fd1bbe00d86ed85721bae13083008dd3048c128833a8dcf075419683d88ce70ae415143e182d60e2a0fec3e103f909a614782688473188433982390cc51b960ec80da8dc70d6c32146b183ae1ac2356c2c70d591b8615c86a28dbf074404680dc8dbb04b40cf81ec8687097c1a146db856e0c0236cc3cd07011b5e01a83538356030a038c071053e0d4c138441b836a057c20d46d582ca0d6c1c5437f83a60dfc1ea46d3859205fc05046d185720b1c04946378592027213cc0a1043e0a220c7c3050635063631e82790c6d05160c681e1031d050e0a281e702851ace359833a8d9f07141e446cd889e0f22365c073059e02da364c26d05a51b1e0b582b5071a0cec362c45f08d91b0e19d83f500b11b06061803487cb00a41f246bf83e20f7a35ec0c701691aee06583ed05f91ae61f484008d6f148429383250a191ad62ab83230aa11ace22f84888d630cbc1ec46af83aa036a356c01902f602821aac355059e01cc13946ab839e1aa60b881568d4f072c0c44485859e01cc2254483833a062223dc1f9090511e616783b4869b0d341b383b288e70b0c04e446b82620d1a230c335026e014222bc4570069056e2bb815982b6078c0ac4457835603ea226c30f050607fa225c35504e9017e02f803284af095c1a34449824a03ea211c4310845111623c820285770aec1cd444382e2024207bc10701ed10fe0c3843e8883117c19d4187830a061a21fc34d063a0ed41d983d1077207b20c3c18703d903b60d780c681bf03b406f4417835a0f021edc3db08ca080a0fec1ef03f9080e0f88202880711242014001882e0002218c461086110e62358438887b11ec21e441588f6105221dc48508750bf622582fc8847111417e441f88860bf2203c44105f90f8e21f82fc83bf107c0ef400187c60002134c1f304d107fe0fa81fe84e307e4138427383f209ca13ac1f904e90c0e18184070899106620c81de8843077c211842087cb0344027423f847e07da08ac02908ad044e08981e502290f760f883e484030f74100440b83e20802203c473080e037a102c1f10409039620580e488af0344029422788ae0c0a035c263026e01aa112c22505fe089a352c1af077d1a8e12d83008117022c0b882bc8d430ae4231c25506010fce17e83f3019d0af615e809c87cb0f9407243f588c611241fa422d85b208b2202c47f07f311241fc43ed87da101220ec1df013210741fbc46b07ed081e10381de8823121420843f387f610fa1f4c3e907e50fee24283fa88f31a84181445f87d2117a206c47b08f10f9620683e504050a7614e81f6890701cc014800881c304f4070447583be0e34103c3e7083907de0fb8206804f009c01b446985fa0f2c227843e88b3120c242847684df09bc169445583d6078c0874453857e0a1a20dc41b03bd0b5612a8453060109be137827106aa0b52229c20b0481111e1a8838087cf0f9c23443eb87d6111c17e444f890a120a21bc2c5073905060d28140886b071c0c44413890a104a219c485086d10be242842e8857113c18143e587ca10aa204c3e508110f861f0843284d70c0c135845308b210d2205c303081611d4227442588e6101a1f0c47308490f7e181845507c20f7c0004429804a0022102c20507bb10a41ee83db87b60002350c44f08cb11d4214440f88ca103a228c4510605) (q (ReplayFast.packedGroup 6 0x55404882c9060209e41a28255050710bc35a8329064e172a13cc071000e02440a7839104f108ae1838447029e0c241d883af070e071c232800702aa02441648003000a14c420e82cf00e206240d08039045609e41cf422b860e0c241d88387038e0ebc167818903d2111c003814f02aa0244164830100e201f41b8800505060a6c0888261009a1eb411585d709e2126401f854a8baf175c01e804109f508ae2fe822b0c55175e24984af05f60e5220ec41d088e0c1c18483b1070e071c0a78155000e024416486d304320c0220ec447060e0c241d88387038e053c0aa800701220b2418285d7083a1bc22ebc447060e0c241d88387038e053c0aa800701220b240a7839f0602175611086d28ba7061c16945d1847a0c02232c46501621c6226fc1d703920ec226bc1cb0166036a213c1c702ad0326064828b0f62021425f442589d6135c17d84de85230a440a6857686a305dc239434f824e073c088420387221cdc1a883cf02a9037e1018427084a037a187c04f0e36014213dc30f069d06360c6864704f6192a170c5d50ba20b7c17085d28ba317542e882e70bad175616e82e305ca17523f1c18507611f8609e864286c706a41b147df8ada157c279854305f7070c17d470980ea01dc2b04135826a03c234ec1e9018d1a561b0870882ff0b240bf839c8beb03a407585f28be31a7413e869484ff17c413f85f48d9b06ec36687568fbb07141e34405880a02fa152c2ff05491f6e0e683d6883b103c0ce431d84aa0984027412b8da60e1202fc31d0de60cdc095841c804b009402f474185fe090220dc19308361c4e20a81828d73015c35c87cc833b067438942c185821d023ecc1e103d2043a3ebc14f02a20e123eac1d901b11f2617987c88e73012438142fb85f601141948738833705ec07740bf85ce066c05f47d3837e0be406746c383ae0f521fac6e907ea1b0a3e8c135062e0d123e7c361073d0e4e1c983008f9b06e406647cb857e0c023e4c373078d1f1e1b0839a856700f408d805882cb0acc0b247c3849e00fc3e147c584ce0ba437d47c385f20fca3dfc17f0592027a3d5c1cb01b91e1604380d885770dec15d4769839a1da2361c2510f0919f61bc854c829f1eb40a744b981d619f224dc1210a7510be2a585a7064a16aa1ccc2390b4908a60038003000a12e20bec57301c6152a0bcc7ab097d05ce1968110829f18f43df817f02f205f43e0842f097a05cc2ac82ff0492053c1148007060e07ac0f1826104be126c2b3811f0f860444361833106220e641bd80930ac6020c2f147c381c6150a361c1eb03c61154088803b06421b0a3e0c00304c2006a3dfc0e9029d1ef625d801309311eee25f801304c212723dcc307067a0cd23d7c307067a0cc23d6c2c508c510be1148744829f05f40bf84b502f214440b9851302ba079c0f581e30c7a095428c842f06e2098412d825f092a145c29081230d9e0dec28e87b305621eb428a81b50326053a3d6c18903160eb405183a10f16147a367c521092a146400283070a4e0cc419181110a1a014422dc0410c4910be0be817f0c7a095416281790a2205cc11481eb03c60e6421781110a320014130820d00a208e2217c42f0622144c003830703ce078c190820d067a0cd4154852108aa023c13080d1092a062409186e90a2a117c367442f8622146412484b50a26001c18381e3012614743d982f10c8a0de429383d906420cf419a852108aa098401d84950dd210bc22d463d858a0c02218c639051a18f211dc4310475178e07585e2872f03a43db439584c21282114c22902fe079c0f580fb096d08a60be81e703d60e5411480f90a1508a60be83950f5e0e5c11486a30a2d08a6001800503ce07ac11487b8872b0e543d78397000600140f381eb00261eb435187b981f600da3d6c0f9092d0e563d6839502fa079c0f580fb0a161ede07585ec8f6b029431a47b38a26020c28e47b18f6215dc03f84fe8f63020404184f489c301e403a84e08f5f0e5c37547ad872e000c0be817f0dd6006a3d5c4b501c612ea246c0cb091a0f1a20cc12108311ea617a82fb0b7d05961ae816507151e061478696828b001c002814503921e0237ec6fd06610f2e24683ca8f470c2400387a28f4f103c3b781108f4b05c40e981568f470afc15c82708d57001c04886ab01291e8618c80f289630c5c079407b80f601e425845358a6a14aa3cfc5cd0b6a0d742b5473b86120c140a181770e751e7609680ee8f37068c0c5479986560f5a29ac53500f6135233fc13d0cfd1e5e0d6813101f51c660018005033e03f438c80348e93001c00287488f2b00d407e4793849608ea3c8c12502211e3e08380e90a191c7e00180050e3d101620280f48f1b001c002819d0e91161e2c7858d06b2161a016c02d0a611e2e175824b080d1e2625b853500f214aa3c3c16906260e323c2c12300b11de6048809505861de23c1c0d101211e0605b81a103151dfe0d780c28e8b04f42f7434f869e0a0c3a282708537095412f86f2850b0a1414d877d8dea0c023bdc0910ef305c40504777820e14a21a8c3510709081611b82048eeb01141024773821e0cda1edc1f107b51dc605a82d28edf078c0f0813e8edb024c06c476b870a0f523b4c3a907a911661d4870487470bcc1d183c708b20eda203c2d9080e10f621e82cc8ecf021c06e44b98972) (ReplayFast.packedGroup 6 0x1ec42638357028e158c1af84730b59029e27f8043039a0eb42db80a705de0ea42de82db074204142dd814f02aa15dc0df87470ac606640af80e4820b040c27f8043039a0eb42db80a705de0ea42de82db074206742bb87b1037e0584263824f01ca06440cc813f0ac503961db847709020fec21080cd022e00ec08280e4849f05dc0bd85630a3a06641db847709020fec21080cd023200ec2a682078dfe14da0cec3a90b7a07340ac870102aa05bc1b883cd033a04440ae81710a3a158c2a684c70332070c08c820707c108ae3d881638c6e131a0adc1590e020df40ce811f8b760d6c2b1410389fe010c0e683ad0b6e029c1d485bd023e040c2bb40a78146029c0c481a109c5040e0df82ef05b60e84081411f875a16dc1d485bd05b60734184830507420564380815506fa0f340ce811102ba16ec2b1836b0a9a0d6c0cc81c3076e194424081090842153408b81108207032c21e83fc81cb07b43ec854c80bf155c1b9855280b315b41b985688087016402f87a90456010c08f815b0d56001c0488095029205c4213815703c2079407280fb0a820dcc29e40e5860e0c241d881f107420d8c07d85410a5e14a4295810902061b34072415b852618ea08fc0430456017c02c811f02b2056c10281bb02c6032431d420586e60ddc2c041bb8b9e0de42be415b82b218e40e280c90b020dcc31b857c823f001c04881bb0cc5010e11580590612001c183804302b61aac04a80910a9a05c421383b10376042429b811f0cd1056e2df81590aee0dd40e2815b0b7507160a6863882b70b143be40cf800e056a021c5bf0456017c02c80070086033c0adc2c70121033e0ac857706ea16ec16484c700fe18ea021c04300b21aac31d805900861aac0ac8577040a115402f807f013a131a021c5bf0456017c3d48059074215340678043049d033e0e281090822122c20180cf00fa05340ad424f80be1dd42a64205840a00ec02f85bf038a08ac3d4805906120c1c1d080230d7a0ff4201841509160f24190824f0d5605642bb83750b76095c08881c909be16241b181830326158a12bc1250a6d093e02f85bf038a1ea41d0803b0d7a100c24583c906420014029804d0a9a0c942dc813704ad0816002824f040a014a127c22b00b21aac0ac8577029a18ea116c263066108ae02c867683770b1c3be405f80b2142402f84ff02b213d41bc867683670d9c0a1405f80be13f428484ff00b20c2400383070d56025404884f102e20b0c21383b10f8e14141b981090d0613bc08fc7970665017e28484ff00b20c24003830704ee09c408f805f076a140413381b302b2110c21341b389fe13d41bc867a823f142427f805906120c1c1d88507023e053c21384f506f206cc1ab835f028e13ca0d9c27706120c14342874706dd047e283827709fe0c2418283690a0a0d641b9868480bf001c184827704e213fc2848059000600141d083ab09f206ec02f850506e61f2424383e702ca13cc08f8091096605643d883e104fa193208fc2770e75017e28484ff00b2053c08f837900be13d208fc007061209dc13884ff00b2047c04a86450cf61ec414784b30cda058e0bf82150f7d047e0a7805900bf055c0f081e501f613ba02cc0590f5a111a02cc4470456053c184838706e2001418383a103ee01641da81a3038e06240aa80a300fa017c19b8053023e09e411c85aa823f00140298307066e07dc11c84fa80bf001438e8753009e1bcc0894059888e08ac1b18309070e0dc40038003000a0e841d58059036607940e7805300be13e427f850909f613cc27882f3078e0ca4244845f023e13b408c86cc823f053c0788311062a08b4281405f829e017c18c80f080bf1ea4183833706c6017c2c885ab0ada149c2ab8119008a1d5c1fd87cd014602943bf84ea80bf1f74227805f023e150c2868391024215443cb8528823f0114194862480bf16142af85190a9604643ab405984560eac2238363029e0c241c383710742055403e8059023e1ea41278163038a1f74245844f0806033c01d805f022610943ef81af03da045c1c882fb0b0a1d5c28c43918a8e1d5c28641638b2215b429381b90326058c1c887970a810e462d586f30b9610641fd80cf007601140898556849f047c1158447029e0e8412784eb035e07b40968540849f1ea41848387029e055403e837104f207143ee80a30916100c067803b08a21dfc212411f888e08ac1b1814f06e2001c0018005074213e427f850909a213cc0dd82f3035e0f1c0f6844f023e13b409684ee823f045c0dd875680b3001c1848387088e053c0aa809100fa08ac1d58371000600141d0841d07220bcc08f805906e20e840e287dd014a122c2c2840305f6033c2a3803b00be044a08fc3a106e201f41c882f3000e02442238309070e000c002827900b313e40dd83c709120fa427d80050da61ab4008801509da124c027824f023e017c0898059008213c220ec22b0a120eac2c880a503720e840ca8309070e111c0a7815500fa16fc17a80cb0e260ff21c8c4ff0b12029413c40b181621d92115c3070612111c0038387029e0ec40e3815501220b243518309070e111c0a783070762071c0aa807d075e0dc41d08465045607a40c480a309de150413cc7a9038a1232115c307088e053c18483b1075e174c1848387060e0ec40e3822b06420444223814f000e))) (q (ReplayFast.packedGroup 6 0x1418e806702c6033c02180a503ae044c08786d9065e049c094861d0242193c07584ed0a3200fc24a40a580ce058c3228067019e010c18483cf079a0e140aa816f02e204843e0813b01ca1432038c005009a0964029406782c6033c17f8249005e010c1848007060a0c1c03e80950122074c0b88157079a0df40338275014a0ecc038874706d602f428085c30aca0bd415786d508de0fac16f82870b5d02f617f824902820abc15680bc82830b6c174841f0f8a0f9c05e86d5050e158205ec2870b6502960e983a10752095412d814904be05cc00280070176092413080a5055e170c282858d0aa616a42e380ab064e1972052c00500a6001c05d80a50a02162c2d285c1094e153c2cc81b9064e00fc3e1862f05ba07ca052c00500a6029427d8503092613c4193845a814b02942c28593015606e416c86ba814b02942a385490156101a052c1c3008a0fcc30f82cb0c5901c617f824906120c1418383b30b8a17343a382af06d6096c2cf82d90f8a0a1c2da40678086001c04a81d3012205c40ab837d02c6033c017800507420e9c1d6806700e2050405280bd0ee1050617f86a2814b06340038095012205c412480a50a0e16d427485cd0b3e0bd416e81a7083e15ac1f38164814b0634052825502e502960038095012205c403e8249014a028c16940a586120c141b480a5034e050426a418d855e0ab42d9417385ea0bc427d40a5814a0bf420f83eb07da0f9c23f81730a0a1b5427941738196076c0dc8587076d029616f82e30b2901c617f8309000e0c1400282d3016a1c8c143406780860eb41d38007012a074c048817102ae0df403e8163019e00bc1d08265090a01c4052817300ce134427482f505fe092414a843307c60b8c35184dc80cf001c1848003060a0014391877901820a24033822f0dad05ce0018005055e139c130825b0dae0302052c07d0492001c0b9818d05ea02940dc80cb07fa0ffc2068439052a0abc2e680f50ef20d5c10c8288831b09242828507055e0b9c37d82f104aa13ea0b9c4f70b1a163c17a82af05ce1bea0b1c043000e0dc40b180950f4a02420b1c371019e1bd401780430612001c0ac8163090a112c13883ad0c7603241498173038a195427a856f014a136a0b9c0c303ce11ca0b5c0050639058e1b88159019e1bd40178043000a040c27a816302d60a340b98573031a013c03080fd0a59063630a8107007e151424e81d70ec505ce0ac80050d6209642a2804d020e18520b5c15909ea001418e826104aa05ac30c4163819e1bd40b1802e82d7127401f857282c70a4414986648207053421840cf814e040c067814784221df2067c02f019e03240818147000e025408f815f886219220adc1090c3505260028111022604a4027414786120e4c1c241038c7a00bc06780c9000e025418483850206051c07985130a460ddc32241478612033c1c28007012a00bc0648645019e00bc0648007012a047c21882130ef9047e3d183008207033c0178007012a0324075863e819303243d884b2819f00bc021800703a6033c0f5814f02de05b40b8809102b20f3418081110f460c24182810304360afc111836d023e06343f08560823f047c0a4810904fe03a427680810969040e18483050692040c099821d057e0db40a3811f0292042407585f0829313f404084c4828f0c14184836d031a15842d985b1062619fa099c5f5026604ee07485e28267042408fc4f1010212ea081c4ed096a02042888309060a0afc1b687e0819f010c0e9800702aa0244053c2c7060100be01780a7019e0c02053c043000e00bc04a81d3012205c40ab83cd014e074c0ab837d020a153408f80ef0a3a04841a280e90205048612f818e823f047c09080e90a3904860968536823f153437a814909fe001408f80e702661294026803d07ba177208fc54d02060d041a141038a3a16ec18285b906360c4c08485f2814f010c003802f012a074c048817102ae0f34082854d014e03960838742814f001408f402f89fe010c184802f014e0f3c0aa8577070a0394081411f80c60132082c005063a044a081c043014e0f3c1e68641021215343c88536814f029c2dd863b02b208aa072c07f02c5029e0ac8577005e029c021810502060e9c0724103871205642bb8309060a16f408f856306d60d6c081411f8b7a13fc0ac857700fe131c1c485890612001c182800506a2069c2d68369016a138c1ac80a50cb1041601780a70b1213fc0218007000a04141d3811f034e02d43da84e2823f16f41c48309060a047c2b1410582b203942bb402f89fe029c2c481b90086000c18281e303d6079c0ae814f0b760414263813b0ac605b40ba87b10a3a04840a38195032e138c29b85bd01f200bc3cb801b06360e5a090c119024215340b985b8828f0ad4210816b08e200441cb831102860d5c1c7413b820a131c0a785bb03d6078c27f80a70b1206e40218193027605640b78371079a1474088854d023211d41888313068a16e209dc13b020a131c0a785bb014e010c18483050aee1ec41c280e5074e16f408fc36b0dc504160a785bb014e010c184830502e205dc2bb83850ac603941d385bd06d60d6c3218103829a1a12072c58909fe001c00285b7017602ac32d814d0c69029e02183a90b7a040c053815b0f62131c072814f02ee047a072c10300860ea42de80a702b6) (q (ReplayFast.packedGroup 6 0x76e001800503b600dc06041db800a094c02881c58eaa04420dcc01906a600be1848307015e00ba0d8c003000a096c0d880fd04c200d20d8c25f04b609840c6c53f031a064a0cac0630141064607e81910a7d064e0018005006a09aa0c8c0fd031b0c7c29d405b80b6048c08d855083070c243eb417b83b200140f58151022205c60288702805b097c016402f815a0eca016c02d03ce07ac01780fb04b614c2017c02d0032076439e8133005e079c0f58171063e03ec1e0853e82e3079c0f580fb0a75057629d831f0a7d04ce1318132805f097c01681e703d603ec0178496820b020c0af402f805a00bc0038309074e09d400c8459029e0d5c17f8305020a0c6c0ba82170e69041601681e703d603ec003830904ea053c00c873d03b21bd429b810502da05dc0ba87c1029904161d0832103ce07ac07d8537029e057400c81050a7a05c429d853702ba053c29e82af024605ec1bb838b08e214ac091852f032606d4210417b800e15e4289817b0eda028c12a825b020605ce3c5857082e3058c29d410583ce07ac07d853b02de079c0f580fb029e057419081050a7a058e157831302c60e3a082c14f0a46147c15782e9064209241838255066a146422a825b0076041428b41638d8a1ba2017c02d029e00640ec86f50612001c182836b02da05dc0ba87c10eda0484242802f029a1474263815b80261eda0a6c0070126010c2918513096a0ddc022c0830c91010e09d8045010100be0038093094a127424a848f010604ea016c0190e7a07640038157005e00b4372876d017a1754021414189221014256402d84b6006439e802f03b20cf40998003000a00b405f81ed01eb06ac3ca40bf824a03d2016c0190e7a00bc05f81d9067a04cc0018027005a02bc34e843e819f15c42c180cf0ab900b600c873d005e02fc1ab81d9025200b207ac2550f7102fe19e82ff060a0c1c1cd831b008609540938334805b0cf4051801902660c441908249074214fc05f84d5080a03d4016847d088212a205fc0a3067a0c4419082ff0742045c0ee81ed030e010c0d8839b06ca0b841db847d08fe117c1fc8141017e052e016849682831394374849082670c1c12c8119008e0cd2094c007000a11641d380b8820715cc2c2855f019f06d420d402f84be00640ec802f0e7a033c08181290dfe14ea094c3070329040e08c82ff073a0c1c08181950dfe14f208cc30704b21d8c19a410382060c4c1838255066a043c37f81270a15040e0ab832104920c1c08181950dfe14b2081c2af02c20ddc319838d020e11b422f86e90676126408b810e819f0c1c0ca801903b2081a017c2ff073a00bc00c81d902ae1cf4190803b047a02f407880cf0dce011c08181190b7614742dc81410949046608c81290b8e12ac0758132825304a40a581410b4d04a624e84a906ee04a20a5c25b029605042cd414b85e20abc124810502960e9c1698265029a0ddc2bd831f0afd053615786fb052a0b8c21985c908ce1e1a0a5c5c102830c4c099c0e907e9046612485230a32148415782f104b6145c18f8525020a0e9c28f41058f260b64211410380760bfc1ce86f500321214068815f0b7614742dc84a502760c4c00883f4819f08f4002830700a2098c19a40bd847a0014067402f80321cf40ec86f5000a01f406c8703047a00bc05e81ed019f04340328050817b006424281d902ae07a407880670aee1474042c14d010303ac3404067808a0156336828f0cf5011603e82910526040c34480eb0a2500be11e801900fa03640ab832105fe0e84188833d0f72011c08681ed00860e6c1ab843f077202bc01785b9094a16f437484e308ba103407a4043867a0c1418d822101dd00be03e8191030e0cf418880a306420bfc00c8003000a0e841cd8357087e0ee4057825b044200d43df80fd03620d94170802f076e11dc23e841308be010c2bd86e90939010e041814b03061302017c57f0106133200cc02f02c6019c040801902b2192431b80c88033019c06786f500860f3c1e68019010a011402a80a5824e044202ac071048d01160a48071008a13ec2a58055094200f40ad405580aa0e52022c14900e2185c1308041808a13c40208492808b011401f8498810b019c04080cf00860f341be801904be021431b87c0810b1efc1308005063a09540898085014a05e42f080130f7a128419384a8814b03a42f24085822613b424a85210a321434193803f0c350066021808106fa0f3403380cf005e03243df81050032004405e825f02d602142a2857b04c2095424e8573007a0c9c07583f48103019c067802f00860c24052814102320f3c1e68385022605540b7817102421f040b98081026613b20b9c7c1024204cc25a4119828202940338163019e0bfc017804302b2032408c817b0032027a0b2c633020e151208cc159024202f40c6811909ea14140b28113065a140c094c3130d0104660088121010a15f41578173023215140eb8113021e1ac4190832d025215cc2bd849d062600fc1fa41198022040408c8191033a0f640f283450af60c4c0838632833b0c1c1e881ed067e065612a8334823304640e181690492077c21083e908e20acc3c3849d04c615ea0b9c1eb03ce05ca0c6c159017a0bfc04f81eb03ce11540b5808502e703ec296416b89ea059607184f0828305ac06740bd8a26021427640a5819e) (ReplayFast.packedGroup 6 0x8fc1848385031e000c0a687390036010a0a6c23f06120e140c78003060e0cd4023801b029905ee1828309029e04f61b68129805a1f2a090c06d0a55005e0f3801702da07ac07d802d060214ac15f806d80f613842624033857e0db200bc02d06020afc003809303c6006406e8033008e1db4036802d002e053c0c08309070a07ac182830702860da40948065066e0d1c1418682806700640f180070eda01b40fb8485012603740168301029e005c0f381eb01f6000c18280050066006c028823302960afc0ff8309070a0c14112831b0dce01942ff86110c1207f4305406d802e00b4180814f03020c24182814300da029615f836880db005c0a78003000e024c0f1801901ba012400d800503ce07ac07d8033009608dc3b6802d06020c241c2812900ca01b411a814b0bfe176c04b817880db079c0f580fb0436082c1a5830706660484309868b003e080200bc00303ce07ac07d8005003200b400380a5002e00e40b7809303c60c0406e805d0462086c079401783d6005c03640a5800e05d40b78093000a000c0f381eb01f600cc0168233000a000c0f381eb01f600cc184814f070a00640a580a500ca183a052c309060a1f54094852b06d604f4302402d84be00b2034c1e703c60c2418383b1075e02cc0c4403186120c1c1d881cb02f500b61308019005a00c4052814f05fe0c240348311073a0e1c0e8818304aa05ea0c1c25b003200b417f8031029e01a4188839f06120e741c381d102aa021c05286f506c61f3c1dc81ed036203440898247030506c6016801906160c2400383070d4e09bc1da419382721dfa0c1c003060a07fc0028051044a036c3e08139025a14d20bdc309000a0c1c1d883af0166135c353805103d20442034c25b00d1058e18483070dba04b41d881ad03d9056e0f0873080d300640168031014a053c17f830900d20e1c1cd816302ce03f40a58309070e150429b853b0a5a0de430981210646056c299416786120c1c09c80c5077206841d841638006001401b8035035604e407d81e5024a06d406d4069805a0064001800500d203f401a81ab018604e61848307015e02b41da40698062053c00c81d102aa00b4052830b0612001c002830704aa01a402880d1022207a421a83b1076a0f041b0826e80d3095401680a502260a0c03482210d1d01a600c81d101b600b401880a502260a0c0a7815706e20924184830707421e8409c81ed030e0ec41b183b90a821b3c24d806901d21d12034c5630ace0bcc03440a5860e0292018c02d060e00c4052c255066100c6016801906120e0401880a500ca1a4c12a828303aa1e4404c818f0d220ce429d415b8096044a090c5410a760c9429440a583a21aa2032c121037616ea018c261061200b41c08019000e0c1c01880a50126056c11082550662026403280dd03c60794078415b860e0954198809900ca03740f181e501dd048610285bf06ea15da052c1d10e7d02660ea80a480d31acc1e24031861200b41c083070f82095419880690062149c290851d0a320dcc191869280631f040c780310952056c2644031805a1f0412a8069060e0cc40c7830907020c4c0908163099e00c404c84c282c7004c2f64121895e12941ca837301330c8c34f4069860e0cc40c785cf0b8e148c2d483230be900c626384cf06e6132a016c01903b200b41e6812100621b940028261038a06d2032c005036900c6090802d00ca0f3400c81d9005e00c406881550e0201a401781af01f501a60d78003000a09840bd8253006e031a018c121003200bc0d780af090a028c12f802d00ca0df41e6837103b21bd417f824900060c1408987030ece091c03e818303da01a409780310ec204b40c7822503fe0a1c1d0835701fa00ac0b184c30942026428c41638322058c255849f094a129c24782b505e2101a0b1c099098e132c26484bb02d20c9c0b1409982ce004c02d83f107ce0fdc1f08099056216ea0c8c523096a145c28f82b50f1501a60908019005e06bc0ec802d0e06060c0f6848500ca0df417f830900060c140c88069004e08bc1e0813f0e690646090801901db03b40174121805a01941be825f079a006400282610362064c12d8121069e095402886e5032206e6003800503b5064e0d880fd032606c4130806504be00b400c825b0371076e1d383a9017106e61e681d9000e001412a817b02aa06e408880510dca061c05c83a7032106e60438305000607fc0f4818d07820d9c03ac4d50a5601d425b419384c200b4032837d04be0f3400c81d90dea0bfc002825504b608940bd8155010e1f041a780f100a207a409686e5090a064c1e0818c83270c24182840f0e69052e0a584d4832306440c941b184c2000c002825b006906561ad840480cb00b400c81d905fe0c240038005070a053c0d883a70752019405c86e50eda065400c81d9000e00140d883a70752019405c86e5061200b41c2836304be0f341d080a90f2206d612a8050815314ec29684d50a5e125c2958539024606d4054841a80cb06c4184802d070a0d8c1d4814f079a00640ec86f5074206bc0f6811700ca1b9412380a30472040a032c309005a0e140a7801903b206c40d781ed0efe03440dc80c70c6e0f04101825b00ca053c37a8003060a001401b81ff0ec208920dcc361078106c601683cd003207640d8802f0dca06e40ed80610181)))) (q (q (ReplayFast.packedGroup 6 0x5f426c404386f60f62019c003000a005c01686a103ca03740868051013207ac01982bd0ddd00ce00b82b90602000c002825b005a1a840f280dd007200dc06c81eb03d200cc06380170572027c1808005000e02e416782a50eb6082414287888067005c15c802d03d6027c35081e501ba00e406c80ad00e900b600b82b90602096c12f86a1000a0c1c1d0802d05520a9c107820d0066014418781d5004a028c167833100861da40c280ad030e053c07d814b008e14ac0ae859d09ba06542cf4047829e03cc0bb8397008d019e009849e808f064428c4043802e0a9c1aa82cf01e600641848007000a0c1c1d980b90d2a011c0f6809b03660602019c309060e035c38187ab08f100b600b82b90602096c12f86a10006001414d802500a2035c38180dd02720a0c0f0803501f2052c301402583aa044200cc017000a023436f81d10e02056435082b906020a6c130811100a1005e01683010f46019c0528017005a0c0401280330032010c003806b03b20c241c287850f960c1c040806c814b00640338025002e00b418080330086001c03580a5057e01ec2b040a584ee005c0038019005a0c0401280330086019c035807b03b20c241c28785097a009418483070e121364040c0c30efe0684397406b83b20b241be876c80cf006400b802d060200cc0c18043800e1d2c3684033860e0c2400c80250faa1c9c1da802d06020c2c00382bf04dd00960168301058a0064012801700ce00bc016830106120c1402184290065010e0d583c0804b019c0168301002e00640038081058a0afc2148043004a1b643a58093008a1c0c0324025808600b418082bf060a0c24162801700ce10a41b68025090a0914108820b042603cc2358136808700b418082bf058a005c03380810852006406a80d102aa01ac0218045047e0f640324081805a029a033c067005a0c0400b82bf058e0b14090807b86120c140a1813f07720da2021c017003201ec06a8155090a0c24182836d008501ee012802d048101ae00b8309088e0f3c0aa838480cf00b4180801700320c24182802f008e019c16482c3027e0db41e04067803204e40ec8017004a00b400380670e06024c0ab83cd0485019e0168301058a006409c81d9002e121418480d102aa0e141ec823f045214b40828536804b00b418082c50049011e0d7802e80730014097812500a1009600c806b01aa005c0688155005a0c04001804700ce01ec09c808103da0094119803881030c2418383b90fc501ee0238309003201ac06a801701a205541c2802d06020c141ec810d03da0ee40524067808e0c2400c806b01aa005c0688155070a0c1403383d9021a07b40d681a506d5019e184801900d6035400b80d102aa0e140fb8485060a0014183806502c60204198831b0f2203f4028828300ba1a2c32986970d3e037c2fb40478612006403580d5002e03440aa838503ee1214016830105560c1c1d0807b00ca011c0b1806701020cc43c882830d161e04329408186120c1c3cb8131030e0ec2033c309070a01942dd85770b7e168c28e816103820bdc1e3848701020f9c188838c808f14dc00c807b02720c2403580d5002e03440aa838503ee12140168301000600e41188233004a1c7c077821b00ce04a201cc309070a01940018005007214b4303814b008e0aac29984d50a5214c42a082f7037a0ca412582e508d101ee0a1807a825307dc184838502bd01ee0168301058e01ac00c80d5002e03440aa8129005e07dc242802d06020afc021c309070a010c09e807a821b0014183810d08c104a60dc81af078101ae0168301058e01ac0a18007003204a43818093002e07640ab837d00d600b418483050f960da40dc81af027d01ae09480170032076400387030126055c1be802d06020c2418280330252005c00c81d9000e1c0c0498157079a0dc403e81f7090a00b418082ab057e01ac0b98179047216820bcc23900f2130a0b9c563097a15842af8567049a01dc26c80af0aca0b5c3e24137822601a40b9406b80061f44035801b044604dc3ac406b8fa20afc089806b0686086c0bc4129805a0c040948183858a111a0bec06d0e1212f2094c17d003204e40168301002e1d2c0c180dd03c20b1c0948301027e0b140224183800e1b420bec019005a005c1b8874b0c7a019200bc02d014e005a0bcc17302f21d140bdc4c50a36004c251417982f201e425a417981d203ac3a282230cfd05ce15f85110a86158407480eb021217c4111827e829b041c318862880d3063c33f870d01d6041c2864045800e024c184838500f6011403684bc808b0114034407b8b5a01ec2b1413d820a01a62ac80790ae9010e003809306120e1426384cb097a131425f835d06ee1a3434c828f0c85005e0f5802d002e010c1a58069062e04f2034c019032601a209ec02d029e0c140f580430696047c1a386d9002e079c00c8309000e0e84373832b060207dc15582bf043604f405180af005e0f04118836d02da024c0a6817903ee05cc2db85a30f16165a0b9c17d020a05cc2bc414d800e024c0a6413d83ce030a021c01703ce006402183c1005e030a021c043060a0c240a781750279010e00b81e703d603ec0a781e300320c24003817b02da0e1404980c3090a04e41ec8703047e010c0a6c4b50a3a1ecc0af404383c60c240a7838507b214dc00380930e06) (q (ReplayFast.packedGroup 6 0x143c2868008803f007c1ef403f8e0a0b4405d403d8412082c180403b832e0e8a01ac247006900ce13b8066806301bc3c1401980de024200bc0fd025a115a009c1d5039e023a008c0170572004400c80570062004c180826309de14cc01f849680270c040188057007601ac01e80110032005c1848003060a001418383a1008601c4379833108aa1f641e8810f0232055c12d803700261f04107822102fe19cc06386cb081e06241b6826d0151004e018804300ae00ec183833107a21bcc00c807108aa055c00b800700260834060401384b600c402186f300ae00ec00c807108aa0c1c19883d102ae00f400b8007000601f40098751054d004e01880430006005c01e86f304b601f4008800500ae00ec183833107a2046401b801900e211540ab87d900d60a7404f8033018e052c2ec850b0276004c3dd807f092501f6112844d0ce5015e00b86a100ae010e021801100320c04002831d022614a202bc6a30032005c002807d0dda015a03ec30100220c1c00283210032000c124825f0de60cc419a83d108aa1f643b18157006e13bc299852d05f208ec2fc81bf0802052c06680a30189010e18381010062010c19a825f0601010e0028019020200c40214071860e0cd4131807480d7005c350801900fa0404180807100d6005c37680750e8501f6008852900d600640028113063a0c02035c0170d4201ac00c8301060e0cc419b800500fa1ebc22a813480cf019c3cf83590ad101f611e822d00ad01ae00c801707a201ac180406d84e61d6a035c30700d60cfc09386a1066901ae00283070d420ae43768301009e097c395403d802e0ae4350803d0022006400283070602096c18e825f066a1f641e0815d0a61019e1af879e80b7018c08c403d802e1a8400c8309060e00f40a481e10782137a021c05301c900f6002801900a6004407285288023005c3768010806b08e4072854a8023005c15c8035035a004401e8301017e03ea01ec0170d4200d43cb8019000a013c0898075007a01061418624807b00d41808011035a1e5c110803d002e1e740c7815b008500f60f580fa802300d40d68011025a03ea008c15b00d600f40188019009a0c0400180fd0f2200d43cb81ad0036019c1418011003200ac00b83a10492022c0b580fb03d60af403e804107de016c24c80e30939010622783fb082216042d580410fa5019e001800500ce0c0412d86c080d700d40d6879701fa00640018005060e056c02b86ff066a0ccc033830104a61b0202bc5d1009d00f601a81ad0f2e03f40158495089214841288123003213b41d0850d007a015c1f7844f07f601ac1d483a70a2a147c17780ab0eb901ae35b84110a4d00d607e8003000a0c0401a825d0e2a115a026c005009e044c2fa806d01d601aa01ac09b01fa056c18082490056006400b8003000a00d40d580fb022e07ac09681250186029402181a7009902961848307075e02c41d8404d814a0014026818f019e035c06d80d90b3a0c4c31140db8a06171c25485670b92070c0b4805703321be206cc62306260c7c2e640d78aa2155418f8548819f033c350806c819f063c25c40c3800a03f40018035035603ec09281eb06020c1c0ce833281831d3c15440a58a4a145c18f852081371b8400b408183d6028203ac04109f6128401e854a80db0104085854a80d703a42ef40678032001c00283a9074e02ea018c6a1002d006600b82b90dd60062016c309060a0da40a140198062006400b806b005a022407e80748063006407680c0805f047409184988033000c002801705720c0412d8037006a06ac015803100d600b412f86a100320c2418283070742056c07d81170072049406d8335014604e405780ad005e0f640678103082e0a7c1508735073207ec17582d901fe0b3421d842c80630c1c00280170d420ae4180825b04be000c0188035006e06ac0ad80fb0072049406d8335008604e2018c06b002e0c1c35082b90602097c03381e900da0cc401883c102ce0d8404040998a6614ec1918540810303f429a406d80ce07a40f280fd029e005c0168089060e1a8415c830104b6097c1d0837b0576010c1ce8357066a02f4110820d06321abc019867301460d543e380c70296142c2ec80130281019e07e814f002e00b404483070d420ae4180825b04be000c036808103b2010c0f683350fb20344060814b00ce1762040c0fd002e0ae4180825b04be1a840028307066200940188051050601ec0a58139035e031203dc0fd0eee17f2033c14f0006005c016808900da03bc07e82b90602096c12f81d9057607b41dc806680d7005c0168089000a0ae4180825b04be000c035814f06c610a401b840f0ebe052c03680ef0bb2019e019850b02ba019a036c2b906021bbc11080f080d701ac00b82b90602096c3508003000a01b401b815b04d200e406d406d80d6005c18386a105720c0412f8309060a01b419881d9028601ec1b486c909060d3203dc0fd002e0ae4180825b00d60c1c350802d0112097c03683310182052c0a186f30612001c1b383a704e601ec1518175041e00cc2ec817b00ee134c009849080db005c00286a100da1e9c028406d8ede036a035c02d01a2034c00b80050d420ae4180825b04be000c207810f04d200dc3af814b031a0c1c19a81b905061832019c0fd096d00b601681e903d604fc019404780da) (ReplayFast.packedGroup 6 0x56009825f002609840148019002a004c00d808b07ca044c1418027002e083401a40178226001c0018005002e03cc2fa80e50085005e002801304b6000c00b87c0804f006c014808b07ca044c00c828300260044001825b004e01ec0a586a50155006600883d703b20062014c0130036022c0088003060e0cc419a81d7003200a406881330fb21bfc01d4033877e02aa014c25b0025006600a808b0022001c0478018802b004c12d8033005200c4002801b00260c7400a803f022601d4020803301160044003800507a60f5c3ed81530176025414f82d0807f006c0458011000e000c002830706620cd43ec81d703161bfc05a8027018d00a6014803184be004a014c03300260bfc0458007000a00a405d80a5014100a601880290226006c00882d1053a00d2016c261002500a601980130036022c08a83e5029200b403081e1005100c601f80330036022c0088007000a0c1c198833503ae0f5414f82d1006100fe019801305fe001c038403380260bfc01f8081007e022404383090256022c0688087011200fc0cd80d3021e00443828033008e012402581070aae19f42a2404b8f1e17da024c01b0092004a023c01b00260124312403f8112022c069808701a200fc023404984be0a0a023c309070e004c00d830704be0cc40898283008a05fc0328682808b0884009403f8036004c045801100060c1c1eb825f02660cd43ec86ff04b600ee01383bf007d00ce00d808b00220c1c06980568063051405d4013814e004a016c02d003607240128148805b004401840138c7a0124025802d03a2004c0aa81e702de05b401d8301008a0afc0194045860a0c241b582bf01160c240038047015e031c139805305720112029c0030e41011600d81f70c8619ac33c85ef051e025c263403b82b20c2436f87030701004e016804906120c1400981510f960da404d80330ce9004e045804b060200b404680d10092006c00887050e96004c052816d057e00ea016c04b0036022c0088007005a0344049830105320a5c382801300fd00b6025808b0612014c0578301005a01141608046808b00b402580530602022c05780110e0a011436d8046808b019415f8044805b014c18080490022050c016828105a1014e0248309060a014c0a187cb06d1014e02580490612006c0088007060201a4382805900a607dc13a806500be0154324406986120ae41c24053860a0c241b58011000e1c1402c827500ca114c022404b811600441848007000a01a405b80bb028a06840c581cd038e0e0c33b801b060e0cdc002805301ca012a02cc309000e0adc03640498022012402c808b000e001403486a5017101a608f80a880bf02442df405980221e6a025c5570aa60dd42a24049802207841df401b8f5a006a01fc0fd015500ce019804b0ac100c60f281e90315006e12a83010116006c35082c7006200fc0658740807f006c00386d1057e00fc0b6809a807f1a84003801b0da2022c16380310032034c02482bf007e02b4023404980220c2439984550702055a01fc305057e0c241b6801b01161a84163801901a6001c3688031002200fc3cc83810e96079c1de803b80760124025c0330f3e0d6c2d9404986120e04182836d0d0a012402f854c8093041c313403b8ac6156c2b0854300b215b42b58033036e0b7c01d403f860a0afc184836d058e022c00d86a100621e8c18d803f009201a42a1856101d60532024c2c70116006c350803105a900fe28d84b500f2144200dc01b02b20c2435087ad0702074c0aa81e704aa0c0415f816d058e1c0407d878880371a84184801b0f5a0e1200dc6a10116004400380050036118c3d182c500ca0f540e6803e80371eb402580770d42006c23187a3009201540a38084809302fc07582230c9d006e12a80830602012c0738003058e088c00d864900ee012c35080c9009203ac38781648107012c03b82550d4200440418301057e1e8c2ba80bf01921c142c080b30ade0304168857881830e94133869a8167022c00880b3015a1e3402240bf81d2179a041c255014d012e12a83010d42020c28980bf01860194324858100ee15f416387a3018212fc06480dd0092012c24e8545018a084c02a40c5823603cc25883110af60c9412886c681870954008830101820f52041c07704aa1a8400880c30e0a0c0406286490f460b1c04184b500aa032e0a3821301e503160328379017e149a061c07704aa1a8400887ad06020b1c064864900ca0ddc1ea85230183078c0f280c080ef09543508011061215dc03b85bf0e660c043d6854d0ed6078c0f280e30a3a0306077822301e101de35083c300ee1eb403240778d4201dc12a80c1014e0242060c08b0022001c00280b90e92067c29b40bf829e10da048c5b706120f0c1c38011012216241d28686812316dc17685770382022c0518011015a02440a284ff0196153408483ca80ef1a841e182550f5a0c0403282c7057e131c2d680bf00ee138a05fc30907860e1c04580af01221912058c017004d02ae0ae826a8137026c09f40a980220b42052c01103c6079c0c5409f8a42149c1918518813706a401640918f6203242634013800e0c1c08980130df9023e1bf808e8117019c11386f70cad01fe1838337006901f61ef806783de197c01e806680e31dec04a406b81ea03ea033c1f10cc5015e1ea87728087))) (q (q (ReplayFast.packedGroup 4 0x9c009801b0022000c00280070226018c02781d5004a1e440f48017806e00ca003c0290062005400982ff0036001401680510056001c00b809d03d600e2003c0190aa200bc24c801b0a96001c00982490116028c008828300821f6c27880750a8e0be435c402b803214a2014c045004d001e009803104b600ac01380150026022c0088007000a03f405583bf0d4a068c0f0814b016a018c06e40278026097c01380130036022c0018005060e0cd4014812701de079c12d82610162004c12d801101f200ca014c01304c2009c014801b060e0cd400a80130e1e096c01f4029805203a4014801304b61edc0098027017a004400d8307066a0cc436181d700060c14002830d0636053c0f6871101fa0eec05540298026009c05e825b0072142a013c0130036022c0088003000a00c4130825b004e044c02780d5004a1e440f4803a804f001400d8013005209840138051006900e6001800500d500a6009825f01e6006400d808b000e000c002802d005217d40218113009e03543c8850a805303cc00c801b0022001c00180050052010c385809e805300b400d804d003601040898025007200a2020c015003600140b882828053006c00c80110a521c2c04c40198032004c0028101003609840284027841a004a00cc10100360c1c018833501c9) (ReplayFast.packedGroup 3 0x1ca4310401f8e5a1afa009c01f002600842fd402b804a17aa007c00f04f500a6039808a804f195c03784450c75009600b82150ce1008e00185ea803f008c32b401781d6005a00dc0e9002d001e0fa80068033008c03e4007801a001a00bc06706050056033801e8017019c37b40038006002a009c00308f5004603382268013019c215400780060022002c06701ed000e009825b004e0054009801b0022000c0028031000e00641108017021a00e401b80ab077e079c07887170f81005e00c801b00620c1c00383350662075c0088003000a1f6437f80168033006c0188307000e0cd419881d7004e016c00940078062)) (q (ReplayFast.packedGroup 2 0x102a001c001004207e41328011002a006c00586010e4a008a000c0050c42198c00c8003004e0002001c0030cdd000632f86630022000400e8007005d000e01480030cbe1d34145800f0cc61cb41ed400380061984008840901c1000e0fc802f001a000c0098017043e00b2017c01b0bd500b635f86668043) (ReplayFast.packedGroup 1 0x6000401580e90e0d000e00080250006006c2f44003807a000633180010006008400f808b0012006c33785eb088a017431d83e5046e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15027 : (runProg 5 (evenMask 217) (s15027,get4 s15027 0) p15027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h100 h101 h110 h111 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6501 u25 25) u37 37) u89 89) u101 101)
  have u80 := (R (R (R (R Z6502 u25 25) u37 37) u89 89) u101 101)
  have u64 := (R (R (R (R Z6503 u25 25) u37 37) u89 89) u101 101)
  have u128 := (R (R (R (R Z6504 u25 25) u37 37) u89 89) u101 101)
  have u10 := (R (R (R (R (R Z7240 u25 25) u37 37) u74 74) u89 89) u101 101)
  have u18 := (R (R (R (R (R Z7514 u25 25) u37 37) u82 82) u89 89) u101 101)
  have u19 := (R (R (R (R (R Z7580 u25 25) u37 37) u83 83) u89 89) u101 101)
  have u54 := (R (R (R (R (R Z7707 u25 25) u37 37) u89 89) u101 101) u118 118)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have u22 := (R u54 (R u21 (R u18 Z1102 18) 21) 54)
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have good : Claims4 f s15027 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R Z1788 u3 3) u36 36) u51 51),Z3464,(R (R (R (R Z6984 u25 25) u37 37) u89 89) u101 101)⟩,⟨Z519,Z2165,Z3879,(R (R Z7721 u25 25) u89 89)⟩,⟨Z1148,(R (R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112) u128 128),Z4234,Z1148⟩,⟨Z1463,(R Z3046 u115 115),Z4510,Z1463⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),(R u100 Z1863 100),Z3619,(R (R (R (R Z7120 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R Z617 u74 74) u80 80),Z2235,Z4018,(R (R Z617 u74 74) u80 80)⟩,⟨(R u32 Z1219 32),Z2787,Z4298,(R u32 Z1219 32)⟩,⟨(R u96 Z1548 96),Z3105,Z4622,(R u96 Z1548 96)⟩⟩,⟨⟨Z310,(R (R Z2025 u101 101) u111 111),Z3759,(R (R Z7349 u25 25) u89 89)⟩,⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R u112 Z2280 112),Z4078,(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1355 u82 82) u89 89),Z2885,(R Z4366 u22 22),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u32 Z1579 32),(R (R (R Z3210 u110 110) u118 118) u128 128),Z4694,(R u32 Z1579 32)⟩⟩,⟨⟨Z383,(R u112 (R u100 Z2074 100) 112),Z3830,(R (R Z7694 u25 25) u89 89)⟩,⟨(R (R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22) u50 50),(R u48 Z2361 48),Z4162,(R (R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u32 Z1420 32),Z2984,Z4442,(R u32 Z1420 32)⟩,⟨(R u96 Z1643 96),Z3326,(R (R Z6771 u37 37) u101 101),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R u100 Z1845 100),Z3496,Z6999⟩,⟨Z545,(R (R Z2188 u74 74) u110 110),Z3884,Z7776⟩,⟨(R u21 (R u19 Z1161 19) 21),(R u113 Z2519 113),Z4250,(R u21 (R u19 Z1161 19) 21)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3052,Z4530,(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨(R u65 Z231 65),Z1924,Z3644,Z7131⟩,⟨Z628,(R Z2240 u111 111),Z4034,Z628⟩,⟨(R u96 Z1235 96),Z2807,(R Z4314 u22 22),(R u96 Z1235 96)⟩,⟨(R u96 Z1558 96),Z3135,Z4638,(R u96 Z1558 96)⟩⟩,⟨⟨Z335,Z2030,Z3763,(R (R Z7375 u37 37) u101 101)⟩,⟨Z724,(R u112 Z2287 112),Z4106,Z724⟩,⟨Z1360,(R Z2891 u128 128),Z4386,Z1360⟩,⟨(R u96 Z1600 96),(R Z3235 u64 64),Z4714,(R u96 Z1600 96)⟩⟩,⟨⟨Z395,(R (R Z2107 u9 9) u57 57),Z3860,(R (R Z7701 u25 25) u89 89)⟩,⟨(R u19 (R u18 Z992 18) 19),(R u48 Z2402 48),Z4182,(R u19 (R u18 Z992 18) 19)⟩,⟨(R u32 Z1431 32),Z2993,Z4458,(R u32 Z1431 32)⟩,⟨(R u96 Z1649 96),Z3335,(R (R Z6829 u25 25) u89 89),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨Z141,(R u100 Z1852 100),Z3572,Z7020⟩,⟨(R Z560 u67 67),Z2205,Z3978,(R (R Z7806 u37 37) u101 101)⟩,⟨(R (R Z1196 u83 83) u85 85),Z2628,Z4262,(R (R Z1196 u83 83) u85 85)⟩,⟨Z1519,Z3080,Z4550,Z1519⟩⟩,⟨⟨Z293,(R (R (R Z1971 u101 101) u110 110) u118 118),Z3684,Z7155⟩,⟨Z654,(R u48 Z2249 48),Z4050,Z654⟩,⟨(R u96 Z1242 96),(R Z2834 u115 115),(R Z4334 u22 22),(R u96 Z1242 96)⟩,⟨Z1570,Z3153,Z4658,Z1570⟩⟩,⟨⟨(R Z349 u67 67),(R u48 Z2050 48),Z3769,Z7392⟩,⟨Z761,(R (R (R Z2342 u101 101) u110 110) u111 111),Z4122,Z761⟩,⟨Z1396,(R u113 Z2930 113),Z4406,Z1396⟩,⟨(R u96 Z1604 96),Z3252,Z5158,(R u96 Z1604 96)⟩⟩,⟨⟨(R u65 Z447 65),Z2133,Z3864,(R (R (R (R Z7706 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R Z1037 u82 82) u83 83),(R u48 Z2406 48),Z4198,(R (R Z1037 u82 82) u83 83)⟩,⟨(R u96 Z1445 96),Z2999,Z4478,(R u96 Z1445 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3394,Z6844,(R u49 (R u1 Z1675 1) 49)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u100 Z1857 100),Z3614,Z7061⟩,⟨(R Z590 u16 16),Z2225,Z3994,Z7830⟩,⟨(R u32 Z1206 32),(R u100 Z2674 100),Z4282,(R u32 Z1206 32)⟩,⟨(R u32 Z1532 32),(R Z3099 u128 128),Z4602,(R u32 Z1532 32)⟩⟩,⟨⟨Z298,Z1996,Z3719,(R (R Z7344 u25 25) u89 89)⟩,⟨Z669,(R u112 (R u100 Z2273 100) 112),(R Z4064 u22 22),Z669⟩,⟨Z1250,(R u54 Z2841 54),(R Z4350 u22 22),Z1250⟩,⟨(R u32 Z1575 32),Z3191,Z4678,(R u32 Z1575 32)⟩⟩,⟨⟨(R Z378 u16 16),(R u112 Z2065 112),Z3823,(R (R Z7441 u25 25) u89 89)⟩,⟨(R (R Z773 u80 80) u111 111),(R u48 Z2350 48),Z4138,(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1410 u83 83) u89 89),Z2958,Z4422,(R (R Z1410 u83 83) u89 89)⟩,⟨(R u96 Z1608 96),(R (R Z3262 u111 111) u128 128),(R (R Z6723 u37 37) u101 101),(R u96 Z1608 96)⟩⟩,⟨⟨(R u10 Z475 10),Z2144,Z3874,(R (R Z7715 u25 25) u89 89)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u48 Z2410 48),Z4212,(R (R Z1142 u82 82) u85 85)⟩,⟨(R u96 Z1452 96),Z3018,Z4494,(R u96 Z1452 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3456,(R (R Z6890 u25 25) u89 89),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1789 u3 3) u36 36) u51 51),Z3465,(R (R Z6988 u25 25) u89 89)⟩,⟨Z522,Z2170,Z3880,(R (R Z7728 u25 25) u89 89)⟩,⟨(R u21 (R u19 Z1149 19) 21),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z4238,(R u21 (R u19 Z1149 19) 21)⟩,⟨(R Z1489 u25 25),(R Z3047 u115 115),Z4518,(R Z1489 u25 25)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),(R u100 Z1864 100),Z3620,(R (R Z7122 u25 25) u89 89)⟩,⟨Z618,(R Z2236 u111 111),Z4022,Z618⟩,⟨(R u32 Z1221 32),Z2795,Z4302,(R u32 Z1221 32)⟩,⟨(R u96 Z1549 96),Z3109,Z4626,(R u96 Z1549 96)⟩⟩,⟨⟨Z314,(R (R Z2027 u101 101) u111 111),Z3760,(R (R Z7350 u25 25) u89 89)⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R u112 Z2281 112),Z4090,(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z2887 u118 118) u128 128),Z4370,(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u32 Z1580 32),Z3211,Z4698,(R u32 Z1580 32)⟩⟩,⟨⟨Z386,(R u112 Z2076 112),Z3831,(R (R (R (R Z7697 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R u19 Z941 19),(R u48 Z2362 48),Z4166,(R u19 Z941 19)⟩,⟨(R u32 Z1424 32),Z2985,Z4446,(R u32 Z1424 32)⟩,⟨(R u96 Z1644 96),Z3327,Z6773,(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u100 Z1846 100),Z3500,Z7007⟩,⟨Z548,Z2189,Z3885,Z7792⟩,⟨(R u21 Z1164 21),(R u113 Z2520 113),(R Z4254 u22 22),(R u21 Z1164 21)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z3075 u64 64),Z4534,(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨Z247,(R u54 Z1943 54),Z3651,Z7133⟩,⟨Z634,Z2242,Z4038,Z634⟩,⟨(R u96 Z1236 96),Z2821,(R Z4318 u22 22),(R u96 Z1236 96)⟩,⟨(R u96 Z1559 96),Z3141,Z4646,(R u96 Z1559 96)⟩⟩,⟨⟨Z346,(R u48 Z2032 48),Z3764,Z7380⟩,⟨(R Z747 u16 16),Z2302,Z4110,(R Z747 u16 16)⟩,⟨(R u19 Z1377 19),(R (R Z2892 u118 118) u128 128),Z4390,(R u19 Z1377 19)⟩,⟨(R u96 Z1601 96),(R Z3236 u64 64),Z4718,(R u96 Z1601 96)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2108 u9 9) u57 57),Z3861,(R (R Z7702 u25 25) u89 89)⟩,⟨(R u19 (R u18 Z993 18) 19),(R u48 Z2403 48),Z4186,(R u19 (R u18 Z993 18) 19)⟩,⟨(R u32 Z1432 32),Z2994,Z4462,(R u32 Z1432 32)⟩,⟨(R u96 Z1652 96),Z3337,(R (R (R (R Z6831 u25 25) u37 37) u89 89) u101 101),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨Z158,(R u100 Z1853 100),Z3589,Z7032⟩,⟨(R Z562 u67 67),Z2209,Z3982,(R (R Z7813 u37 37) u101 101)⟩,⟨(R (R Z1197 u83 83) u85 85),Z2646,Z4266,(R (R Z1197 u83 83) u85 85)⟩,⟨(R u32 Z1520 32),Z3086,Z4590,(R u32 Z1520 32)⟩⟩,⟨⟨Z294,(R (R (R Z1974 u101 101) u110 110) u118 118),Z3697,Z7161⟩,⟨Z660,(R u48 Z2254 48),Z4054,Z660⟩,⟨(R u96 Z1244 96),(R Z2835 u115 115),(R Z4338 u22 22),(R u96 Z1244 96)⟩,⟨Z1572,Z3156,Z4662,Z1572⟩⟩,⟨⟨(R Z352 u67 67),(R u112 Z2058 112),Z3771,Z7393⟩,⟨Z762,(R (R (R Z2343 u101 101) u110 110) u111 111),Z4126,Z762⟩,⟨Z1405,(R u113 Z2933 113),Z4410,Z1405⟩,⟨(R u96 Z1605 96),(R (R Z3258 u111 111) u128 128),Z5163,(R u96 Z1605 96)⟩⟩,⟨⟨(R u65 Z450 65),Z2134,Z3866,(R (R (R (R Z7708 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u48 Z2407 48),Z4202,(R (R Z1038 u82 82) u83 83)⟩,⟨(R u96 Z1446 96),Z3005,Z4482,(R u96 Z1446 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3395,Z6870,(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u100 Z1858 100),Z3615,Z7064⟩,⟨(R (R Z613 u74 74) u80 80),Z2229,Z3998,Z7832⟩,⟨(R u32 Z1209 32),(R Z2676 u115 115),Z4286,(R u32 Z1209 32)⟩,⟨(R u32 Z1535 32),(R Z3101 u128 128),Z4606,(R u32 Z1535 32)⟩⟩,⟨⟨Z300,(R Z2001 u37 37),Z3733,(R (R (R (R Z7345 u25 25) u37 37) u89 89) u101 101)⟩,⟨Z670,(R u112 Z2274 112),Z4066,Z670⟩,⟨Z1307,(R Z2865 u64 64),(R Z4354 u22 22),Z1307⟩,⟨(R u32 Z1576 32),(R (R (R Z3205 u110 110) u118 118) u128 128),Z4682,(R u32 Z1576 32)⟩⟩,⟨⟨(R Z379 u16 16),(R u112 (R u100 Z2067 100) 112),Z3826,(R (R Z7442 u25 25) u89 89)⟩,⟨(R (R Z774 u80 80) u111 111),(R u48 Z2351 48),Z4142,(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1412 u83 83) u89 89),Z2959,Z4426,(R (R Z1412 u83 83) u89 89)⟩,⟨(R u32 Z1627 32),Z3319,Z6729,(R u32 Z1627 32)⟩⟩,⟨⟨(R u10 Z478 10),(R u10 Z2145 10),Z3875,(R (R Z7716 u25 25) u89 89)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u48 Z2411 48),Z4222,(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1456 96),Z3031,Z4498,(R u96 Z1456 96)⟩,⟨Z1712,Z3460,(R (R Z6893 u37 37) u101 101),Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z1791 u3 3) u51 51),Z3467,(R (R Z6989 u25 25) u89 89)⟩,⟨Z531,(R (R Z2184 u74 74) u110 110),Z3881,(R (R Z7730 u25 25) u89 89)⟩,⟨(R u21 Z1151 21),(R u113 Z2510 113),Z4242,(R u21 Z1151 21)⟩,⟨Z1502,(R Z3049 u115 115),Z4522,Z1502⟩⟩,⟨⟨(R u65 Z221 65),(R u100 Z1867 100),Z3632,(R (R Z7124 u25 25) u89 89)⟩,⟨Z621,(R Z2237 u111 111),Z4026,Z621⟩,⟨(R u96 Z1229 96),Z2796,Z4306,(R u96 Z1229 96)⟩,⟨(R u96 Z1556 96),Z3121,Z4630,(R u96 Z1556 96)⟩⟩,⟨⟨Z320,(R Z2028 u111 111),Z3761,(R (R Z7351 u25 25) u89 89)⟩,⟨(R (R Z721 u80 80) u110 110),(R u112 (R u100 Z2285 100) 112),Z4094,(R (R Z721 u80 80) u110 110)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z2888 u118 118) u128 128),Z4374,(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u32 Z1582 32),(R Z3232 u64 64),Z4702,(R u32 Z1582 32)⟩⟩,⟨⟨Z389,Z2083,Z3854,(R (R Z7698 u25 25) u89 89)⟩,⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R u48 Z2363 48),Z4174,(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,⟨(R u32 Z1426 32),Z2988,Z4450,(R u32 Z1426 32)⟩,⟨(R u96 Z1645 96),Z3328,Z6775,(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u100 Z1850 100),Z3506,(R (R Z7012 u37 37) u101 101)⟩,⟨Z557,Z2203,Z3886,Z7794⟩,⟨Z1184,(R u113 Z2550 113),Z4258,Z1184⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z3077 u64 64),Z4542,(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨Z262,(R Z1946 u37 37),Z3671,(R (R Z7145 u37 37) u101 101)⟩,⟨Z647,(R u48 Z2243 48),Z4042,Z647⟩,⟨(R u96 Z1238 96),Z2822,(R Z4322 u22 22),(R u96 Z1238 96)⟩,⟨(R u96 Z1560 96),Z3147,Z4650,(R u96 Z1560 96)⟩⟩,⟨⟨(R Z347 u67 67),(R u48 Z2038 48),Z3765,Z7381⟩,⟨(R Z748 u16 16),(R Z2319 u37 37),Z4114,(R Z748 u16 16)⟩,⟨(R u19 Z1380 19),(R u113 Z2924 113),Z4398,(R u19 Z1380 19)⟩,⟨(R u96 Z1602 96),Z3248,Z4722,(R u96 Z1602 96)⟩⟩,⟨⟨(R Z405 u80 80),Z2110,Z3862,(R (R Z7703 u25 25) u89 89)⟩,⟨(R u18 Z1005 18),(R u48 Z2404 48),Z4190,(R u18 Z1005 18)⟩,⟨(R u96 Z1440 96),Z2996,Z4466,(R u96 Z1440 96)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3339,(R (R Z6833 u25 25) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R u100 Z1854 100),Z3591,Z7059⟩,⟨(R Z564 u67 67),Z2212,Z3986,Z7819⟩,⟨(R (R Z1200 u83 83) u85 85),Z2672,Z4270,(R (R Z1200 u83 83) u85 85)⟩,⟨(R u32 Z1522 32),Z3093,Z4594,(R u32 Z1522 32)⟩⟩,⟨⟨Z295,(R (R Z1976 u110 110) u118 118),Z3703,(R (R Z7296 u25 25) u89 89)⟩,⟨Z665,(R u48 Z2261 48),Z4058,Z665⟩,⟨(R u96 Z1245 96),(R Z2836 u115 115),(R Z4342 u22 22),(R u96 Z1245 96)⟩,⟨(R u32 Z1573 32),Z3157,Z4666,(R u32 Z1573 32)⟩⟩,⟨⟨Z353,(R u112 (R u100 Z2061 100) 112),Z3773,(R (R Z7435 u25 25) u89 89)⟩,⟨Z764,(R (R (R Z2345 u101 101) u110 110) u111 111),(R Z4130 u22 22),Z764⟩,⟨(R (R Z1407 u83 83) u89 89),(R u113 Z2936 113),Z4414,(R (R Z1407 u83 83) u89 89)⟩,⟨(R u96 Z1606 96),(R (R Z3260 u111 111) u128 128),Z5176,(R u96 Z1606 96)⟩⟩,⟨⟨(R u10 Z471 10),Z2135,Z3868,(R (R (R (R Z7709 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R Z1039 u82 82) u83 83),(R u48 Z2408 48),Z4206,(R (R Z1039 u82 82) u83 83)⟩,⟨(R u96 Z1450 96),Z3006,Z4486,(R u96 Z1450 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3397,Z6878,(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨Z194,(R u100 Z1859 100),Z3616,Z7066⟩,⟨(R (R Z614 u74 74) u80 80),Z2230,Z4002,Z7837⟩,⟨(R u32 Z1210 32),(R u113 Z2718 113),Z4290,(R u32 Z1210 32)⟩,⟨(R u96 Z1546 96),(R Z3103 u128 128),Z4610,(R u96 Z1546 96)⟩⟩,⟨⟨Z308,Z2013,Z3735,(R (R Z7346 u25 25) u89 89)⟩,⟨Z671,(R u112 Z2275 112),Z4070,Z671⟩,⟨(R u18 (R u10 Z1327 10) 18),Z2872,(R Z4358 u22 22),(R u18 (R u10 Z1327 10) 18)⟩,⟨(R u32 Z1577 32),(R (R Z3206 u118 118) u128 128),Z4686,(R u32 Z1577 32)⟩⟩,⟨⟨Z380,(R u112 Z2070 112),Z3827,(R (R Z7464 u37 37) u101 101)⟩,⟨(R (R Z775 u80 80) u111 111),(R u48 Z2359 48),Z4154,(R (R Z775 u80 80) u111 111)⟩,⟨Z1413,Z2962,Z4434,Z1413⟩,⟨(R u32 Z1633 32),Z3320,Z6739,(R u32 Z1633 32)⟩⟩,⟨⟨Z512,(R u10 Z2146 10),Z3877,(R (R Z7719 u25 25) u89 89)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4226,(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1457 96),Z3032,Z4502,(R u96 Z1457 96)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),Z3462,Z6897,(R (R (R Z1736 u2 2) u36 36) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1817 u67 67) u115 115),Z3488,(R (R Z6990 u25 25) u89 89)⟩,⟨Z544,(R (R Z2185 u74 74) u110 110),Z3883,(R (R Z7732 u25 25) u89 89)⟩,⟨(R u21 (R u19 Z1160 19) 21),(R u113 Z2517 113),Z4246,(R u21 (R u19 Z1160 19) 21)⟩,⟨Z1508,(R Z3051 u115 115),Z4526,Z1508⟩⟩,⟨⟨(R u65 Z225 65),(R u100 Z1868 100),Z3642,(R (R Z7125 u25 25) u89 89)⟩,⟨Z622,(R Z2238 u111 111),Z4030,Z622⟩,⟨(R u96 Z1232 96),Z2797,Z4310,(R u96 Z1232 96)⟩,⟨(R u96 Z1557 96),Z3134,Z4634,(R u96 Z1557 96)⟩⟩,⟨⟨Z334,(R (R Z2029 u101 101) u111 111),Z3762,Z7359⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R u112 (R u100 Z2286 100) 112),Z4098,(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1359 u74 74) u82 82),(R (R Z2890 u118 118) u128 128),Z4378,(R (R Z1359 u74 74) u82 82)⟩,⟨(R u96 Z1599 96),(R Z3234 u64 64),Z4710,(R u96 Z1599 96)⟩⟩,⟨⟨Z392,Z2084,Z3858,(R (R Z7699 u25 25) u89 89)⟩,⟨Z989,(R u48 Z2364 48),Z4178,Z989⟩,⟨(R u32 Z1430 32),Z2991,Z4454,(R u32 Z1430 32)⟩,⟨(R u96 Z1648 96),Z3333,Z6777,(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z1851 100),Z3521,(R (R Z7014 u37 37) u101 101)⟩,⟨(R Z559 u67 67),Z2204,Z3974,(R (R Z7804 u37 37) u101 101)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u113 Z2556 113),Z4260,(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z3078 u64 64),Z4546,(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨Z287,Z1963,Z3680,Z7154⟩,⟨Z648,(R u48 Z2248 48),Z4046,Z648⟩,⟨(R u96 Z1241 96),Z2833,(R Z4326 u22 22),(R u96 Z1241 96)⟩,⟨(R u96 Z1561 96),Z3152,Z4654,(R u96 Z1561 96)⟩⟩,⟨⟨(R Z348 u67 67),(R u48 Z2039 48),Z3767,Z7386⟩,⟨(R Z749 u16 16),Z2340,Z4118,(R Z749 u16 16)⟩,⟨(R Z1383 u25 25),(R u113 Z2927 113),Z4402,(R Z1383 u25 25)⟩,⟨(R u96 Z1603 96),Z3250,Z4726,(R u96 Z1603 96)⟩⟩,⟨⟨(R u65 Z443 65),Z2131,Z3863,(R (R (R (R Z7705 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u48 Z2405 48),(R Z4194 u22 22),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u96 Z1444 96),Z2997,Z4470,(R u96 Z1444 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3392,(R (R Z6836 u25 25) u89 89),(R u49 (R u1 Z1669 1) 49)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R u100 Z1856 100),Z3613,(R (R Z7060 u37 37) u101 101)⟩,⟨(R u10 Z567 10),Z2224,(R Z3990 u22 22),Z7828⟩,⟨Z1201,(R u100 Z2673 100),Z4278,Z1201⟩,⟨(R u32 Z1523 32),Z3094,Z4598,(R u32 Z1523 32)⟩⟩,⟨⟨Z296,Z1977,Z3716,(R (R Z7343 u25 25) u89 89)⟩,⟨Z666,(R u112 Z2269 112),(R Z4062 u22 22),Z666⟩,⟨(R u96 Z1247 96),(R Z2839 u115 115),(R Z4346 u22 22),(R u96 Z1247 96)⟩,⟨(R u32 Z1574 32),(R Z3181 u64 64),Z4674,(R u32 Z1574 32)⟩⟩,⟨⟨(R Z377 u16 16),(R u112 Z2064 112),Z3774,(R (R (R (R Z7436 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R Z772 u80 80) u111 111),(R u48 Z2349 48),Z4134,(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1408 u83 83) u89 89),Z2946,Z4418,(R (R Z1408 u83 83) u89 89)⟩,⟨(R u96 Z1607 96),(R (R Z3261 u111 111) u128 128),Z5800,(R u96 Z1607 96)⟩⟩,⟨⟨(R u10 Z472 10),Z2136,Z3873,(R (R (R (R Z7710 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R (R u21 (R Z1065 u17 17) 21) u22 22) u53 53),(R u48 Z2409 48),Z4210,(R (R (R u21 (R Z1065 u17 17) 21) u22 22) u53 53)⟩,⟨(R u96 Z1451 96),Z3009,Z4490,(R u96 Z1451 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3434,Z6879,(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R u100 Z1860 100),Z3617,(R (R Z7074 u37 37) u101 101)⟩,⟨(R Z616 u80 80),Z2231,Z4014,Z7838⟩,⟨(R u32 Z1218 32),(R u54 Z2748 54),Z4294,(R u32 Z1218 32)⟩,⟨(R u96 Z1547 96),(R Z3104 u128 128),Z4614,(R u96 Z1547 96)⟩⟩,⟨⟨Z309,Z2022,Z3758,(R (R Z7347 u25 25) u89 89)⟩,⟨(R Z695 u16 16),(R u112 (R u100 Z2279 100) 112),Z4074,(R Z695 u16 16)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z2876,(R Z4362 u22 22),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u32 Z1578 32),(R (R (R Z3208 u110 110) u118 118) u128 128),Z4690,(R u32 Z1578 32)⟩⟩,⟨⟨Z382,(R u112 (R u100 Z2073 100) 112),Z3829,(R (R (R (R Z7689 u25 25) u37 37) u89 89) u101 101)⟩,⟨(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22) u50 50),(R u48 Z2360 48),Z4158,(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u32 Z1414 32),Z2965,Z4438,(R u32 Z1414 32)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3325,Z6742,(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩,⟨⟨Z518,(R u10 Z2156 10),Z3878,(R (R Z7720 u25 25) u89 89)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u112 Z2481 112),Z4230,(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1458 96),Z3044,Z4506,(R u96 Z1458 96)⟩,⟨Z1763,Z3463,Z6930,Z1763⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p15027 ok15027)
