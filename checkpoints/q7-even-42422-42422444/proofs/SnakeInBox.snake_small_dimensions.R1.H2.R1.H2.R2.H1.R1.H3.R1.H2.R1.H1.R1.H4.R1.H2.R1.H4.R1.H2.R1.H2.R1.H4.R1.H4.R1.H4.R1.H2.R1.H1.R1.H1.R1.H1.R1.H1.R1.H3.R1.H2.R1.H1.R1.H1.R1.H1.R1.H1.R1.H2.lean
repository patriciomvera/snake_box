import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28940 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 927825091357073432) (lf 13153894436) (lf 548875)) (node (lf 11879702673) (lf 9150422815860589019164) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 7248052257) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372081034554964132026) (lf 891790796242845710) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1187857) (lf 954855490918711336) (lf 108858899480626) (lf 1187857)) (node (lf 16711622825) (lf 6863008545114027376684) (lf 16711622825) (lf 16711622825)) (node (lf 137453853434066) (lf 137449758998636) (lf 137453853434066) (lf 137453853434066)) (node (lf 3457297) (lf 2550431764) (lf 3457297) (lf 3457297))) (node (node (lf 50029725442059) (lf 1144014369366499382) (lf 1099005860212736104) (lf 50029725442059)) (node (lf 401441) (lf 9372081028500401651824) (lf 401441) (lf 401441)) (node (lf 1089999768121016482) (lf 1107960283042988040) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522881) (lf 1125982378402201622) (lf 3522881) (lf 3522881))) (node (node (lf 57727112241161) (lf 9372026932528314974224) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772377293) (lf 17247272980) (lf 15772377293) (lf 15772377293)) (node (lf 139104664461525) (lf 882782497342259212) (lf 139104664461525) (lf 139104664461525)) (node (lf 3408249) (lf 7248068634) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9731907717) (lf 774704902311346204) (lf 884772) (lf 9731907717)) (node (lf 29140480991253) (lf 7895963155152276619294) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 141303753916454) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093889002893577470014) (lf 1098956382189010958) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 7674638256168252850312) (lf 954857684640227372) (lf 137447141638194) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 9150666019036560490540) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054863) (lf 639585917232857096) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 134148203528212) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663781805736230924) (lf 927853684363739212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105505) (lf 1044923633363648520) (lf 2105505) (lf 2105505)) (node (lf 15638241449) (lf 1044909887589253128) (lf 15638241449) (lf 15638241449)) (node (lf 3490127) (lf 82470620151830) (lf 3490127) (lf 3490127))) (node (node (lf 7181033517) (lf 6641602569237720039448) (lf 7181033517) (lf 7181033517)) (node (lf 1695823) (lf 141303619682324) (lf 1695823) (lf 1695823)) (node (lf 1684415537855774774) (lf 1098955282677383180) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3539325) (lf 1044942872669356058) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42334217707533) (lf 1134992876326379548) (lf 945863679390810150) (lf 42334217707533)) (node (lf 30239992635415) (lf 7527109338470707314718) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 945863684692525124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056881) (lf 1044913186124136462) (lf 1056881) (lf 1056881))) (node (node (lf 1252030385236410391) (lf 927837191689322542) (lf 127556503011396) (lf 1252030385236410391)) (node (lf 12685107357) (lf 9372080995515052818484) (lf 12685107357) (lf 12685107357)) (node (lf 9371950412022486253726) (lf 9126969352) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309861) (lf 1107993268392067092) (lf 3309861) (lf 3309861))) (node (node (lf 105014031999119) (lf 1117010366271782998) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276964839556) (lf 88520081686540) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 68727060930637) (lf 639588120148426764) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 9076680872263355498518) (lf 3539291) (lf 3539291))) (node (node (lf 7315234853) (lf 6346391615862070296604) (lf 7315234853) (lf 7315234853)) (node (lf 14027448525) (lf 17247272986) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950812216) (lf 9396125708) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 756694357259911184) (lf 1108000964973576218) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 7527046286980976582788) (lf 963857187447791646) (lf 884774) (lf 7527046286980976582788)) (node (lf 3825655833) (lf 9372080983420424912926) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 1044950573076250706) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 82470620020756) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 1080962877555081268) (lf 1098987168515063878) (lf 963870386419851410)) (node (lf 8523341871) (lf 8855419042361449857082) (lf 8523341871) (lf 8523341871)) (node (lf 1777825) (lf 74774038659080) (lf 1777825) (lf 1777825)) (node (lf 3162419) (lf 884756) (lf 3162419) (lf 3162419))) (node (node (lf 29140078370853) (lf 5829873768000938803216) (lf 29140078370853) (lf 29140078370853)) (node (lf 15637995657) (lf 88520215904270) (lf 15637995657) (lf 15637995657)) (node (lf 16443662547) (lf 7231799293808627335180) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 137449020801046) (lf 3211625) (lf 3211625))) (node (node (lf 104465417232526) (lf 6862963500321660567580) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410819158163) (lf 135250735710234) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827377979499) (lf 675618012786769934) (lf 69827377979499) (lf 69827377979499)) (node (lf 734172511369134104) (lf 115454224154660) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 1335443) (lf 981868287690825752) (lf 108858899480612) (lf 1335443)) (node (lf 16174686381) (lf 8043735265026314502172) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319301) (lf 141303619682340) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732084845) (lf 9529753614) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82209907429036952849072140) (lf 1116985077504344104) (lf 1126008766681628722) (lf 82209907429036952849072140)) (node (lf 4094124059) (lf 7527109346167288709164) (lf 4094124059) (lf 4094124059)) (node (lf 6241869853) (lf 16778535034) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 115454224138260) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 954865381221621818) (lf 137454523727976) (lf 50031738740763)) (node (lf 1564849) (lf 137449759055994) (lf 1564849) (lf 1564849)) (node (lf 134155989721284) (lf 9127215112) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227973) (lf 891795194289356822) (lf 3227973) (lf 3227973))) (node (node (lf 57727649128457) (lf 6641530511643681980440) (lf 57727649128457) (lf 57727649128457)) (node (lf 15705161932) (lf 10804936724) (lf 15705161932) (lf 15705161932)) (node (lf 9298276040563618513108) (lf 9395535884) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3506553) (lf 137447141064730) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11342585993) (lf 819740898585133084) (lf 16509747236) (lf 11342585993)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 115459526115378) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578889951) (lf 8560172033800502018062) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 29139004497941) (lf 981879282807103532) (lf 1108019656671526962) (lf 29139004497941)) (node (lf 4094124085) (lf 8043618181331607306286) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 78074452492296) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 115454224252948) (lf 3391773) (lf 3391773))) (node (node (lf 103364831715468) (lf 1144026466477916236) (lf 103364831715468) (lf 103364831715468)) (node (lf 680003) (lf 1157559253780561928) (lf 680003) (lf 680003)) (node (lf 16712016041) (lf 9127690248) (lf 16712016041) (lf 16712016041)) (node (lf 3277139) (lf 882787994900512790) (lf 3277139) (lf 3277139))) (node (node (lf 3959808011) (lf 7600842268271616311320) (lf 3959808011) (lf 3959808011)) (node (lf 114912858267791) (lf 137449758998548) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310421719) (lf 7748524300655548481548) (lf 140204310421719) (lf 140204310421719)) (node (lf 3441023) (lf 1107993268392067098) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9887797121270329483274) (lf 774708756708950046) (lf 1107993268392067110) (lf 9887797121270329483274)) (node (lf 93696104730989123407855638) (lf 8855274911780210950174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 17248583748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105585) (lf 1125977980356362254) (lf 2105585) (lf 2105585))) (node (node (lf 100615582834835) (lf 981880387217866798) (lf 135253084520516) (lf 100615582834835)) (node (lf 16980091061) (lf 9371873831031705026614) (lf 16980091061) (lf 16980091061)) (node (lf 778273) (lf 675614713312362504) (lf 778273) (lf 778273)) (node (lf 3227943) (lf 13288128532) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619609750) (lf 1135026963804553306) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1468220762757849154) (lf 1157540562351046668) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13429788193594314407980) (lf 76968230027276) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440993) (lf 9224263832052555104278) (lf 3440993) (lf 3440993))) (node (node (lf 12617908397) (lf 7526983236581629083676) (lf 12617908397) (lf 12617908397)) (node (lf 1712333) (lf 10804936730) (lf 1712333) (lf 1712333)) (node (lf 136905775554745) (lf 9224479999337111142412) (lf 136905775554745) (lf 136905775554745)) (node (lf 783705504496336912) (lf 1099005860212703258) (lf 783705504496336912) (lf 783705504496336912)))) (node (node (node (lf 43433863553039) (lf 1116982328389730334) (lf 16509747238) (lf 43433863553039)) (node (lf 8120639541) (lf 9297969753449839362088) (lf 8120639541) (lf 8120639541)) (node (lf 2040025) (lf 1098993768604794962) (lf 2040025) (lf 2040025)) (node (lf 3514795) (lf 1125982378402168852) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107210760) (lf 837769597188259894) (lf 9224480031222948347974) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 9372026955618059157562) (lf 12819325087) (lf 12819325087)) (node (lf 876611) (lf 74770146426888) (lf 876611) (lf 876611)) (node (lf 3326259) (lf 16509747220) (lf 3326259) (lf 3326259))) (node (node (lf 160532187676709) (lf 8043483056850111528976) (lf 160532187676709) (lf 160532187676709)) (node (lf 14564237449) (lf 9529729038) (lf 14564237449) (lf 14564237449)) (node (lf 2007157) (lf 76968364294156) (lf 2007157) (lf 2007157)) (node (lf 3408241) (lf 3355738138) (lf 3408241) (lf 3408241))) (node (node (lf 3288719405) (lf 6862972507520915324956) (lf 3288719405) (lf 3288719405)) (node (lf 981902380739747986) (lf 2550431777) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827243630651) (lf 9076473702282449567758) (lf 69827243630651) (lf 69827243630651)) (node (lf 756694357796782104) (lf 107756703334436) (lf 756694357796782104) (lf 756694357796782104))))) (node (node (node (node (lf 13221601413) (lf 1134996726496591896) (lf 1126008766681628708) (lf 13221601413)) (node (lf 32439284441139) (lf 9371927859933582409756) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154915848402) (lf 115459526115366) (lf 134154915848402) (lf 134154915848402)) (node (lf 114852675792889672121417788) (lf 78072573640718) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97316511015049) (lf 783720897659125804) (lf 1098993765584617522) (lf 97316511015049)) (node (lf 3959840795) (lf 9150503889449974857772) (lf 3959840795) (lf 3959840795)) (node (lf 8389369933) (lf 630578715964833800) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 134148203511828) (lf 3277079) (lf 3277079))) (node (node (lf 10404369013426366930954) (lf 981886979388497978) (lf 135256305746036) (lf 10404369013426366930954)) (node (lf 1548465) (lf 88519813054472) (lf 1548465) (lf 1548465)) (node (lf 135255501365446) (lf 107761266884616) (lf 135255501365446) (lf 135255501365446)) (node (lf 3162439) (lf 10066624534) (lf 3162439) (lf 3162439))) (node (node (lf 101166882300040) (lf 6346391613663047041048) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535388872717) (lf 115459526115348) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298262528114529304756) (lf 76973062012940) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3244411) (lf 127550328553498) (lf 3244411) (lf 3244411)))) (node (node (node (lf 1812045835) (lf 927831143905607708) (lf 108856349179942) (lf 1812045835)) (node (lf 134153036562613) (lf 6715425577628246376478) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631495) (lf 1318962) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061709118619838) (lf 9076680867865308987406) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1243022086335823893) (lf 1135001672419401772) (lf 9076689904751377694788) (lf 1243022086335823893)) (node (lf 4094074925) (lf 7896026217641687826484) (lf 4094074925) (lf 4094074925)) (node (lf 17114587355) (lf 74768535683080) (lf 17114587355) (lf 17114587355)) (node (lf 3408159) (lf 134148203626516) (lf 3408159) (lf 3408159))) (node (node (lf 52228882915351) (lf 1144027565989544014) (lf 52228882915351) (lf 52228882915351)) (node (lf 178125984538690) (lf 141296639574028) (lf 178125984538690) (lf 178125984538690)) (node (lf 893035) (lf 137448081276936) (lf 893035) (lf 893035)) (node (lf 3391829) (lf 82470620250134) (lf 3391829) (lf 3391829))) (node (node (lf 1342104577880981514) (lf 7896017195049270280216) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 122609439662223) (lf 141297311383574) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372063017957968363734) (lf 8560235083095773691916) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 95668450910254) (lf 108858899480602) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 112710479126669) (lf 810737553727979550) (lf 1107994367903711270) (lf 112710479126669)) (node (lf 135252682408119) (lf 8043699237328807100446) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901719) (lf 1157552660871446598) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 9076897040647423164430) (lf 3219847) (lf 3219847))) (node (node (lf 118209782161559) (lf 1144009973803499566) (lf 115462009143366) (lf 118209782161559)) (node (lf 1564735) (lf 9372026953419035902006) (lf 1564735) (lf 1564735)) (node (lf 663585) (lf 8559964864919107715080) (lf 663585) (lf 663585)) (node (lf 3424553) (lf 115455969345556) (lf 3424553) (lf 3424553))) (node (node (lf 270367) (lf 1144050655733727352) (lf 270367) (lf 270367)) (node (lf 126458200178887) (lf 1098966829160628236) (lf 126458200178887) (lf 126458200178887)) (node (lf 13577380161131920359472) (lf 891789696731086860) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539297) (lf 9076743922658138800150) (lf 3539297) (lf 3539297))) (node (node (lf 103365905588364) (lf 8855148809891132719132) (lf 103365905588364) (lf 103365905588364)) (node (lf 1728595) (lf 108862456250394) (lf 1728595) (lf 1728595)) (node (lf 136905641238713) (lf 78068681179150) (lf 136905641238713) (lf 136905641238713)) (node (lf 927831143100301328) (lf 135247849947162) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 113810124972175) (lf 774711499381112872) (lf 945863679390810162) (lf 113810124972175)) (node (lf 12416639157) (lf 8043618178033072422952) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 17248878696) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 107756703137812) (lf 3326217) (lf 3326217))) (node (node (lf 972865490711134344) (lf 954863187500105782) (lf 1098993765584830546) (lf 972865490711134344)) (node (lf 17114325175) (lf 9372081009808703979598) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1098953083654012936) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 82466727739414) (lf 3522871) (lf 3522871))) (node (node (lf 161631296618535) (lf 7526983229984559317008) (lf 161631296618535) (lf 161631296618535)) (node (lf 1044953874766020804) (lf 1098966829294845966) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 68727329169461) (lf 945832893064888332) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506545) (lf 7248052250) (lf 3506545) (lf 3506545))) (node (node (lf 3288703017) (lf 9371756723147742019612) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 10804936740) (lf 1744981) (lf 1744981)) (node (lf 140204713140459) (lf 882783596853805070) (lf 140204713140459) (lf 140204713140459)) (node (lf 810737553325326360) (lf 7248166948) (lf 810737553325326360) (lf 810737553325326360))))) (node (node (node (node (lf 145137145610249) (lf 734173611149213724) (lf 127550597431332) (lf 145137145610249)) (node (lf 168229171806259) (lf 6641584558137745408030) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106488855) (lf 311329) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975676) (lf 945833992576712718) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 114908697043081) (lf 837764099630121004) (lf 1099005860212703282) (lf 114908697043081)) (node (lf 94905178124558541550665754) (lf 8855401020266358947884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087639) (lf 630578721870413832) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 115454224154644) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069845) (lf 1116994970222878778) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 88519813152776) (lf 1515681) (lf 1515681)) (node (lf 197920146923560) (lf 9076689871766028861448) (lf 197920146923560) (lf 197920146923560)) (node (lf 3342663) (lf 82466727837718) (lf 3342663) (lf 3342663))) (node (node (lf 1044936280432255112) (lf 8043492068447412797464) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14027432133) (lf 17247862804) (lf 14027432133) (lf 14027432133)) (node (lf 69827109511223) (lf 945832893065084940) (lf 69827109511223) (lf 69827109511223)) (node (lf 3416479) (lf 135247849472026) (lf 3416479) (lf 3416479)))) (node (node (node (lf 221195) (lf 981870486714081308) (lf 409638) (lf 221195)) (node (lf 1499191) (lf 8043591150937750011934) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 135250735710258) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105473) (lf 945833994321805326) (lf 2105473) (lf 2105473))) (node (node (lf 30238650343447) (lf 819750794189783086) (lf 115461874925636) (lf 30238650343447)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 882780298318872584) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 1044942872669356052) (lf 3178789) (lf 3178789))) (node (node (lf 52231030431767) (lf 1135023665269669972) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369609413) (lf 76968230133772) (lf 15369609413) (lf 15369609413)) (node (lf 62129722712141) (lf 639588114645499916) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424599) (lf 7305793441184017317910) (lf 3424599) (lf 3424599))) (node (node (lf 1342130966965370890) (lf 9371765728147973521432) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 7583965263) (lf 1107967980363235350) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957162926262) (lf 9076743917160580661260) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 139648916504643) (lf 1044950569250865178) (lf 139648916504643) (lf 139648916504643)))) (node (node (node (lf 918820095555379332) (lf 927831144039825438) (lf 1098993765584617510) (lf 918820095555379332)) (node (lf 135252682399894) (lf 9150566932148176764958) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901657) (lf 17248600134) (lf 8120901657) (lf 8120901657)) (node (lf 3285391) (lf 82466727706644) (lf 3285391) (lf 3285391))) (node (node (lf 819742003801809042) (lf 927840490224205876) (lf 127556637229126) (lf 819742003801809042)) (node (lf 4228309039) (lf 8043699252721969889338) (lf 4228309039) (lf 4228309039)) (node (lf 2105567) (lf 74769206820872) (lf 2105567) (lf 2105567)) (node (lf 3244331) (lf 127550597431316) (lf 3244331) (lf 3244331))) (node (node (lf 1319071) (lf 5829855753602429288464) (lf 1319071) (lf 1319071)) (node (lf 13356277897) (lf 141296773791758) (lf 13356277897) (lf 13356277897)) (node (lf 140753663295664) (lf 9395404812) (lf 140753663295664) (lf 140753663295664)) (node (lf 3260771) (lf 1098960780235997206) (lf 3260771) (lf 3260771))) (node (node (lf 3154436111) (lf 6346436651858344083484) (lf 3154436111) (lf 3154436111)) (node (lf 1522266157712302146) (lf 10805411866) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302812229816) (lf 1044913185855012878) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 981874338628845584) (lf 16778215450) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 113260302041231) (lf 819747495654899752) (lf 1098986069003108402) (lf 113260302041231)) (node (lf 12416622761) (lf 6862999537914772619308) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 2105452) (lf 14967070931) (lf 14967070931)) (node (lf 3326221) (lf 7247970324) (lf 3326221) (lf 3326221))) (node (node (lf 17044376608779) (lf 1080963977066709046) (lf 135254024044626) (lf 17044376608779)) (node (lf 516153) (lf 9372081014206750490710) (lf 516153) (lf 516153)) (node (lf 1892515) (lf 945830694041731080) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 82470620053526) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663461) (lf 6715398548333900709904) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766020744) (lf 88520752545812) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 139104664576213) (lf 1098955282677186572) (lf 139104664576213) (lf 139104664576213)) (node (lf 3211639) (lf 3355754522) (lf 3211639) (lf 3211639))) (node (node (lf 7583703081) (lf 7822257242551085383708) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 115459526115364) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578660539) (lf 9529671694) (lf 140204578660539) (lf 140204578660539)) (node (lf 837759151089598488) (lf 137447141163044) (lf 837759151089598488) (lf 837759151089598488)))))) (node (node (node (node (node (lf 17314627594) (lf 954852741401444376) (lf 1098986069003108388) (lf 17314627594)) (node (lf 16174686383) (lf 9297996768450533867548) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400518164) (lf 17247862820) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298289549712696230074) (lf 945833992576598030) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9346855575561) (lf 963862690173468712) (lf 13288128562) (lf 9346855575561)) (node (lf 16711622809) (lf 8043600165833586163756) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 16375881844) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 3355738132) (lf 3490065) (lf 3490065))) (node (node (lf 50031738724379) (lf 927843788759089210) (lf 1126027458379612264) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 9372081032898448162936) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443580645) (lf 882780298319118344) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 82465922514966) (lf 3547567) (lf 3547567))) (node (node (lf 26940786647049) (lf 9372080975723843518480) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772377295) (lf 10804838420) (lf 15772377295) (lf 15772377295)) (node (lf 139104664461493) (lf 891789696731217932) (lf 139104664461493) (lf 139104664461493)) (node (lf 3424633) (lf 311322) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10268778629) (lf 783715955829489692) (lf 134148204101668) (lf 10268778629)) (node (lf 64324987412517) (lf 8043537107742221467678) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 137449758998566) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634616894) (lf 1107963581577969678) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7674638256168252833928) (lf 963864889196724268) (lf 16375513138) (lf 7674638256168252833928)) (node (lf 16778756283) (lf 9372026947921477763116) (lf 16778756283) (lf 16778756283)) (node (lf 8523604055) (lf 7231763262812585050120) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 135247849373716) (lf 3277083) (lf 3277083))) (node (node (lf 10738704524) (lf 954875282128011340) (lf 10738704524) (lf 10738704524)) (node (lf 9445588753034933305504) (lf 141296371859464) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081641) (lf 127552476479496) (lf 16712081641) (lf 16712081641)) (node (lf 3162451) (lf 10066640918) (lf 3162451) (lf 3162451))) (node (node (lf 3959791627) (lf 6862963498122637312024) (lf 3959791627) (lf 3959791627)) (node (lf 1504253957890424846) (lf 135250735710228) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 140204444672215) (lf 7748515293456293724172) (lf 140204444672215) (lf 140204444672215)) (node (lf 3359103) (lf 107759387836442) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42334217805837) (lf 1144003926019784732) (lf 107759387836454) (lf 42334217805837)) (node (lf 65424633258023) (lf 7822257243650597011486) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 107762944933956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105599) (lf 127552879132686) (lf 2105599) (lf 2105599))) (node (node (lf 1252047977422454807) (lf 927837185984978990) (lf 13154222148) (lf 1252047977422454807)) (node (lf 16980091067) (lf 8043618185729653817398) (lf 16980091067) (lf 16980091067)) (node (lf 778333) (lf 1098953083653881864) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 945864778902454292) (lf 3326245) (lf 3326245))) (node (node (lf 122606218043535) (lf 1135024764781297750) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 882794047046451212) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 78074720927756) (lf 68727060930605) (lf 68727060930605)) (node (lf 3318163) (lf 108861718052886) (lf 3318163) (lf 3318163))) (node (node (lf 7315234829) (lf 6641539521041959993372) (lf 7315234829) (lf 7315234829)) (node (lf 1712335) (lf 10804838426) (lf 1712335) (lf 1712335)) (node (lf 113643749955258445145505848) (lf 1098955282677858316) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 774708755769425936) (lf 1126015363751493658) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 1171471) (lf 981874339568369694) (lf 135247849947174) (lf 1171471)) (node (lf 8120639543) (lf 7600842277067709333544) (lf 8120639543) (lf 8120639543)) (node (lf 1777877) (lf 141301337915474) (lf 1777877) (lf 1777877)) (node (lf 3416479) (lf 10066509844) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 1116991674574110772) (lf 134153707094086) (lf 1253401)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 2105553) (lf 9127018504) (lf 2105553) (lf 2105553)) (node (lf 3195187) (lf 134148204101652) (lf 3195187) (lf 3195187))) (node (node (lf 1315079681447624741) (lf 6346382602065745772560) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 15638077637) (lf 882794047180668942) (lf 15638077637) (lf 15638077637)) (node (lf 16846348531) (lf 675616917167456268) (lf 16846348531) (lf 16846348531)) (node (lf 3309929) (lf 9076897045045469675542) (lf 3309929) (lf 3309929))) (node (node (lf 104465417232526) (lf 7822194192156302082076) (lf 104465417232526) (lf 104465417232526)) (node (lf 133604958691475) (lf 141303753916442) (lf 133604958691475) (lf 133604958691475)) (node (lf 69827377979483) (lf 7231799294908138962958) (lf 69827377979483) (lf 69827377979483)) (node (lf 702645109250031640) (lf 7248068644) (lf 702645109250031640) (lf 702645109250031640))))) (node (node (node (node (lf 10872832132) (lf 1080953530968047640) (lf 13288128548) (lf 10872832132)) (node (lf 11879653521) (lf 8855419025868775440412) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771141) (lf 135247849357345) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329366109) (lf 1098956382188896270) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907429036952849072136) (lf 1134999476013858856) (lf 1044950569250865202) (lf 82209907429036952849072136)) (node (lf 4228341811) (lf 8043618180232095678508) (lf 4228341811) (lf 4228341811)) (node (lf 6241820749) (lf 17249026170) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 127550328438804) (lf 3293461) (lf 3293461))) (node (node (lf 50031738707979) (lf 963872585778118714) (lf 16375513196) (lf 50031738707979)) (node (lf 1564833) (lf 1157502079175065608) (lf 1564833) (lf 1564833)) (node (lf 16577798375) (lf 1098953083654127624) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 945838390623109142) (lf 3260741) (lf 3260741))) (node (node (lf 89462576903014139050622984) (lf 6862891440528599253016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15705260236) (lf 17247387668) (lf 15705260236) (lf 15705260236)) (node (lf 9298276040563618513076) (lf 1098955282677268492) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3539321) (lf 107756703334426) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11342651529) (lf 837759151358033948) (lf 16778215460) (lf 11342651529)) (node (lf 93091568025198314593222676) (lf 8043555122140730982430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 141302814277682) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578889919) (lf 882783599538503694) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 46731190542357) (lf 1080958476085649452) (lf 891820485607211076) (lf 46731190542357)) (node (lf 4094124077) (lf 9372026949020989390894) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 9002650693891923230728) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 127550328553492) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 963883580894396494) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1125988426656464904) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 1098953083654602760) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293523) (lf 891795194289471510) (lf 3293523) (lf 3293523))) (node (node (lf 7181131823) (lf 6715425574329711493144) (lf 7181131823) (lf 7181131823)) (node (lf 14966972615) (lf 141304022384660) (lf 14966972615) (lf 14966972615)) (node (lf 140204310323415) (lf 891789699281633292) (lf 140204310323415) (lf 140204310323415)) (node (lf 3473791) (lf 1126007667169984538) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9887797121271134789642) (lf 774706001822973982) (lf 945864778902454310) (lf 9887797121271134789642)) (node (lf 93696104730989123407757334) (lf 9150422816960100646942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1098986072023400516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 134149948997646) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879251) (lf 1080959579020197934) (lf 137452107808836) (lf 118207768879251)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 761945) (lf 675614713446580232) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 1098987168514752532) (lf 3260711) (lf 3260711))) (node (node (lf 999903581619609742) (lf 1135026961187029059) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14430101703) (lf 76973061971980) (lf 14430101703) (lf 14430101703)) (node (lf 13429734148749316948012) (lf 76968364245004) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3473761) (lf 945838392368316438) (lf 3473761) (lf 3473761))) (node (node (lf 11812577420) (lf 7822131141761518780444) (lf 11812577420) (lf 11812577420)) (node (lf 14027432081) (lf 8657453082) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456473) (lf 78067070566414) (lf 136905775456473) (lf 136905775456473)) (node (lf 810737552788455440) (lf 1126027458379579418) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 43433863667727) (lf 1134996726899245086) (lf 16778215462) (lf 43433863667727)) (node (lf 3825541145) (lf 7896026211044618059816) (lf 3825541145) (lf 3825541145)) (node (lf 1777817) (lf 1108000967859552338) (lf 1777817) (lf 1777817)) (node (lf 3547567) (lf 2416132116) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107194376) (lf 837769590745808950) (lf 1044950569519480914) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 9372026965513663807564) (lf 17114325179) (lf 17114325179)) (node (lf 23757406274) (lf 882780298319003656) (lf 23757406274) (lf 23757406274)) (node (lf 3391797) (lf 16778215444) (lf 3391797) (lf 3391797))) (node (node (lf 1315079681447624741) (lf 6346391609265000529936) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 15637979273) (lf 10805690382) (lf 15637979273) (lf 15637979273)) (node (lf 68727597867093) (lf 76969169600524) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441009) (lf 107756703219738) (lf 3441009) (lf 3441009))) (node (node (lf 3288719401) (lf 6862999529118679597084) (lf 3288719401) (lf 3288719401)) (node (lf 1089988771796639890) (lf 10804838436) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827243499579) (lf 78067741704206) (lf 69827243499579) (lf 69827243499579)) (node (lf 774708756306296856) (lf 108856349179940) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 107761535877253) (lf 1134990677303123992) (lf 115455969345572) (lf 107761535877253)) (node (lf 1378133375436881971) (lf 9372026939125384740892) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134154915848388) (lf 127550328455201) (lf 134154915848388) (lf 134154915848388)) (node (lf 114852675792886373586534460) (lf 9529769998) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114908697059465) (lf 810742501865848876) (lf 1108000964973576242) (lf 114908697059465)) (node (lf 8254873651) (lf 9371864818334892130348) (lf 8254873651) (lf 8254873651)) (node (lf 6241755165) (lf 7231754255613330292744) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 135247849357332) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426501148682) (lf 1080966176089964602) (lf 137455329034356) (lf 10404369013426501148682)) (node (lf 1548449) (lf 74769206878216) (lf 1548449) (lf 1548449)) (node (lf 1908841) (lf 9002893888271801679880) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1098960780235407382) (lf 3211591) (lf 3211591))) (node (node (lf 127555698294953) (lf 6420178589958019465240) (lf 127555698294953) (lf 127555698294953)) (node (lf 59928551661581) (lf 127554154201108) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040562678857908) (lf 1125976880844161036) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3277179) (lf 7248166938) (lf 3277179) (lf 3277179)))) (node (node (node (lf 106507) (lf 954852741669879836) (lf 115454224252966) (lf 106507)) (node (lf 16376070325) (lf 6862999530218191224862) (lf 16376070325) (lf 16376070325)) (node (lf 135804653068499) (lf 2105394) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445881521099733975230) (lf 9224254820455253835790) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1243039680132481045) (lf 1144008874291871788) (lf 9224263857341322543172) (lf 1243039680132481045)) (node (lf 4094074909) (lf 9371765743541136310324) (lf 4094074909) (lf 4094074909)) (node (lf 14967070879) (lf 74769206771720) (lf 14967070879) (lf 14967070879)) (node (lf 3440927) (lf 135247849472020) (lf 3440927) (lf 3440927))) (node (node (lf 34636696870927) (lf 963886879429279828) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521409602) (lf 725162012774154252) (lf 178126521409602) (lf 178126521409602)) (node (lf 1007723) (lf 9224470989938833129480) (lf 1007723) (lf 1007723)) (node (lf 3424597) (lf 10066739222) (lf 3424597) (lf 3424597))) (node (node (lf 1342130966965370924) (lf 8855247886883911794712) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 999913480378695822) (lf 10805755926) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9372063017957968363702) (lf 945832894810177548) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 98966985793588) (lf 13288128538) (lf 98966985793588) (lf 98966985793588)))) (node (node (node (lf 112711552868493) (lf 819744752982736926) (lf 1126008766681628710) (lf 112711552868493)) (node (lf 1107989974287310998) (lf 8043735266125826129950) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401625) (lf 108862456561734) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 82465117093908) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 819754099167117364) (lf 9002956972751445442630) (lf 100615985488019)) (node (lf 4228341815) (lf 9298276005921082507318) (lf 4228341815) (lf 4228341815)) (node (lf 106390194915959185433296928) (lf 9002686722688942260232) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 14093533204) (lf 3522857) (lf 3522857))) (node (node (lf 270365) (lf 1144052854756982908) (lf 270365) (lf 270365)) (node (lf 14027382981) (lf 1107974028415385612) (lf 14027382981) (lf 14027382981)) (node (lf 111225898279994892218925104) (lf 945832893064839180) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162467) (lf 1044917584170647574) (lf 3162467) (lf 3162467))) (node (node (lf 1433647) (lf 9150296715071022415900) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 115459526115354) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641107641) (lf 882783596853755918) (lf 136905641107641) (lf 136905641107641)) (node (lf 954852740864573456) (lf 137447141638170) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 113811198713999) (lf 783718705078321192) (lf 1044942872669356082) (lf 113811198713999)) (node (lf 12416639145) (lf 9372026945722454507560) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 1157559260223012968) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 108856348983316) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320454294) (lf 954863182198366262) (lf 1108000964973789266) (lf 972878685320454294)) (node (lf 12819226783) (lf 9372026969911710318676) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 1107960283042971656) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 882787994900316182) (lf 3391803) (lf 3391803))) (node (node (lf 161631833489447) (lf 8043492064049366286352) (lf 161631833489447) (lf 161631833489447)) (node (lf 972891882010476680) (lf 1107974028549603342) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1675407239156768820) (lf 1044912086343434252) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3539313) (lf 294938) (lf 3539313) (lf 3539313))) (node (node (lf 3288702993) (lf 6863008536317934354460) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369429) (lf 17247387684) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204713140443) (lf 945833992576516110) (lf 140204713140443) (lf 140204713140443)) (node (lf 810731500307120152) (lf 409636) (lf 810731500307120152) (lf 810731500307120152))))) (node (node (node (node (lf 145138219352073) (lf 711654507528044572) (lf 15570108452) (lf 145138219352073)) (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1318950) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754468946108) (lf 1044913185855258638) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 114910844559497) (lf 837764093187670060) (lf 1108013059601662002) (lf 114910844559497)) (node (lf 12752224443) (lf 9298122878036193493036) (lf 12752224443) (lf 12752224443)) (node (lf 6376087631) (lf 639585915622244360) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 127550328455188) (lf 3473689) (lf 3473689))) (node (node (lf 51129237069837) (lf 1135009369000796218) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105529) (lf 88519813251080) (lf 2105529) (lf 2105529)) (node (lf 16712016103) (lf 9224263824355973709832) (lf 16712016103) (lf 16712016103)) (node (lf 3391821) (lf 891795194289373206) (lf 3391821) (lf 3391821))) (node (node (lf 1044936280432255112) (lf 6641584554839210524696) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14027432077) (lf 1318932) (lf 14027432077) (lf 14027432077)) (node (lf 66528440148023) (lf 1044912086343630860) (lf 66528440148023) (lf 66528440148023)) (node (lf 3441021) (lf 137447141163034) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 1116982328255512604) (lf 134148203626534) (lf 1155085)) (node (lf 31339772796967) (lf 6863008537417445982238) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 141303753916466) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056895) (lf 115458251046926) (lf 1056895) (lf 1056895))) (node (node (lf 47830836387863) (lf 837765199141748782) (lf 9002956971651933814852) (lf 47830836387863)) (node (lf 8389107741) (lf 8043735278220454035508) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 891787497707831304) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 107759387836436) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 1144030864524427348) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15369674949) (lf 88520081571852) (lf 15369674949) (lf 15369674949)) (node (lf 68726792478797) (lf 639588115316588556) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473751) (lf 7748515298953851863062) (lf 3473751) (lf 3473751))) (node (node (lf 1417261) (lf 8043618169236979400728) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1157560354231730198) (lf 5436465169) (lf 5436465169)) (node (lf 9372058511608756486326) (lf 1044912086612508684) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 734170311808974864) (lf 115455969345562) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 918828891648401540) (lf 927828389891956766) (lf 1108000964973576230) (lf 918828891648401540)) (node (lf 1515577) (lf 9298140884738121613342) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 1098987171535028294) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 882787994900283412) (lf 3293443) (lf 3293443))) (node (node (lf 963857191877664914) (lf 954862087988478004) (lf 9003056051943247773766) (lf 963857191877664914)) (node (lf 4228309023) (lf 8043708259921224646714) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 74770146344968) (lf 1826977) (lf 1826977)) (node (lf 3260715) (lf 15570108436) (lf 3260715) (lf 3260715))) (node (node (lf 1319069) (lf 6346364587667236257808) (lf 1319069) (lf 1319069)) (node (lf 14027382921) (lf 88520215707662) (lf 14027382921) (lf 14027382921)) (node (lf 1153054011328954544) (lf 1098955282677137420) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3309923) (lf 1107967979624955926) (lf 3309923) (lf 3309923))) (node (node (lf 104465417232526) (lf 6641584557038233780252) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157846519874) (lf 1318938) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854497302006923448) (lf 78072573493262) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 1080953530431176720) (lf 3355754532) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 113261375783055) (lf 837761900606865448) (lf 1107993268392067122) (lf 113261375783055)) (node (lf 12416622745) (lf 7822230229749414133804) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356819) (lf 141303619682412) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244303) (lf 213012) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 1116992774085738550) (lf 137453047332946) (lf 32437673631771)) (node (lf 516145) (lf 9372026973210245202010) (lf 516145) (lf 516145)) (node (lf 1990891) (lf 1044909887320277000) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 10066542614) (lf 3440961) (lf 3440961))) (node (node (lf 31338833174565) (lf 7600842263873569800208) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874766004360) (lf 10804740116) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 139104933028053) (lf 1107962482066145292) (lf 139104933028053) (lf 139104933028053)) (node (lf 3252619) (lf 107756703236122) (lf 3252619) (lf 3252619))) (node (node (lf 7583703057) (lf 7896044218846057807900) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 127554154201124) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372081034555501134042) (lf 1125977980355690510) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 837753098071392280) (lf 891820483057057828) (lf 837753098071392280) (lf 837753098071392280)))))) (node (node (node (node (node (lf 1204357) (lf 963859940656201752) (lf 945864778902454308) (lf 1204357)) (node (lf 11879686313) (lf 9371783744745506291740) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 2105380) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372076526007534436538) (lf 1044913185855143950) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 26939175854093) (lf 981877088682983464) (lf 1098987168514752562) (lf 26939175854093)) (node (lf 1531963) (lf 8855256905078282829868) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 17248977012) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 107756703219732) (lf 3522833) (lf 3522833))) (node (node (lf 32437673615371) (lf 927843783054745658) (lf 134155988795496) (lf 32437673615371)) (node (lf 1564861) (lf 10805583892) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 945830694041829384) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 82466727821334) (lf 3178821) (lf 3178821))) (node (node (lf 57727649128485) (lf 5829873772398985314328) (lf 57727649128485) (lf 57727649128485)) (node (lf 128657491869900) (lf 8657354772) (lf 128657491869900) (lf 128657491869900)) (node (lf 139104664330421) (lf 1044912086343516172) (lf 139104664330421) (lf 139104664330421)) (node (lf 3449251) (lf 134148203528218) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001391241) (lf 810737553593761820) (lf 135247849947172) (lf 92919001391241)) (node (lf 64324987412501) (lf 6420241643651337650206) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 107762944606258) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14093889002893577273406) (lf 7305793436785970806798) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 14161207443) (lf 963864884029186092) (lf 16509747250) (lf 14161207443)) (node (lf 16778772667) (lf 9298276000423524368428) (lf 16778772667) (lf 16778772667)) (node (lf 6376054815) (lf 7305550239107557474312) (lf 6376054815) (lf 6376054815)) (node (lf 3293467) (lf 107756703334420) (lf 3293467) (lf 3293467))) (node (node (lf 12617777309) (lf 963882481382768716) (lf 12617777309) (lf 12617777309)) (node (lf 565315) (lf 10805641224) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 9076842994153359736840) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195219) (lf 1098960780235423766) (lf 3195219) (lf 3195219))) (node (node (lf 7181131821) (lf 7822194189957278826520) (lf 7181131821) (lf 7181131821)) (node (lf 14027448519) (lf 135248588226580) (lf 14027448519) (lf 14027448519)) (node (lf 140204444672183) (lf 882782500026875916) (lf 140204444672183) (lf 140204444672183)) (node (lf 3383707) (lf 13153894426) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9887652997286160605194) (lf 1144000075715338268) (lf 13153894438) (lf 9887652997286160605194)) (node (lf 65424633258007) (lf 7896044219945569435678) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 141300398391364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105597) (lf 9530343438) (lf 2105597) (lf 2105597))) (node (node (lf 1252047979033116695) (lf 954858789453594670) (lf 1098986069003436100) (lf 1252047979033116695)) (node (lf 12685058221) (lf 9371783759039157452854) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 1107960283042840584) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 1044943972181000212) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802154638) (lf 1144031964036055126) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 179225630400578) (lf 891801246301208588) (lf 179225630400578) (lf 179225630400578)) (node (lf 62129722466349) (lf 675616911396077580) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375457) (lf 9002902903167637831702) (lf 3375457) (lf 3375457))) (node (node (lf 59926403915789) (lf 6715326497336932417564) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 17247289370) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955257345633878072) (lf 1107962482066817036) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 774698305241579536) (lf 127550597431322) (lf 774698305241579536) (lf 774698305241579536)))) (node (node (node (lf 25840603766799) (lf 981871586225709086) (lf 137447141638182) (lf 25840603766799)) (node (lf 3825639465) (lf 7527082322370501181480) (lf 3825639465) (lf 3825639465)) (node (lf 16711885013) (lf 14094180434) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 1098960780235292692) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 1135006073083625524) (lf 135253218738246) (lf 13745439023113)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 1712289) (lf 1125974681820807176) (lf 1712289) (lf 1712289)) (node (lf 3277107) (lf 137447141638164) (lf 3277107) (lf 3277107))) (node (node (lf 160531650773029) (lf 6641530507245635469328) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027366537) (lf 891801246435426318) (lf 14027366537) (lf 14027366537)) (node (lf 16577880275) (lf 9002686724887965515788) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 9224480004834669281302) (lf 3244397) (lf 3244397))) (node (node (lf 12752117902) (lf 8043555121041219354652) (lf 12752117902) (lf 12752117902)) (node (lf 120410953375891) (lf 137449758998554) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827377979451) (lf 7748308128972945932302) (lf 69827377979451) (lf 69827377979451)) (node (lf 734173610880778264) (lf 311332) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 9463472261) (lf 1116982327987077144) (lf 1098987168514752548) (lf 9463472261)) (node (lf 16174686377) (lf 9150566931048665137180) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070630109380) (lf 137449758998564) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 114852675792889672658419772) (lf 1107963581577854990) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 82209907429036952849055752) (lf 1144006675268616232) (lf 115455969345586) (lf 82209907429036952849055752)) (node (lf 34638576115739) (lf 9297996777246626889772) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389369941) (lf 1126035157578367094) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 7248052244) (lf 3326229) (lf 3326229))) (node (node (lf 10404224882845128286218) (lf 963872580610580538) (lf 16778215532) (lf 10404224882845128286218)) (node (lf 2105535) (lf 88519813005320) (lf 2105535) (lf 2105535)) (node (lf 15638257863) (lf 1107960283043086344) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 1044917583901655062) (lf 3293509) (lf 3293509))) (node (node (lf 89464347826477860678582280) (lf 8043483061248158040088) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15705260238) (lf 107762944606228) (lf 15705260238) (lf 15705260238)) (node (lf 9298276040563618382004) (lf 1107962482066227212) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3187075) (lf 108856349179930) (lf 3187075) (lf 3187075)))) (node (node (node (lf 756688309946753156) (lf 837755297094647836) (lf 1108019656671526948) (lf 756688309946753156)) (node (lf 12617973941) (lf 6641611579735509680158) (lf 12617973941) (lf 12617973941)) (node (lf 135804250415315) (lf 10805411890) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310257855) (lf 107761669537806) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 46732801155093) (lf 1116987276527599660) (lf 108864805060676) (lf 46732801155093)) (node (lf 4094124061) (lf 9372080992216517935150) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 9076437670186895654920) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 7248166932) (lf 3490077) (lf 3490077))) (node (node (lf 17044242358287) (lf 963883575726948419) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857246274) (lf 725157614727577612) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1925227) (lf 134149546344456) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 945838390623223830) (lf 3342675) (lf 3342675))) (node (node (lf 7181033483) (lf 6862999526919656341528) (lf 7181033483) (lf 7181033483)) (node (lf 13893165199) (lf 88520752578582) (lf 13893165199) (lf 13893165199)) (node (lf 140204310323383) (lf 108861046964236) (lf 140204310323383) (lf 140204310323383)) (node (lf 3506559) (lf 945864778902454298) (lf 3506559) (lf 3506559)))) (node (node (node (lf 112709673787525) (lf 783715955963707422) (lf 108858899480614) (lf 112709673787525)) (node (lf 135802102669463) (lf 9297996769550045495326) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1126007669787672644) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 135249460641806) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 1116988376039227438) (lf 9224471022924181962820) (lf 100615985504407)) (node (lf 16980091053) (lf 9371909859828724056118) (lf 16980091053) (lf 16980091053)) (node (lf 1056857) (lf 675614714251886600) (lf 1056857) (lf 1056857)) (node (lf 3309863) (lf 1107994367903711252) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843072142) (lf 1144034163059310682) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503909063) (lf 141296640294924) (lf 15503909063) (lf 15503909063)) (node (lf 13429788191944845393964) (lf 76969169551372) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3490145) (lf 115458787917846) (lf 3490145) (lf 3490145))) (node (node (lf 103365905588364) (lf 7895918118056491204636) (lf 103365905588364) (lf 103365905588364)) (node (lf 1974481) (lf 17247387674) (lf 1974481) (lf 1974481)) (node (lf 136905775456441) (lf 78067741655054) (lf 136905775456441) (lf 136905775456441)) (node (lf 819744752043212816) (lf 884762) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 9961593105864873598986) (lf 1144003926154002462) (lf 1108019656671526950) (lf 9961593105864873598986)) (node (lf 8120639529) (lf 9297978760649094119464) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 1157560358258262098) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 2550349844) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507017) (lf 918834390481076278) (lf 127557442535506) (lf 119307280507017)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 945830694041714696) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 82465788215318) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 6420178585559972954128) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077577) (lf 9530515470) (lf 15638077577) (lf 15638077577)) (node (lf 68727597867061) (lf 882782497342177292) (lf 68727597867061) (lf 68727597867061)) (node (lf 3457393) (lf 108856349065242) (lf 3457393) (lf 3457393))) (node (node (lf 3288719377) (lf 7822230220953321111580) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970819895442) (lf 8657354788) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13946306041455445884986) (lf 78067875921934) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 774702703288090648) (lf 115454224252964) (lf 774702703288090648) (lf 774702703288090648))))) (node (node (node (node (lf 1122313) (lf 1144003925751349272) (lf 14093533220) (lf 1122313)) (node (lf 168228903354419) (lf 9372080982320913285148) (lf 168228903354419) (lf 168228903354419)) (node (lf 1761367) (lf 127554154201126) (lf 1761367) (lf 1761367)) (node (lf 139105067245757) (lf 1107963581577871374) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 114910844559503) (lf 810742495423397932) (lf 127550597431346) (lf 114910844559503)) (node (lf 67623924949019) (lf 9150539918246993887276) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369885) (lf 7748263089678137262088) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 3355754516) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 1080966172667043898) (lf 137455463252086) (lf 1286173)) (node (lf 2105533) (lf 88519813136392) (lf 2105533) (lf 2105533)) (node (lf 66528037642281) (lf 9224254817156718952456) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260743) (lf 1107967979624366102) (lf 3260743) (lf 3260743))) (node (node (lf 127555161366664) (lf 6641539518842936737816) (lf 127555161366664) (lf 127555161366664)) (node (lf 12249052440094493409292) (lf 141302814277652) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2023543) (lf 882782497342373900) (lf 2023543) (lf 2023543)) (node (lf 3375485) (lf 409626) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1812062219) (lf 963859940924637212) (lf 127550328553510) (lf 1812062219)) (node (lf 16376103093) (lf 7822230222052832739358) (lf 16376103093) (lf 16376103093)) (node (lf 135804116164807) (lf 134151224066098) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061709118423230) (lf 108861181181966) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1243039680132513813) (lf 810743601377476654) (lf 8560235113882099269700) (lf 1243039680132513813)) (node (lf 8389107765) (lf 7822257255745224917044) (lf 8389107765) (lf 8389107765)) (node (lf 14967038159) (lf 74769340989448) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 891820483057057812) (lf 3490079) (lf 3490079))) (node (node (lf 52228882915343) (lf 1080980469741125716) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857246274) (lf 1157507577001721868) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2056427) (lf 9224479997138087886856) (lf 2056427) (lf 2056427)) (node (lf 3539285) (lf 1098960780235522070) (lf 3539285) (lf 3539285))) (node (node (lf 1342130966160048138) (lf 9297969744653746339864) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1712209) (lf 17248206870) (lf 1712209) (lf 1712209)) (node (lf 9372063017957968232630) (lf 115458116829196) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 100066497421366) (lf 1098987168514752538) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 112711552966797) (lf 837759151492251678) (lf 115455969345574) (lf 112711552966797)) (node (lf 135252279746710) (lf 8043744273325080887326) (lf 135252279746710) (lf 135252279746710)) (node (lf 8120901717) (lf 141300532609094) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 82465788182548) (lf 3252619) (lf 3252619))) (node (node (lf 118208171532435) (lf 837768497676632116) (lf 9224317901636362715206) (lf 118208171532435)) (node (lf 4228341791) (lf 9372062982216054931510) (lf 4228341791) (lf 4228341791)) (node (lf 1827033) (lf 9076473698983914684424) (lf 1827033) (lf 1827033)) (node (lf 3162411) (lf 1098993765584617492) (lf 3162411) (lf 3162411))) (node (node (lf 270361) (lf 1144052852273938499) (lf 270361) (lf 270361)) (node (lf 14564253893) (lf 1125988426924900364) (lf 14564253893) (lf 14564253893)) (node (lf 132506789224625) (lf 1044912086343385100) (lf 132506789224625) (lf 132506789224625)) (node (lf 3195235) (lf 127553416003606) (lf 3195235) (lf 3195235))) (node (node (lf 3288719399) (lf 9297870667660967264284) (lf 3288719399) (lf 3288719399)) (node (lf 12470404365078758056002) (lf 141301337702426) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136904835801273) (lf 891790796242714638) (lf 136904835801273) (lf 136904835801273)) (node (lf 963859940119330832) (lf 16375513114) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 113811198828687) (lf 810740302842593320) (lf 107759387836466) (lf 113811198828687)) (node (lf 12416639129) (lf 9372080988917983051816) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844770185298) (lf 1157560359734657128) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3244301) (lf 115454224056340) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576584) (lf 963870386754863158) (lf 1126015363751706706) (lf 7969822190145161576584)) (node (lf 17114325167) (lf 9372081013107238862932) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1125974681820889096) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 891795194289274902) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 6420223621556246741008) (lf 161631833538599) (lf 161631833538599)) (node (lf 1044949476048404616) (lf 1157560353694859278) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1675405039931916340) (lf 76973061914636) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3178869) (lf 134148203511834) (lf 3178869) (lf 3178869))) (node (node (lf 7583703085) (lf 8043600157037493141532) (lf 7583703085) (lf 7583703085)) (node (lf 51132995624981) (lf 107762944606244) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204713140411) (lf 1044913185855062030) (lf 140204713140411) (lf 140204713140411)) (node (lf 819744752580083736) (lf 134148203626532) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 145138219417609) (lf 756694358065217564) (lf 1108013059601661988) (lf 145138219417609)) (node (lf 31339638579237) (lf 6862945487022662680606) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 2105382) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754468896956) (lf 78072573739022) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 7674566190327676371080) (lf 918828887084392492) (lf 884786) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 9298140892434703007788) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604059) (lf 639585916293333000) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 7248068628) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 1144016570873266234) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1450145) (lf 945844441561317384) (lf 1450145) (lf 1450145)) (node (lf 15638257833) (lf 8560235080896750436360) (lf 15638257833) (lf 15638257833)) (node (lf 3457357) (lf 945838390623125526) (lf 3457357) (lf 3457357))) (node (node (lf 3959808045) (lf 6715371531134182948888) (lf 3959808045) (lf 3959808045)) (node (lf 13758931085) (lf 2105364) (lf 13758931085) (lf 13758931085)) (node (lf 69826975031351) (lf 76973062111244) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473789) (lf 891820483057057818) (lf 3473789) (lf 3473789)))) (node (node (node (lf 24740957921293) (lf 1116978477548462108) (lf 135247849472038) (lf 24740957921293)) (node (lf 65424767508519) (lf 8043600158137004769310) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 137449758998578) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056893) (lf 9002956941965119864846) (lf 1056893) (lf 1056893))) (node (node (lf 47832447000599) (lf 837765192699297838) (lf 9224317900536851087428) (lf 47832447000599)) (node (lf 12685107381) (lf 9298113875234985246772) (lf 12685107381) (lf 12685107381)) (node (lf 14966972575) (lf 1044909887320129544) (lf 14966972575) (lf 14966972575)) (node (lf 3227941) (lf 13153894420) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798350) (lf 981902377450422358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14295801989) (lf 141296639705100) (lf 14295801989) (lf 14295801989)) (node (lf 68726792478765) (lf 639588116256112652) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359067) (lf 107762206408726) (lf 3359067) (lf 3359067))) (node (node (lf 3288703013) (lf 9372026936926361485336) (lf 3288703013) (lf 3288703013)) (node (lf 7583965261) (lf 10804822042) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 127552744914956) (lf 2039929) (lf 2039929)) (node (lf 734173610343907344) (lf 14093533210) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 918828892453732493) (lf 954852741804097566) (lf 1126015363751493670) (lf 918828892453732493)) (node (lf 3825655861) (lf 9371927861033094037534) (lf 3825655861) (lf 3825655861)) (node (lf 1777879) (lf 1107994370789785670) (lf 1777879) (lf 1777879)) (node (lf 3318163) (lf 891795194289242132) (lf 3318163) (lf 3318163))) (node (node (lf 963870386017198226) (lf 963869287243235380) (lf 9224416980828165046342) (lf 963870386017198226)) (node (lf 8523341879) (lf 8043735281518988918842) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 882780298318921736) (lf 1777873) (lf 1777873)) (node (lf 3309867) (lf 1099005860212703252) (lf 3309867) (lf 3309867))) (node (node (lf 1319065) (lf 6420151563962208682000) (lf 1319065) (lf 1319065)) (node (lf 15638143175) (lf 141296773840910) (lf 15638143175) (lf 15638143175)) (node (lf 16577896691) (lf 675616911664529420) (lf 16577896691) (lf 16577896691)) (node (lf 3342691) (lf 134150485868566) (lf 3342691) (lf 3342691))) (node (node (lf 12752126127) (lf 8043537106642709839900) (lf 12752126127) (lf 12752126127)) (node (lf 120410953392339) (lf 2105370) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854496202495295672) (lf 9529622542) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 1116982327450206224) (lf 107756703236132) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 927837191354318991) (lf 918826693899681832) (lf 1126007667169984562) (lf 927837191354318991)) (node (lf 16711622837) (lf 9150395803058917769260) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 135250735710316) (lf 16846151899) (lf 16846151899)) (node (lf 3408145) (lf 134148203429908) (lf 3408145) (lf 3408145))) (node (node (lf 50029859676187) (lf 1135007172595253302) (lf 9224471030620763357266) (lf 50029859676187)) (node (lf 516129) (lf 9372081016405773746266) (lf 516129) (lf 516129)) (node (lf 1925283) (lf 9127116808) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 1098960780235325462) (lf 3473729) (lf 3473729))) (node (node (lf 22542605918217) (lf 9371765723749927010320) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537165) (lf 17247191060) (lf 14698537165) (lf 14698537165)) (node (lf 139104933028021) (lf 76968364376076) (lf 139104933028021) (lf 139104933028021)) (node (lf 3342711) (lf 108856349081626) (lf 3342711) (lf 3342711))) (node (node (lf 11879702701) (lf 8043618171436002656284) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 127552006717476) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372081034555501134010) (lf 78067876003854) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 918823944382414872) (lf 945863679390810148) (lf 918823944382414872) (lf 918823944382414872)))))) (node (node (node (node (node (lf 1335429) (lf 981874339165716504) (lf 1044943972181000228) (lf 1335429)) (node (lf 11879686289) (lf 8043699236229295472668) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771155) (lf 134151224066084) (lf 134704738771155) (lf 134704738771155)) (node (lf 2072701) (lf 78072573624334) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854089) (lf 1080956280485314600) (lf 1107994367903711282) (lf 26939175854089)) (node (lf 4094124083) (lf 9371765739143089799212) (lf 4094124083) (lf 4094124083)) (node (lf 8389369947) (lf 17248993398) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 108856349065236) (lf 3178773) (lf 3178773))) (node (node (lf 50029859659787) (lf 954865386523361338) (lf 135255500439656) (lf 50029859659787)) (node (lf 1564857) (lf 141302814277665) (lf 1564857) (lf 1564857)) (node (lf 16443547845) (lf 1044909887320375304) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 882787994900398102) (lf 3195205) (lf 3195205))) (node (node (lf 57727112224777) (lf 6346382606463792283672) (lf 57727112224777) (lf 57727112224777)) (node (lf 14631420108) (lf 17247289364) (lf 14631420108) (lf 14631420108)) (node (lf 134705544077493) (lf 76973061996556) (lf 134705544077493) (lf 134705544077493)) (node (lf 3473785) (lf 135247849373722) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10268844169) (lf 819744752848519196) (lf 16375513124) (lf 10268844169)) (node (lf 64324987297813) (lf 6862963501421172195358) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 108862456250418) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093889002893308837950) (lf 7748515294555805351950) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 14094090387) (lf 981879287706239020) (lf 16778215474) (lf 14094090387)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 8559928836122088685576) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 108856349179924) (lf 3375389) (lf 3375389))) (node (node (lf 103364831715468) (lf 1080976071694614604) (lf 103364831715468) (lf 103364831715468)) (node (lf 581699) (lf 1098966828892192776) (lf 581699) (lf 581699)) (node (lf 16175145129) (lf 9224416946743304585224) (lf 16175145129) (lf 16175145129)) (node (lf 3227987) (lf 1107967979624382486) (lf 3227987) (lf 3227987))) (node (node (lf 7181017099) (lf 8855211858086892765208) (lf 7181017099) (lf 7181017099)) (node (lf 14027448463) (lf 141303753916436) (lf 14027448463) (lf 14027448463)) (node (lf 136905775308983) (lf 107761535320076) (lf 136905775308983) (lf 136905775308983)) (node (lf 3408255) (lf 1098986069003108378) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9887797112474236461066) (lf 756694358199435294) (lf 1098986069003108390) (lf 9887797112474236461066)) (node (lf 65424633159703) (lf 8043618172535514284062) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 13154656324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105593) (lf 1098956382189486094) (lf 2105593) (lf 2105593))) (node (node (lf 87421443301523) (lf 963865988708352046) (lf 134153572876356) (lf 87421443301523)) (node (lf 12685058205) (lf 9371864823832450269238) (lf 12685058205) (lf 12685058205)) (node (lf 1056863) (lf 1125974681820758024) (lf 1056863) (lf 1056863)) (node (lf 3211559) (lf 108858899480596) (lf 3211559) (lf 3211559))) (node (node (lf 999887088878010510) (lf 1117012565295038554) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 179226167271490) (lf 945844441829752844) (lf 179226167271490) (lf 179226167271490)) (node (lf 68726792233005) (lf 76967558938636) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408225) (lf 9076689879462610255894) (lf 3408225) (lf 3408225))) (node (node (lf 103365905588364) (lf 6862900449926877265948) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448465) (lf 3355713562) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554793) (lf 135249326424076) (lf 136905775554793) (lf 136905775554793)) (node (lf 783715955024183312) (lf 15570108442) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 43432789811215) (lf 1080953531370700830) (lf 16375513126) (lf 43432789811215)) (node (lf 3825639449) (lf 7822230227550390878248) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 17248698450) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 1107967979624251412) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107210772) (lf 1144013272338382900) (lf 137452242026566) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 9371927876426256826426) (lf 12819325103) (lf 12819325103)) (node (lf 1153043564894748832) (lf 74769341120520) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3309875) (lf 16375513108) (lf 3309875) (lf 3309875))) (node (node (lf 160532187643941) (lf 6862891436130552741904) (lf 160532187643941) (lf 160532187643941)) (node (lf 15638143173) (lf 945844441963970574) (lf 15638143173) (lf 15638143173)) (node (lf 16846315731) (lf 76968230076428) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 2550431770) (lf 3285391) (lf 3285391))) (node (node (lf 1450033) (lf 9297933718055750565916) (lf 1450033) (lf 1450033)) (node (lf 1089990970954121427) (lf 141304022384666) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727731871803) (lf 82472901722126) (lf 68727731871803) (lf 68727731871803)) (node (lf 711652308504789016) (lf 135247849373732) (lf 711652308504789016) (lf 711652308504789016))))) (node (node (node (node (lf 13221568645) (lf 1116976278525206552) (lf 1107994367903711268) (lf 13221568645)) (node (lf 16174686353) (lf 9298140883638609985564) (lf 16174686353) (lf 16174686353)) (node (lf 118761551708356) (lf 141304022384676) (lf 118761551708356) (lf 118761551708356)) (node (lf 114852675792889672658288700) (lf 1044913185855160334) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 79724190736521) (lf 783720904101576748) (lf 14093533234) (lf 79724190736521)) (node (lf 4228341787) (lf 7896125292435443646508) (lf 4228341787) (lf 4228341787)) (node (lf 6241820701) (lf 1157562559697469558) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 294932) (lf 3211543) (lf 3211543))) (node (node (lf 10404368998033204142090) (lf 981886984287633466) (lf 1126035154961088620) (lf 10404368998033204142090)) (node (lf 1548473) (lf 141296371138568) (lf 1548473) (lf 1548473)) (node (lf 16577781959) (lf 882780301003620360) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 82470620135446) (lf 3342661) (lf 3342661))) (node (node (lf 89464347826477860678565896) (lf 6198817661073102192664) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 108862456250388) (lf 1679437) (lf 1679437)) (node (lf 9150688575524852891828) (lf 76969169698828) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3219847) (lf 115454224252954) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 918823944650850332) (lf 107756703334438) (lf 1006739467)) (node (lf 134153036562613) (lf 6862972508620426952734) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415303) (lf 17247862834) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619870) (lf 9002893891570336563214) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 46732801187861) (lf 1116987273641484332) (lf 9002902928456405270596) (lf 46732801187861)) (node (lf 8389107771) (lf 6863008549512073887796) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 675614712372822024) (lf 14967070927) (lf 14967070927)) (node (lf 3359007) (lf 409620) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870935) (lf 1080977171206242382) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857246274) (lf 76974471151628) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8255283307) (lf 135249057988616) (lf 8255283307) (lf 8255283307)) (node (lf 3375445) (lf 1044917583901769750) (lf 3375445) (lf 3375445))) (node (node (lf 7181131787) (lf 7527082313574408159256) (lf 7181131787) (lf 7181131787)) (node (lf 14966972559) (lf 82465788272662) (lf 14966972559) (lf 14966972559)) (node (lf 140204310192311) (lf 9224263826554996965388) (lf 140204310192311) (lf 140204310192311)) (node (lf 3539327) (lf 1044943972181000218) (lf 3539327) (lf 3539327)))) (node (node (node (lf 95118293082253) (lf 783713201077731358) (lf 13288128550) (lf 95118293082253)) (node (lf 104465954168982) (lf 9371783745845017919518) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973401685) (lf 945864784204152902) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 137448483930126) (lf 3195139) (lf 3195139))) (node (node (lf 118208171548823) (lf 1135002774548742190) (lf 945864780647383110) (lf 118208171548823)) (node (lf 16980091037) (lf 9371927874227233570870) (lf 16980091037) (lf 16980091037)) (node (lf 729121) (lf 7748308125674411048968) (lf 729121) (lf 729121)) (node (lf 3326247) (lf 1126008766681628692) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 1144046257687216240) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 10805673996) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722695729) (lf 882782497342128140) (lf 62129722695729) (lf 62129722695729)) (node (lf 3514795) (lf 9002956946363166375958) (lf 3514795) (lf 3514795))) (node (node (lf 12617883788) (lf 8043492070646436053020) (lf 12617883788) (lf 12617883788)) (node (lf 1712273) (lf 107762944606234) (lf 1712273) (lf 1712273)) (node (lf 136905775325369) (lf 78067875872782) (lf 136905775325369) (lf 136905775325369)) (node (lf 837759150552727568) (lf 134148204101658) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 96217938927759) (lf 774711505823563816) (lf 891820483057057842) (lf 96217938927759)) (node (lf 8120639513) (lf 9371765736944066543656) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 141302814310504) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 3355656212) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007063) (lf 927841589735833654) (lf 14093746258) (lf 119309428007063)) (node (lf 12819292319) (lf 9372026966613175435342) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 9127100424) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 82465922433046) (lf 3359031) (lf 3359031))) (node (node (lf 1324087980348211239) (lf 6862900443329807499280) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15638143113) (lf 17248141326) (lf 15638143113) (lf 15638143113)) (node (lf 66528305913909) (lf 891789696731136012) (lf 66528305913909) (lf 66528305913909)) (node (lf 3482023) (lf 115454224138266) (lf 3482023) (lf 3482023))) (node (node (lf 7583703087) (lf 8043591149838238384156) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970954113170) (lf 17247289380) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13946297033705294348346) (lf 78068681228302) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 783715955561054232) (lf 127550328553508) (lf 783715955561054232) (lf 783715955561054232))))) (node (node (node (node (lf 22541666230281) (lf 1143997876692082712) (lf 1098993765584617508) (lf 22541666230281)) (node (lf 168229171789875) (lf 6420223629252828135454) (lf 168229171789875) (lf 168229171789875)) (node (lf 48934106587207) (lf 141302814277670) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754468946164) (lf 882783596854001678) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 97316510998665) (lf 819749701120606252) (lf 15570108466) (lf 97316510998665)) (node (lf 8254873627) (lf 9298113870836938735660) (lf 8254873627) (lf 8254873627)) (node (lf 1826911) (lf 8559919828922833928200) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 107756703236116) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 1116994973108994106) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 74769341095944) (lf 1515697) (lf 1515697)) (node (lf 197919610052648) (lf 108860778528776) (lf 197919610052648) (lf 197919610052648)) (node (lf 3293511) (lf 1125982378402283542) (lf 3293511) (lf 3293511))) (node (node (lf 127555698237576) (lf 6862900447727854010392) (lf 127555698237576) (lf 127555698237576)) (node (lf 100344827939109294114897932) (lf 10805411860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69827109511255) (lf 891789696731332620) (lf 69827109511255) (lf 69827109511255)) (node (lf 3391869) (lf 134148203626522) (lf 3391869) (lf 3391869)))) (node (node (node (lf 122891) (lf 963856087936163868) (lf 7248166950) (lf 122891)) (node (lf 134153036562613) (lf 7896017198347805163550) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211661586583) (lf 135247849472033) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708849987774) (lf 8560235084195285319694) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1237015) (lf 819750800632234030) (lf 945863681135755332) (lf 1237015)) (node (lf 4094009373) (lf 8043618184630142189620) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 74770146295816) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 945863679390810132) (lf 3522847) (lf 3522847))) (node (node (lf 52231030431771) (lf 1117009266760155220) (lf 52231030431771) (lf 52231030431771)) (node (lf 14295867589) (lf 88520081489932) (lf 14295867589) (lf 14295867589)) (node (lf 68727060930667) (lf 639588114242846732) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359063) (lf 1107967979624480790) (lf 3359063) (lf 3359063))) (node (node (lf 1342130966965354506) (lf 7896026202248525037592) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 5436465229) (lf 1107967979624341526) (lf 5436465229) (lf 5436465229)) (node (lf 9150697582724241866934) (lf 9002956940865608237068) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 102265520676922) (lf 1126008766681628698) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 774704907479523460) (lf 837756396606275614) (lf 14093533222) (lf 774704907479523460)) (node (lf 1107989974287310998) (lf 8855419026968287068190) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385241) (lf 13288874054) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 82465922400276) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 918833290969448500) (lf 1044943972449714246) (lf 118209782210711)) (node (lf 8523341883) (lf 9372080996614564446262) (lf 8523341883) (lf 8523341883)) (node (lf 1827025) (lf 9224047651573859532808) (lf 1827025) (lf 1827025)) (node (lf 3195179) (lf 1126015363751493652) (lf 3195179) (lf 3195179))) (node (node (lf 270353) (lf 5756068777307456864272) (lf 270353) (lf 270353)) (node (lf 15637995717) (lf 88520215658510) (lf 15637995717) (lf 15637995717)) (node (lf 140753663492304) (lf 76973061865484) (lf 140753663492304) (lf 140753663492304)) (node (lf 3228003) (lf 9076843001849941131286) (lf 3228003) (lf 3228003))) (node (node (lf 3288719375) (lf 9371657643955939688476) (lf 3288719375) (lf 3288719375)) (node (lf 1522263958689046594) (lf 141302814277658) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812360920) (lf 945833992576466958) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 963849490866397200) (lf 16509747226) (lf 963849490866397200) (lf 963849490866397200)))) (node (node (node (lf 95668115996815) (lf 819747502097350696) (lf 13153894450) (lf 95668115996815)) (node (lf 16711622839) (lf 9150368781461153497132) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844770185242) (lf 1126027460996972648) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3293453) (lf 127550328356884) (lf 3293453) (lf 3293453))) (node (node (lf 972878685320454280) (lf 981884785264377910) (lf 134154512400466) (lf 972878685320454280)) (node (lf 17114325151) (lf 9372026971011221946454) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 74770146443272) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 1044917583901573142) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 7600815242275805528080) (lf 1384489) (lf 1384489)) (node (lf 1044953874094915720) (lf 1125988427059118094) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1675407238955171892) (lf 9395453964) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3277173) (lf 137447141048346) (lf 3277173) (lf 3277173))) (node (node (lf 3288670225) (lf 9371765730346996776988) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158341) (lf 108862456250404) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067032763) (lf 78072573542414) (lf 139105067032763) (lf 139105067032763)) (node (lf 819738699561877528) (lf 135247849472036) (lf 819738699561877528) (lf 819738699561877528))))) (node (node (node (node (lf 84122371432581) (lf 774708756574732316) (lf 1126027458379579428) (lf 84122371432581)) (node (lf 33538661834789) (lf 7600815249972386922526) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 141303619682342) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 9529868302) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252850316) (lf 954857689941966892) (lf 134148204101682) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 9371927868729675431980) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087583) (lf 639585916427550728) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 311316) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 1144016568389754938) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 1044909887320236040) (lf 2105521) (lf 2105521)) (node (lf 16712016101) (lf 115457848393736) (lf 16712016101) (lf 16712016101)) (node (lf 3457359) (lf 1044917583901671446) (lf 3457359) (lf 3457359))) (node (node (lf 3154485259) (lf 7895963151853741735960) (lf 3154485259) (lf 3154485259)) (node (lf 114362968211596) (lf 134151224066068) (lf 114362968211596) (lf 114362968211596)) (node (lf 1684412239320891446) (lf 9395650572) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3506557) (lf 945863679390810138) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42333143965709) (lf 1134996726765027356) (lf 137447141163046) (lf 42333143965709)) (node (lf 34638307680295) (lf 9371765731446508404766) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 141304022384690) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056889) (lf 9076743918260092289038) (lf 1056889) (lf 1056889))) (node (node (lf 47832447049751) (lf 918829992434565166) (lf 1044942872938086468) (lf 47832447049751)) (node (lf 12685107373) (lf 9372026952319524274228) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 74774038609928) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 1098986069003108372) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550765582) (lf 1080981569252753494) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377247941) (lf 88520081588236) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930564993069) (lf 7748272099076415275020) (lf 59930564993069) (lf 59930564993069)) (node (lf 3391835) (lf 9002893895968383074326) (lf 3391835) (lf 3391835))) (node (node (lf 3020201997) (lf 9372080980121890029592) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 8657338394) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 9003056020057410568204) (lf 66528440393833) (lf 66528440393833)) (node (lf 711647910458277904) (lf 1098993765584617498) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 918828892453707908) (lf 963859941058854942) (lf 15570108454) (lf 918828892453707908)) (node (lf 3825655849) (lf 9372026940224896368670) (lf 3825655849) (lf 3825655849)) (node (lf 16711885015) (lf 1126008769299300422) (lf 16711885015) (lf 16711885015)) (node (lf 3326211) (lf 945838390622994452) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419859607) (lf 981883685752750132) (lf 13288439878) (lf 963870386419859607)) (node (lf 4228243487) (lf 8043744288718243676218) (lf 4228243487) (lf 4228243487)) (node (lf 2105561) (lf 1044909887320178696) (lf 2105561) (lf 2105561)) (node (lf 3326251) (lf 1126027458379579412) (lf 3326251) (lf 3326251))) (node (node (lf 1319057) (lf 6862873421732043227152) (lf 1319057) (lf 1319057)) (node (lf 14564253833) (lf 88520215789582) (lf 14564253833) (lf 14564253833)) (node (lf 16846332147) (lf 675616913275142156) (lf 16846332147) (lf 16846332147)) (node (lf 3178857) (lf 135249997512726) (lf 3178857) (lf 3178857))) (node (node (lf 11812593806) (lf 6641602571436743295004) (lf 11812593806) (lf 11812593806)) (node (lf 118211795902611) (lf 134151224066074) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056315) (lf 1098956382188765198) (lf 2056315) (lf 2056315)) (node (lf 1144003925214478352) (lf 108856349081636) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 113261375897743) (lf 927833893154439208) (lf 945864778902454322) (lf 113261375897743)) (node (lf 12416524441) (lf 9297969755648862617644) (lf 12416524441) (lf 12416524441)) (node (lf 16846119123) (lf 141303753916524) (lf 16846119123) (lf 16846119123)) (node (lf 3440913) (lf 137447140966420) (lf 3440913) (lf 3440913))) (node (node (lf 32437539397643) (lf 1144014371850010678) (lf 15570141288) (lf 32437539397643)) (node (lf 499761) (lf 9372063014101892137072) (lf 499761) (lf 499761)) (node (lf 1990819) (lf 1098953083654029320) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 1107967979624284182) (lf 3506497) (lf 3506497))) (node (node (lf 57727112241189) (lf 8043618164838932889616) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278989) (lf 10804822036) (lf 15772278989) (lf 15772278989)) (node (lf 136905641074869) (lf 76969169682444) (lf 136905641074869) (lf 136905641074869)) (node (lf 3375481) (lf 115454224154650) (lf 3375481) (lf 3375481))) (node (node (lf 11879702697) (lf 8855274910680699322396) (lf 11879702697) (lf 11879702697)) (node (lf 102762089264516544363790356) (lf 141302814277668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372081034555501002938) (lf 882783596853886990) (lf 9372081034555501002938) (lf 9372081034555501002938)) (node (lf 927831143637172248) (lf 107759387836452) (lf 927831143637172248) (lf 927831143637172248)))))))
set_option maxRecDepth 524288 in
private def p28940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8418a803b011a19fc34086650cce1a6437e874b01d204e4564c12513ed04e605b86450c862b5c31c84d906420c3424a82bb09a60c0c09c8149147d19f6321864715aa1924568864515ae23fc27184df1592150c2a08a87158e489c90d921f073e00ec029805512fa27dc0ab81fb092a0aec591867d0cc61aa408f8121242e103c2288459159a26e41ef91a72441489e321864715aa137c190831b04de48a4907521b8c86191c56a8acb08aa191456b856b0c922b445648541158e150c5438639063e0c542e287830cca19fc913920d12fa07ec90d52278c86191c56a8acb08aa191456b856b0c7217143c186650cfe19245688ac90a822b1c2a18a87063e0c54911921b83a22c8e01d805312fa055c90d4ac98c86191c56a864915a2191456b8639164631bc1b0836b24462b243b586650f0648a49138acb0ad611542e252278c86191c56a8b23245231bc1b0836b188a315448083f1244e11441a3833324574524388522984da09bc537802b1371489e5918c6f06c20dac321864915a2488c564876b0cca1e0c3238ad50c72137c2e292258ad2104a564c6430c922b4431c84e309b2154c1de83b9077e2b1c564897d073e023c1d9522383f207ec537802912f9488626f8321063603da90fc6430c922b443228ad7066e2b1c2a08b2306d631ba90bc6430c8e2b543248ad10c8a2b5c31c84e309be0c8418a8413024a15a44fb85c5242e045c3c185430a8219945438ac70cfe0e7c029897d243b07ec90dc3bf0119486615a8612824f049c4fb5217857612542e28613242b1e04909c7990f2d4846906897d002e483e07b89b8a41b138c190831f00a6028a905c40123a21e02196c32d24131c3c3618168a40f1b04386c7430e192ace11b8ab28d3f19ac34f4ba7974e16fc5ca52058662480e275870524031e343a951ff969a06fc60151fd86420c5409451fb862a0c34569829e8e530f6c32bc0030e521d9c32b519d89c6137c008800d06f519b63c6866c8d9f1b3c8ce8346a3f3090432851f7886e0d428fac22702d147ce32184bb09cd279e8f982af0556279a8f9c9e10572280a8f8c63f08a2126426951ef8606170c8f1d1d50df5474e1e491e2959f474c0904ac58b36165c4fb8ac502062b3a8f6c30d09b2052a8f5c4d30c461e8c3a251e982b604928f3c15b05820b9419151e5862e0c1c0ed51e3866e0dca8f0c3c3095e139c1be84630681156e32483cd0ab5477e2b18252a3bb19242ad51cf8df20c0a2dcd1cf060516d62da84f70b71476e1208ea2a3b3158c2d851d78cd61d428eac6650f05474e26986a90f321d1a093c055024d47463cc87308e9b19a43a684d2a39f1bdc3d1c7a50f451a3e3c7868e8dd71e6437551cd88d2176a8e5c11323931c9c350c77b0d41471e1e880a6967b14a42ee4b3b967a2cec1914c0f840a0b140e34c0d981a303c19151c58a521622376c12104561aac3c286eca387158c28051c1858a08ba0a2c159028946fe23191bd87920cdc1bd4b8797062e1c191498f82b205744c751bb85ca0a6a8dcc7670db503d60ae80f4a36f056417481448c4f18ec2518626a36b18ec31351b38c7a125418181210df246c63cc86a88a9318f43208548a35f1dec3c847378f4a1cda8d6c6c702e11d563aa84eaa35710d42db51a98d961a463b38690a34f138c005800f234b00341cf47178e861c5a899c039234244ca8d1c03703b206e236fd15d0d89198633086dea343196c36e519f8cc21b3a8cec6610e3119463288174a3370c9c89746598dca19648ccc65700051c4e389878f0e492b4e3228643062a0c3429a8ad3053618028cbc335232b1c14326864b8c96000a36cc7050f1a1b8232ac6d902ca195435e46c38cc21b0a569cad3186544de01c911f226d464e008839d0681464618f831500220e748c7c1c900bd0f6619483d8a31b4524391518b806244e28c4c31b062a08c28bec53522f944ee001913b02d145f627b917c8d0f1e3434351878062045c0885185865215b42b5821722ee0f628c1c7430e551d6627583d90eb246063b3872895a711fc8bf855f0ac6319c6429181061a0c6c128846f15a619643ac832909d614c463c4ad38652191c32286e50e52085456983d88d8f13ac363878f0ea946061218c86a2ff14d48bec6450c860c54186917b853617f28bcc32907b608648bbc72b0e861b9a8bac17f02e545562759155043145ce008800aa2e3191c321831b061a16c42d98439049d2b4e2b7857115a5194636386510dc608628b7c0ad174145b627184df0a1a0dca8b5c117016945a688c86e2a2cf1b8c8b2c6510d8e05ca8b1c243043145863ac84eaa2bf1b848aec78d0d71456e8ac915509d5456611182168ce71e34339515789d6085c8aac75922a71d9c37246538ef6194a8a8c1bb229f447c0db514d8dae1944363817082df1944363816ea297194c00151498f1a1c128a3c6470c8610d42d85145852208628a1c08f00f545060ba912da25a1b1a89fc52d0cbb13ac3ad865b8cba196c001513d800644ee35c878d0c9544e608b804aa26f06dc89ac1c1180944ce01c81b8a2630d24897c713225b1944327c64f000544ae275834922531d54893c78f0e254476275911d037144963bd86d8a2471d5c2755121886e0fba88fc4eb223b1b643bd8756a2371b5c88cc78f0d8d0f5619483d4a22f138c26f834b06e1) (q (ReplayFast.packedGroup 6 0x15842c44aab860603a437d87058f0a1a62378c22d147d1aa637d830284af0a7c57441898c92190c4a7864715fe2ae412b800b0312297c06980d500aa2bdc2da859b17c6308461d8ad323f6323c14a8ae883131914321864916020c5412b8ab9129e002c190812514260aec37889bd0e0a15a405b864715fe09bc22c81550c720c7c18d830d0d52198c34b86f90f0203a42e285c1002a144c2ca819904a229cc02a818918a91aa632286430c922c0418a82571572253c0058321024a284c15d84950de226f43828569014a055401d863909b21aa43cb811f0c1e03f42ef848115f51c1632286430c922c043238aff09be0c8418d8315014a08c42088125157e2bcc382856d1741095e32186490de226f43228b010c8e2bfc190831515962afc2b68257174202a40928a1284af1bc45da86430c9226f4555894f1572002c5658b290c8e2bfc32284df06420c7c18d8315061a163412b858b09da13bc28185070326103c01683e107be45c404785fb024a0a7c57b824f16ba2b145ba4b298c8a190c3248b010c8e2bfc55f856d137a138c26f831f063606445398b290b1a095c2c5850306760dea12bc6490c86137c26c831b061a15742b08257088a31b2594cc1f181205f45944ab98c86192437889bd0c8a2c043238aff09c6137c18f831b062a00340088191233a0dcc286852b0a06104c11b8af315722afa555cbb50c86192426c8321061a018c0a68a5f025a2f143248643063e0c340318aaaa2df478c1814aab83b60764555516d82aa03ac04691298d321e1433f4c6d95ee02f402a46f198fe44a405b86490c861914580864715fe18e406389f7019603240528a5f14262bdc02a85b508a2166c13182db17c631b461d80fd01f6461457485c123f61e2c125866b0de144a689486490c86253c00546ef8f4a1bba894c4df06420c6c00680f698ff0c8418d84df01e531be3c48c638e9e1a7262ac2db060530be15d8120980715b490c4bb18d5e1d12575c6990f0a1d22333c6670d011abe3d286ae920303ac48081208b43168437187798f1e1de2568cbb1185e0c6c186825318fe091402a4acd8c9219143218acd15a22c0256ac6470c8a190c581859b15f12b462a28aa6959b192432185410a8e2a8a55cc56d22dd2a4e321864915d619145768ab90a8604e45494ab9985e300c3218acb157208845cc4acb86360c541164335866a2b269038166958f19ac3424ab3863e190c3228aed0c922bac18a81d11526150c8ff4a6fa25213aa51fc6470c8a137c2c5858d0ac2103a376c1530dd927de1908315024927c62718321063e00a405149b9a4060cd24bec75309d5240635487990d2d1da6333876c8e970c6c18a87318ad208da2c9c6490c8e00ac295458d8b2613c42c64705815a02ac4f8467d801a002a326c66b0da50bfe052800a82730c7c18a81c880ab190c3238ad50c922b443228ad709c6137c09c801500aa2b1c2a082ff159615ac63d864d06f6311428185890ac2318c1fc8b988c9b191c322831b062a141c116859285ff138c09c801509be1c141bc85130c9a0cac321864915a2015456383bd0c8a2b5c2a084910c8e2b5431c831b062a19f401d83970e361c7433186670ed21e742a982ff0c2615a42b68ab28e0b1934321864915a2191456b8055158e150409c80150c8e2b5418f831b06ae31bc28a819914dd19f63218055158e04e400a84e306420c7c051874b12f9193609c801509be138c1b986430c922b443228ad700aa2b1c2a0832106362e6407b840f137203945d880a5086e037202ac139002a192432384e309be0154326833706f645b4295850308251936321864915a201545378139002a191456b84df06420c6c326854324222a1a326c6450c862b5c3238ad5159615ac3248ad100aa29bc28a838f18de31ec281864c80ab04e400a864309c6137c190831b062a015433e851306f60cdc5658b9901ee26e40558ac88cfb015433e8c7b071e31bc29087310c9b190c48086470c8a137c26c85930b12086c2ae856118fe318c61782150dc219343828331188a0d5c62a8441083a2b32398c05518de148428e867d18f604e400a864311fe137c190831b066e474c5cc80f7081e26e42b080e50a022ec41bf91f68cfb190c3238ad50c8a2b5c26f85690ad62b2c093c3370825015609c80150c861924568864515ae138c26f8543244e2a1c906897d024e0e7c1bd803b00aa144c4fb8731159628fc912867c947f04e400a86430c8e2b5426f832106361164907467d8c8a190c56b82bb092a192456883bf03f6055c3238ad50c720c8433e47318c8a190c56b82bb092a192456883bf03f6055c3238ad50c720c842b584550cfb17143c087830cc61994354867f0e92047c04484d3026a018c8f68a3e824f190c3248ad10c8a2b5c2a18a87244e04e400a864715aa18e426f832106360c541958337159615ac22a848d0cfa144c2e287810cc61cc420180f7137202ac093467d8272005418f831b033504e6321864715aa1924568831f063619f4289851514de04e40cd474b8c861924568864515ae15045a6803f234d04e6321864915a2191c56a867d0a2a29bc014897d005626e4914922302721d2c5918a87007a469e8fe89f696470c7c18a81d08e9719143218ad70c922b4418f8315169a150c0e38a868273190c3248ad1077e191c56a845902aa) (ReplayFast.packedGroup 6 0x5340948a1502a600844df826f08b217143c187890f0a1d3c33f869d01d202dc06589f10a56142c22486688197054c00a80850c8a190c18f8315130607ec1df80ca80431914321832100aa021c1b580210b0e191c4a984df063603cc2c984f70b120bfc207414d80aa021c00a85130c8a190c0428639007605344df80271306055c0fd83bf011a1a0c3a787710aa1053601d8087002a015428985690c8a190c3238b03010a18e40aa826f08b217143c187850cfe053490e8982829b19143218647160611641378087002a05542b480550a2618e42e287890e9e1a7407480b706c2161c324832109be1364186808f005205342958a610a1602ec011c44915f1008604386450c860c54190800d025228540a9801500aa144c2b486471606021431c831f004600844df898304de11640fd83bf0b8a1e0c3c2867f0197023401e81d1154d021e2c3831b062a1bc432286430c8e2c0c190831b09be03dc4df845904de15a402a85130c7217143c4874f0d3a055404380b701d21e043cc871b09c60c7c18a832b0b1a0cdc57683950252028c50a89831652005c01f8ac114ea303c0654395810a0ef4322864306420c5401d8125142a124c1ca458d8c8a190c31c856900aa144c190831b09be03dc4df86471606021c05b86b7062a16d457a408780aa021c1ab8587159628fa043c6450c860c8418d84df01ee26fc27183730df2021a2a7c6470c86142c2d840618c8a190c18d830d0cd101561908315024a190c322805515962b0202ac6450c86285410d8055137e161c51f83210636137c07b800f0c8a191c2c68643142a0cdc0138aed130600fc09c8061019501562c386470c8a086c2c5855d0abe28fc37c858d0566190c581826902a62554042863908b202a45ca8b8b17560cdc576849300aa2e6405b854f0a5e039c275869d0d321d5c3a787850ef61bfc35587910606047414685ec8b0f1914321858702722a9a334c2531301161e281850706420c5433481250b0d19a627184df06f5161e3998503233a06ec02b85030c8a190c3238b03010a00a43348a750b0e1454560816117fd1cce28386450c860c8418a8b230e6604a45538aed0196010c50a4669862a0c6c3228647045a16322dac0ab024a2852043c6470c8a190c26f84d90886021c56b85b50cd126063348ad68f371574281850b0a011e5e28e85008e9710dc06d40cb81962a4a399c4e3073d1be62838ab88cd319143218ad50cd22be235bc15504de11640738c6f0b891ab63a786ac8cd70d44286837a80ab0214322864309be1364190831b061a111456880f304a6150402a8ad515f226fc334c0bd17751996283850084af095c5088a050212275a12bc257149e03f4573432d864a0cb2331c337073d0bee17d8297052230fa1c8c66b0d6d0bee5f382931799095e08180fb14b9062614b81b681a3305c63a824318550216324864306420c540c480850252284a065cacd1699021e18d830d049d021604280b70c92191432184d906420c6c186814914be021c57d80fd072226f405c805501962f9c29a91df0bf5032e32286430c922c0418a830d0bbe179c12b4087810a02dc321864909be0c8418d80d10c86192404380cb15e602ac5be40878c86192418684d9010a02dc190814914be0c5409880fb15d20bec5798391137a02ac04385df05410e4604280b718fd0bee3218649010a02dc19084df0636032c068c0f31379032e3218649061a136404280b70642052452f86451602191c57f863909be116413780bb15ee0f7422284810b2a177c065856d15962afa065c2bb092a183c90a85c0810f1914321864916020aec24a81530312191c57f863909c60c8418f856b08aa183c3cb879b0f3e198c33286690d2e1d1c39986ad09a6100c617839115660df457783bb1302028c4f88027002a29cc4de826d01d502160c486490c860c7c18d8315061a07445518085010e070459d4087810a190c3248189062a0c7c0e88086810b190c32480850cc61e5c3228b01057612543238aff0c72300c309874b157d021e0e18aa2810b190c32481530312191c57f84e306420c7c34b8781010a2afc04389bd08b209bc07480150146260400b8a730c720c7c18d8315046e066c2b485130b89021e26f8321063603cc32186470c922bfc043826d01a229ca043c6430c92021455f808715ee1e0426f8321063603dc011831b0c86191c3248aff08a2253c31c83150016032c11885690b810346190831b09be00ac07b40878c86192437c864516020aec0a9864715fe18e406780d114be015413182db0606137c190831b01ee19243218027005626040fb8a72810b1be435886970c8a190c3248b010576054c0c4864715fe18e42718321063e09a459489bd16ba13142288af718fe033c0688a5f00aa0b6c181813f00c6027c4c080870c92190c26f831b05f607dc0428a73027e00ac52f80cf01e9021e32186490c8e2bfc5ae845115ee131434b8b29137a09a437c86b10c8a2c0415d8153031218e459a80cf01a2297c02a82db060604fc0fb808714e600ac5854b5d8c8619243238aff0d2e2ca44de82690c8a2c042b68781129e18e426f83210636170407b80f30046002c065c6430c8e192457f80cb01922bdc2cd8054965309a40a984590152039a569c155092a02a46174ac5974e2e82480c15512012ae632386450812))) (q (q (ReplayFast.packedGroup 6 0x1ce239fc7990e7d1bce3cc86f28e7b1e9439e475f8ece1dda351c7670d451a263b386888eb71dec3b246758ef619d23a8c78f0ec119be3c7866e8e931e343ba47478f1a1d7a275c75b09d5134e3a884d28e8b1d2426946ff8e8e134a37ec74509a50c0e37f83028cbf1bf418140038cbe000a1ebc32907ad0f6e19483da8277054409d413d82a204f2045c15701150d261938348827f054409f43778c860dda4c0c6472399161e0af85868bdb00442f6405582ae0152480c46323a51e4e13c91c08147057c051409d82be0272050c15f0141027e0af809e8247056c091414982b205222acc6490ab1155e324855681ef057407b40f182ba03c2079c15d01e51876322861c8bbb191c2ee46378c8618da2edc6470bb5176632385d88baf191c2eb414782b2051a0a5c159029518d632186348c67190c31946318c8618c2317c6430c5d186e322861a8c33191430c46178c8a185a37dc3030df61b463c286d08f23086437281b68e030c0c26991d70e011d4e27586ab0ea51bde37b83028e070c0c38187008f0f08640dc86e5a3721b923c1c08f00b50796047807683bf077c18481e480c30c9c030476da24e1aea33dc69d0c8e190c2d9823909d61d6c8aa87430c7219ea011c6450c86008a3aed1270dc50d1689783448eaf088c0b1473388460d22271c4e309be0ce41b8406d806a01b2395c4f90015167e2df859e8d33191432186988e371d9c3c946d38da6321a37cd11f23451bc60ec8c1c8da7316420e8c668d9f0c9c1a246b982d21ade27592010d711aae3c686b902c905ae0bf816a8d3b45f4342469988fe17ea342cc3305f60c5418682a1063e0c6c63c8c05045a07245ce81c1044229e2341c4230d030c9c898467b8e560f6a334c6c702e5194e3ae84ea8c7317ac2f380208c2303f454545b59516179454e406d825a01b400186530cf5164e0a980ab04d603aa2bcc5790b0214021bbc4b10c6d0dd61ba84dd06ed16361e484e68aa319042a84587879e027a2a7c64504fa15f42ec412982b604a2242c2bb0c210f8e3578694872b117425a83c309cd0cf62698bb1027d0c8608485e704223e6a17fc4530176039a0a6c157007e124c090412582a60adc01e8120819709bc22c84d315d6039a010c6450c8627dc0108a148047158c2fe402180460084322864309be0c6c18a841315ea164c05786388047008c01086450c86191c581832109be0c6c18a800f002204a411b80f7142a2b044df80a9174215bc19e8af48047191432189530046002a030c6cf02e5008e065802300421914321864716060c8426f831b062a2e841b580f7137e018433440cb80461914321832109be0c6c1b580f7137e018457a80ab13ee2852030c02109be10441f183df014a153c03040238046018c32286430c8e2c0c042832109c6137c18a80cb024a2bd422a814d0a2a29d41bc8029005600542c38983137e055c1df808b04de1a043b7869b0b6a03aa0a6c6430c8a049457a8647160600841ca8c72824b1634065802300c6008432286430c8e2c0c4a9808509c6137c28a8a7506f20cdc19e8029002a161c576800b13060ef40ab808b0d0a1c0c3a8841107be0f8457c8afd090a47c2065c35900421914321832109be0c6c18a80f7029a049411880cb137d008e011869906c20d5c01086450c860c8426f831b062a08dc07b82ff08262b044df868317411a6601180210c8a190c3238b03010a137c18f831b062a08dc2c68ac10a2a29d40cd83590056164c20989bf0d0702b457a458d804231cc5ff86450c860c6c18a858c872b0c6c18a83948cd32bd41cac56f0c7105360108ba10c8a190c3238b0309be0c6c18a8ac50a1e08c4560856f15ea10442b2914680471914321832109c6137c18f831b004602844c1814d01ee26fc1ca8b31161e020c5ac45ed873a01620a6c9f70046464426f84e306e5008e32286430c8e2c0c0428321062a0054011851514ea161c0158029137e260c1378459077e17b48b6812500421914321831b062a053231cc237158117b601d80850c8619143238b030046145453a802b137e0e542c9c0210c8a190c18d8315174208dc5c08ac104462e2a1cac0210c8a190c190831b062a04a40a6c237019728540548ac08047190c32280cb00460dac00a80210c8a190c3238b030642138c18f809f0052009c01d8a75137e09b422c814d0bda2bd41ca8aa7009e28542c982b323122b021cac6430c8a2bb401080850a8a31ec6228395173117b601084df0825053632286430c8e2c0c22c803b0042137c0298051154e285415b814d0b2702ac24789008047161c04286450c8618e419084e309be0c7c1b880230aa20efc1de898315da0e7404f4023804231cc2c380150c8a190c3238b0306360c543b687730ede1c0c3698023137e00ac53a826d031e16365ca8237044e2b02011c69b0f0e2c1c62886450c86191c581863909be136413784590b8603a42ca8423016e008a2c3c0850c8a190c0fc81fb14ea00a44c143958042191432184df06560ff40a640cb9306138c26c831f061a032a17fc0210c8a190c3238b0309be0c6c18a823708262b042b78af4829b104c57a40cb8766078c322864315e22ab40348b6e81131dc4043c74f0d0501560fd83bf0111008602a85130b0e15a432286430c8e2c0c32486390642137c26c831b062a0c34043801506c2) (ReplayFast.packedGroup 6 0x2a7e19b838895370e3c549c3a107112a4626f8a5a951f03f45014a8d805e196a53bc9f107b129ae374821694bf2b241994a51875a0e32515c3250cb9286e25582e323d5281e1718624933b12ac17187008f071e8c312476f940e294407d8ad88de327045158103144d1b4e8d79125036e151c2f741b9852e06e233dc1c102c9191650d8a6b01762672321c241042918e633081b68a9744f456644e3887e094226fcae501f6283a26cc00d0f050f5e8ae816685f7458409cd153042902163868332804304e417d8c8709be0084282850718e631c2010c4ef09b200848c28649010a0f5c2718a9887af191427784d918f200848c2808507ae138e1a5838887af2a6c2a08a8e810b31240428021071e0f5a26fc0850042461463c86490c8e19145528aa10a82137c63c91850c8e19245508645154a150419c8a9085f7461463c8531010a0ca432486470c8a0bec5528aa10a822a442718507067e30146428c8f1529138e63c82fb010a00848c286470c922a843228aa50a82137e62483d78ede2e7217dc0850042461417d864509be138c63885050a0631242068c85180a0fdc1eb8a970e4615b45ee44e3810a00848c28c790a620ca42718507190a1ddc322831b062a15ac2b7822f14fd138e0428c4918aa31248c28c050a26138c2778c49010a13c434e86430c8e16c4010918518f214c419991170e121c2c3ad91810a960f541c7846f0709138e28a830d96520cca010cc79226a13bc26c84150d3a021427886430c8e16c46438351075a2dbc01b8c790a620ca4322830d0b2e0084549912306fa44942fd8a9f036e18e4645430d89b20c7c18684150d3a191c1a883ad03c22dbc3788a7689b3021419484f109de1a74323864318f214c426c85b100461054619867b191513663248c790a620bec54680850652137c26c84410da625f48a491851532150454784e30a0a140c6248a5f19092a3617d84ef230a191418a830d2312008c619829d19160a4c54651898c8a137c26c84410da62a6a8c2d13518f1021617d8c66804302142a08020a26f0c9c32e4bdda2ba05a217dc4ef0d32191418f8315061a0a8463c8c8b05f62f7428381c9180a32140e0860915192f766458bdd18920c9463c852f226d45f61ce8388a2e3148401651658392015a8a3c597225544c61499154a23f05fc0b84e91844e059a628cc51042d1b7e0bf81650dbe05c26f0c7130691008e18a830d0536008a34cc5670d31323e2b886b898ff00d432d4c7ba4060cca32ac655036d31d690986fe98e716fc6424c6d8e1a0cc24dfc02f137d316614980330f2131561fc8b9c98a345dc1ec4c4582ca30fe8b286ba8ce3006c36786710e3130ee019865a985f1da43d54c21806606d23a9c1bf0ea5307e91586ce983b1b3c5748710982f0bcc0a5402b805609fc07b4c0f85da302613a8250980701fc03c8bff8402028a5f3c27104a52b161488ac497c7183c5ead213239d2f361218172978b02947994bbb85d20a6a5dac24702e52ec620a83f107cd2eae14d8604974f0c4418b82309743091410c4b99a3321a8c0874b49829201fa5a3cb49168e0c8a5cacbd517a60c8a5c5c243042915ce2df85729703110406d4b7d87ee3a825bac46701e52d76104855896b310741a345b98b7218925a6c46f07b101260e180488db31b6410b4b3da27a05921bbc6030bfa0bc41bb4b3b8c0a17ec161861c966b09dc2ec4b3186622ca6903816496471af489281b6961f1b9410b4b0b87ce096620a834684ab09641838254960f0a448b14b0385960722580c18102e52bfe1f8919695fb141c204834095f7091c1218de095f3090c6664af795da0fb223dc47b09cd2bd6301861d060a18da579d15d15992bc62048aef87d62bb6002834095d7159c1f74ae9a2920cc2573d19506612b5e38b834695ab07f40e44ad187f60f5a567c55f0a06140233cc2451559180633c870e8bff180427d85fe959b05f40b24acb8d1e0312562c2430f0d2b0635a8302957f07640ba4ab988de0f6a559c5050a012ab61118214954f07244594aa384a22a7613a80da94f307640da4a75838205a23bbc77709d51c4e38983d694e71a448cc4a618cb61b9c10a4a5f87ee0cba52ec22504291e063c092130c1d293e3a486e0947f07045024a15883a10847844a1387ee0fec7424a11a0060fe47484a05830e05924fbc17702c927c68c186c093af19dc36e49838442260a3b7c3f90edd26fe041914b0cea01224dec223130708543d2d15f02d11e6614887908ccb157c332478f844244ea3c6c2bf03991e163a687ac8ef70ca40014777a3060f5a3bac64f224e0d1a3b7c3d70ecf46341974765865219723b0c153159d032e0aa80ca8ddb0acc376474f82a646ca2c9c4570b250bfe0aa82fe890b18f4242474382a630ba390c6471679171631f85c48b8718fc2e1411f82a6047a08ec153023904860a981208c4718ec31146258c761892310c63b0c410cbe192832e86670c941994331864a0cc22e0c63f0b81183631e860c868f0c9c1a3408d82ae02322a9c6410aa503ae0aa80ea81cf055407340e982aa03a2307c63d0c1d184e31e86128deb1d3c39046b58e9e1ad2001c6f500051ba637a86e88d271bd4349468d8dea1a3233cc6f50cf119c637a86708d4b1d0c352468b8e861a2a33bc7430ced1c7e3b7871e8e3b1dbc38e47398f0a)) (q (ReplayFast.packedGroup 6 0x477450581fb0b712a3e0ac815b139e12ac31e815f12d2053c4fa8a0b03f60efc38187010f16182c2e249f589ca0c742ac47938c7a056c0af8969029e13942ca87930a26170c3c587030f4f07cc0fd89e516ba282a3c9c5950b6a320431e815b02be25a40a784e5063a477463b8a0b03f614542a1870313ba27943c585c115b215a43c989ee84930abc31e860702b2056c4e782d502be25a42f085b509c20c640a784e5063a09242ff825713ea47742ed85dd141616542b481fb0c421e9c3d792130e06183c133848d13de15fc50449f58b6a32040ad815f12d205642918a0b0a821dbc4fa8b2b002e14a44ee49f582be13940ae852906d64694016424989b60c2c31b82af0c7a05640ad89cf05aa057c4b485e1029e139418e85950b4a27d405c82610ab2282c0fd82910dee1bbc1244a4b82be05644b781fb149128060ac815b149603f4500499982b2056c547498d82b2056c0ae898b01fa265a2dac5df09b60c2c31a85b49223015408b80e68f0b03ec24a8a5a8bc305640ad815d133203ec4c645b58626177c30d815f02b2056c2728257152248f44bf85e103e607ec2da8b5d15c117860ad89fd0626177c30d8ae5092a0aec0ac8a4709560b8c31d814f09ca0c743c283030e061ebc3c591b50b2a490457091dd0a2617842918ae28bc3056c4fe83130bbe186c57284950bc2056452384ab02ba26ec0af897f122218ec0a7859708b22b7c3a685c5077618248a38adb0696314a920c14f0e061dcc0ae89bb02be25fc2708319077e44a4380851308b2176c571478582b2291c25582e302ba26ec0af897f0c76138418c814f04d60984137826714e22b0c5718ab7247e2b841df85290bb648b42ca85a715ba46d456f844f0f0948fe272831d0a4a4772560c0b904c22b0409f4a9182b2056c2f585e5152148f60ac815b0bc62a3e5478a4ca4770c4c18e81c8a4730e74008917d062a0e2a91bc47f07ce48d623182a2a46702bc1974aa195420f62509c2f503c528465098a10a463195c1ec522f837e059253cc03714f1304e0a9815702a2009c4b04b1f82a6055c0198044962f304c58f817f162d304e0be81871825302e61b8223181548b613e857f0bb948ae01a80028817102c151522983821e92913c0390005489629a83a50719488e1e18350a44314f42bb51cb88c2119c1f342c5858a08b20e7c1cf08e6472a90fc38b07820e3290ed1990d12454c05a921b8206085a90cc3f906661c2c8c09214a42f0e741c3466b89aa135c3354b3b8a6a2cea5f9c3c10ace2bac5f983eca42b0fe41ec5211837e45ac0b486890d7d26e619289b8a41f12bc1c54ab38a162aca3acc3290eb148360ee8076a40307140b244e386320564185815d01b2138c06d516582be056c189831d22c947fe62f8c530a5e13aa8fec033006e2cb28fdc41f048245e28f8c15f02b247b61d68078a3d700dc8f5803900662cdc189831d0392057c0ac815b00ba0df403c51eb80722d6a4cdc2210f4b1e9410b474b8442266a353c15902ba02943a5411d823a04ec35786a6a3cf1c1435451e389560b8c09e51e18576183a042c0850dcd477e32c8218a3af0e8403c51d3864a196a0e7c47307b5072e0e58311039d4736016845d079e0a8a894c1fb077e1542225c26f08b203a4894808a888f112c26a8446a383117422051b980ca0b7c09f51b384e607fc0cc51af84de17028d3c47307b146368c68332a33b0eb41c4519587fa0ccc059868d0e1d464625783b2a3130bdc25f814aa30b15b479a517f8c36164289ac4b10bf218ca898c2f5190d445e2ff86050abe1872647c35118e712b46394c7598ea183a645c4bb0c69321e25d8636803b039400e402b88d600aa642c529033531e625784b507dd1bee23f8aea83171bec0c54c7388ba0c7a638c2c123d1319e1aa82a298ab081415f823497072f0c08b8b82989330ac19746478a1e191a619c037000530ae8c683d895e705f40b88af30d890f161e2820323b930861e68556980b12e40a34bf388b62fbe25a82a297c714cc89844d9811e003426c805980b22f7616591e897af14d41c54bc188be176a267c4cb099a133c2f282d717c510e605284390aca0faa390c2810e412e76054845301cd2dbe169825d239d2ca606680f295b309a42b685c081af12e406b82ef029127de2988c2093af0b3430d479788da0a0c07b475788ba11ac06e469d88da03ca34cc5210f2d1a16375921304520a54307464986d6104a323c43f06a101260e1804913ae30822c6c99b14ce02ac4ed44e789f213cc295447b88fe0e2a1cac05f00b2081c05043239e5a0fdc7944021804211ea18fc0210b190c6e0108394862b00848f042a58042479a151c02109cd08d6010832284670a4c14b8e6e81a30a8c18282a4804708d4187823280431a1456c855f190a30146198b29004216fc18d868515b2157c18a822f063e072463c86470382088c53e40218d320ca463c853112fa4574010869d0c92191c0118bf3185607044fb852a80471a641948c790a6225f48ae80210d3a192432380230a5605dc3ab80d122aa0a445e040d198f21a64194853112fa457432386490d3a008429581770eae2ca41218bee80471a1429a802301a231e42988699065230ac8aa829117ad2ca634285350046321a34cc6850a6a1a64633475783821d5a56cd17f0d092a8623783a10719) (ReplayFast.packedGroup 6 0x27fa07fc05501fa056c07f89e902be259c24f898d09b60c4c18586370c6a04c42ca8a0108b204cc2438a030c3a17c42b4812f235e16ac2d6877f13f627cc35780bf237103fe07f8055093e03f44c684db02b60c4c18e830b0c6e18d42ca8131140211640998487140618742f88569025e46bc2d58a130b5a1dfc4fd806313e61abc05f813e826701544c6845904de057c0ad80fd12ce0efc0fd864101fe127c0a78313063a1c043a687890b8215a430e81c913cd04c60ad80fd131a05640ae87350a3a27cc06f80b9176504be0ad882b0626121c2418a0313f215e430e40ff82b6015407e82df0d5227a202ac0ff09ca0c7402a82f8823312ac50340cb8f02171202ac15d01fe26ec1248ae308b209bc1ff815b13fa057c4bf8159148e053c189831d03f60efc06584df0c36187408c8055056e07245454119921e05744dd815f12fe0564523815b05c604cc09782df05b6095c2258aa91586182c00a8017236629c202ac131077e07ec38083030232046c0438c6300aa04b4073413183f604c2065c1fb08b209bc15d80cb026304dc09a81310606021c631891081970aec24a83bf03f61164137870109a604cc0978ac700aa045c065424987fe03fc0ae89bb02b6057c4bf8159148e16d427084c5049209ac130826714e22b0c55b923f0e6a2b8412b83bf09561c840ae89bb02b627f40ac8a47029e15a42bf857d15ba137c247845718e90ffe07f84e5063a190417cc55915c1092607f84cb098a09240ae89bb02b627f40af897f02b2291c2da84e10632053c189831d0606473c0438c6324260ffc53880170b262b7417c861d0bba137c2918495090a2b841df8543011a2a2c0e8c03b03a10ffe07f84cb098a09240af897f0b6a48fc1ff83bf15c1132e0ac8a4702b60b8c16d82570e6a2b0a262c15b01fe27f40ac8a4706260acc15d8ab710ca137a1ffc15d1376056c4fe8159148e13840a78303239e318c909872105f22b74247845701561c0409880e685f315a42bd84df092a183a124c15f12fe07dc0fd8a71247e2b8207fc5b502be05640a7815b0bc2092407d82ad12e603fc26284cd0996115c229845914a6295452c82f90a3a095c1ff85210e0607dc0fd8a230f26295a290c4e102b209ac1338a23147215fc39043ff89c20c640ac87af0f42188c2ca85d90ad215ec1ff451d89b60c2c2d1863685f305640ad82d305ae28f439a825681ff056412480fb02be25cc15685e10632053c0ad831301fe288c00b81f704d60be412b89f514ae19041df851d05a628f439a8a590a2a14848b6808d015219fc51c91d50e621712290c15902b60c4c18e803b007a0744378451d84d607dc00b8303141a021c3b742f98bc209ac0af815901f625cc0fb8017055a053c272831d0c760b5c5068303022e021c04683bf0a3903fe0ac824901f6057c4b985e10b6a053c0ad83130a4203fc17c826104de099c51e8a59147248fc52b83bf0e6a095c2a785950b4e295425186230f5a1d343c288658afa18722a7c15901f6057c4b982ad09c20c642a785db166a1e1452d85130ad2183c3ce876922511cd626d830b0b4a18da07fc28f01fd1aa618e830b03b903fe12480fb02be05644b984e5063a03fc0fd851c87ff183c52d40ff849203ec0ac83ff147217840af8973029e148415683030f26295c35687030e6a1e8443280ff062625a430e85690b0a294c247814c87ff053c12480fb0a420ab435487050bc202a41ff80ea829b02ac0a68ae7080525a612480fb0b6a05640ad8313063a1e1452d84850a860724378479389ca0c7429391dc8edf045c046452182b2190431f8a57247e29621ffc159049203ec272831d07fe190428ec55914ad0ffe124815901f621942f0815f12e603fc001870f0e5a00540548863055a16d4270814f02b6139438186a906061cd438286ad01ce05343b783ff14a60cbc19b8c4d06f6148428e85350a022b3c2b3840c87ff05340af815909ca123c0928121007626fc1cf8b57065647b41ff8b8f083e0f6a124c5e10632057c0ac814f02b60c4c18e89cf12d20b541248a0f0c3a1e4c2be857b13de28241548267015a115c5828a0d13ba48fc50581fb0d521c1407580151909283600b81f723ce03aa3c9c31302b60924507861d02b2273c16a85e109ca0c74506826f08b21e4c8ee8a0b151e2a44155923b13c92b6601d808c9523056c0af896903f61164137863f0ad2136c0a7830b0e061e2c5484a8f82b6092450783131073186c30e855f0f4f14d4302479382b6283431f83130c3a15a40ac89cf05aa057c4b4814f09ca0c7428985c50ab21e2c50581fb0e060aac0e489e48c17136c18585f10f3618da124c15902b6273c16a815f12d2178427282af0492283413784590f26182c28987a70c0e17fc22c826f0c7a136c0a7830b0e061e2c41c460b8c0e09bc22c87930bfe18f40ad815f12d2136c0a784e5063a0c2c8ee8a0b03f61c0c181878b010e318c3058839951e170a305c7a10c0e17fc2da860b0c1a16fc63e868d8ac614d4301460b82b60c7427291dd14161e843c5815f12d20efc22c826f0c7a20e40ac89cf0b6a053c29b860b0c1e134c2b5856d026a04c4329805501ce1a348b5460b88b2136c185860b152346bc547c5950c6d1e4e31e815b02be25a40ac89cf0b6a136c0a784e5063a0c2c64087930c66095c2558a8f0a26)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c237853108051d1e8ae91490e8e059419885450a2d27de20f83468be314c42f849f38a6227be913865293d300e426f49e7a2fa0f0c1ce91910715015e8f4805693bb05fc0be8ca693ab26c415183a50711274e1c684ad090127461d589b0939f1b9c8ac49cd857a08ba2c9c1510b25272e30485ee938f25f48ae8a74938b059c3b6c76d0d9d270e01c8602937f00e4148914e93770a4491449b985ca08d24d8c39b054526ae1cd8389078e01621f2c3e5085a26524cec4f1133920e655a83e71576042441c499d8856118c1f549998522085a4cac38d243e2fba4c6c291010b021410b497f956228c405d89aa92e712cc0a349698cb2085a4b3c967146e02e44d84967817e02f44ca491188260faa41ccc0514691e7e10080a08f271ddc6ef82211c410cb60e0832c8273059c09c86be8f0b0bd431a4781878e0eca3bbc223044e37423b7cc2b06651d668a483328aef293c2bb474d852231423a1c7431c960ff46ee47438e861d323a7c4f109de182c23f838d243e12ec1d9405980b2016a3a6c32518f51d0e2988e4486930d241d08ab907191cd660f83328e6711fc23d8bf307191c4e192871323591cc60d081648e4305fc19287010e2606840d68b3c8e27194c32e86c3033e0592380c17f223e46b436686c50cb645740d381648afb10542be46d38446190a29dc7010a760cbc387870b0d861d7c91081688a7714fc29d81690da615da380c32522c2194c4dc875f0d8615dc2a381688ddf137c32946d38ebe1afa354c29324511a7601c82910cb24562346c5bd0b6d1a1614891588cff120402a4663807237ca305c47f1675180e299865c8bff14cc2988e488be313bc2d745e187120e341c7846f189116d62988e108b5f1d644dc85ad88de16a61c7838a8b4702d48fa805f822a06ec02f45938c7626722c1c1551581160615786848afb0ca43bb45798a621b4a2acc32515cd08de22b8236829b05540a6408782aa021a024c0330091153e0a88a1a84bf00e4562424b84be092a29bc2a916dd14861a98c668a3b0c948a54335864a0cd226fc3270005134e1338b9c899f141c57844cd864e1cca124c45904910236285808c832f12548f04195832e0c5c0ca44cb88b246ba262c0a52241127613a8b288933070c4fb447b8a6a11ea244c2830d391216175913488e32d6420e871288970c2418b824e88070fec3ac41fd83fa076a1ffc15504ce473a0f7c1ef0aa10be60ff82bb85da076a15bc317062208b2125c2e108a602f42ce816d01d2092c3778694851313d4135c39907860e2212bc4b10c69092613785c2846f02ac075840323a21a5a0e8d2270e1d053622c826f155504de0ac815d000a036a09ad123224a29e2099c565086a0fba097c4e109ca0dca07fc4870bce11da046c5030b8e14aa043c26f08b247ba02acbdb02b2056c02a80870212040c0ae898509b60c2c04680ff0c6e16ac2d680df139a271405e8bb281ff023427a85b50626445c644408d8b6a0c4c046861d025e0c4c30e84db061618dc3468634811b02340ad8055010e04240af8159020625844fa89d1077e07ec320815d130a16d40a7856901fe275424382af0c1e1e7c3a6845708a611644e589cd13a615fc28e89c304ae099c26740ff811a056c02a80870212057c0ac810312c227d44e883bf03f619040ae89851032053c189861b0abe03fc2be85850b06274c4e5850104de116424185f10e9a095c16b8289060503fe189861b00aa021c08481030266056c0ac89c30626186c0ae8985103217c42bc89cb015a2e6a046c055010e04240ad8159020605744c2881909b60c4c1858499093a273412b86370c6a16bc2d485ab138a14d428086030c3a16042c189cb138602b41088b88810f057c0ac84e5063a03fc4b78087077e1564524408782b203fc02a815b138e021c08088570b6a0c4c097861b227e445a043c055131a021c500845904de02340ac815b01fe271c080848910ae16d426d814f0626139418e830b026a1d343c4879f0ab218dc52485950b8215a430e8999090a14dc32e413580aa021c500815902b603fc4e38489131a12642388a4508b2056442a815b138e136c189830b0c6e18d42ca85ab0b5214d430185010c3a160c2b48581146646bc52180a9241504c630e8602810f02340ac80ff00aa056c09b80870262126424e8a450a3a095a046c15901fe21542da815b0626139418e86410c7618f45848a4904ae29348ee860b0c39021e0ac80ff02b6271c02a898d09c20c6422b84531486291428e8257026a292c0a680870bb6177491685a70af628cc51d8999056a02a413382dd0e9d021e09a8a4b02b2292409b815f12de144c2948a1d002e023404387710aa105360ac815f12de056c4e384e5007600fc3318a40826b139418e8134826f05640af896f09ca0c741df8136826301540ac815b01fe271c244814f09ca0c743a686ff0f3e46c48e88131026f292409ac52323b904c602a815902b603fc4e38101091226342da831309ca04c42b4861d133212142a0854314821bc409a8a43026e28cc569803b0cc504de18c8313046d04d60ac815b138e0c4c18e80ab03a21d0a098c15902be25bc0ad89c710ae0c4c8f08a4d0c3a15ec2be8a4314660acc0a640ff862603fc41c8130826714d488b413181fe16d4097c5ff191103fe0ad805501fa139418e80ff0ab2) (ReplayFast.packedGroup 6 0x1c8c4e2909f1f9e088452a86e71331006e529801b064e282c7d190751ffe0884521865314af0a445354a0b8036282c8004a55864e31fa505c01b064e29545058f8a94ab0c9c5228a52938f14c44e34a53868613bc529917d073a0f0c1c583d7095e018c1d94a5380363a147528e71064e3aec527c531038226fa526d0c50a0642fa525cfab052241f2523c291044248a2521c5312185290611086a8947b088453a417382fe05ca51dd17707b528c656586e293f727ec75f85051db927ee28185071d7127e6047802c8cdb02dc053401b89de19b41c58389095e0d0c00d806313f11dde14881b682e709040b945e187f2178439a4721816e471a388c00306931c6439683488cdb0d0c00d838f066215643838035224e1b3c1d089fb1cf5006e00c8711003619b44fd8503071e0c9c198870d09d614c476c87210eed1e4e299910c8eef14c4830474f8a6242723a3c5031db1006e00c866d003627ec7734711803219b44fd8e8e8cdb0e841c78c1c8bc30e842f0401b87ee178200cc3270bfe13bc1c483a107ae006c28185070b6a400426c90b9014a11ec33c80810032340c6878cdd197228f468a45b58a0613bc1c483a1147613642da80a508f619e4040801909de0e241d083270cda1b3c388915d1a121d3c3a38167044232fa3a7c17f19f919b66838d2119be32f451e8d268b6b13bc1c483a1000a347c36787110cda457487681870b6914fe7f781811fb5006e1eb84ef07120e8419380c70a7e1e4c51d8a310e9e006c87b474f89de0e241d087770037029433c808100331b3c388866d22ba006c00c874f030e3a6c0728f1e8eef423c111877721d928c62828a3120f242ec862847b1f4e3afc51e90cc94631414520847b20ee088c86590c314623e92520c505217128ee27783890742405423d83270d9e449c3aa8a07a04214bc8154793864e1e4c677453f89de0e241d083270a7e1e4c36787350e2219b48ae874f20ce0ff474f47939a3e34b46848d2908f6088c6718a311a6114fe277853f07151dbe5e2908e8e4b089c338c0e5232914fe80a90271fe6408423d83e100463a3c8158617044a0ff452043d78bfe13bc1c483a10e4a140c283853f09b240044e290bf20ea343c0c383d71d7514fe39285ff09de140c1c584d90f2613bc1c5846f0a7e1dbc90c86708edf486465f453f89de0e241d0838b08de0c9c3b792190d9e1c44893915d22921d54198853f140a3b6a3b7c4ef071611bc3b783f919811e4e23792191d1d1c9606384ef071611bc1c483a10f26281c51d87250a0a290c84f9101030e3b8c1ebc6cf04420f5a521c4ef0e4619c61c483a10cf23b6404081870ce11c9627783890e4a0e2c23783a10f26281c86284ef0e463aea51dc4ef1a561c8c65f4a0789de0e241d089c5864e1b3c89385310ea91e4e367871523020f6481383fb1d1d1d3e002817d159a281c00d472589de0e2c237876f07ee486477345ff803a38d22dac01b140e2812082c72522f21a3c08280c4803b1d3c283850309de17fc4ff8a431c1216d470b8e291ba6328c7138221030e02940b38de3003a1aea2dac5b50e9d1dde0c389c48e9f031c27789ff073a291c3bb874f0f25168612285a08eef1d0c27780c713fe0e746ff8e2f0eee374c70b83271475291e3a184ef018e27fc1ce8dff1c5e1ddc7158e170d5238ca4ffc005071219e41e3839581420e5418891e88bff031c28385ff1c590f5e1eb87108bff031c2dac9ff14860e3c19384ef1c1217fc52383310e1e1c3436184eb149a16d41108a4b1bad16d60b3817f0b69293670c8a4b88fe29261c683a11839291e19385031c8227cc6fa45ff871e0c9c2ff833094870e3c52184ef071a0e841938507183a37fc70b8dd31c5629162988221138d17fe38685ff09d5290e1be85071c5a27ec6ee4a3d844228c614a852f22ad27fe2778389071612bc4fcc7810cf3001402c433587f2088419a40c789de031c33c8b650e8626ac71240c789e213bc04784d9018e280c0538a3102ba279c1c683af239626c24f3c37d13fd19e627789e70cf126ae8be839d071612bc00289aa907300148b2467993f21e4c05286790e86374a3c9c7431c4d19e64fc8a3d0f26008c05387431c2e378c6f88b631c5e0c9c27884ef10720fc4521838d07ce0e841f28e310cf21d742664a439c5638bc193847f1c660a54297915a907337c42788a431072118c209483990722aec8db921d020e28d2521ce2b1c5e11fc1f08e330c2e29063048abc947b00142778e0316be1d0c6ff839d071611e44d5c9ab148127e627783d1014e031c3a189f913ce374a4fcc3d1014e031c3a189f909de28f48be839d07860e2c39184af16e229061b482a2947b0f4405380c70f260c9c70b8e2f147737c41fd80ed146d28e60e08982946f000c90e872d07b103b601c8df0818f023c26c8a031462057406380ed00f20ebc4d84a31800a45c24fcc4ef1c161d0c6e68dff073a27e470349f193e23a42337c3f90665040632d80b502020f6200ec66f0039288e0bf818719f127fe04789ff096601e250dd13d147d284e298865c941f00e466e401d830e0072506c0391f49282e2988a0980721bba503c1bb0102016a501c39d0a111c8e1fd838b08de0f64391868722ba168e00282270b45280601c855893ff023c8a1807913fb0bcc0a449fb87f2178627785e093f3)) (q (ReplayFast.packedGroup 6 0x47d252dc3271492427c01986ef8a621bba52ccd650a0e3582524cd950a0e368251fc17f245d28de1938d9520ea00cc5094a0d844e427a4ccc1bf23e917864cc81010bc20c9c5058eac93330064080899893d300c400149998bc23532344c1c523e904064f489990d120c9c51f8a37004628342828100941b400c50882251ed60a448b582170a131a1c370410180320c9c0e58509141a08941fd801b1ee20a4408081d080370fec2778531003528360198f7520460a44506401b8386006c2014a3f8066141c7ff85310386448c7b591250eed28de0198e6b05223a34506c5310386453a4f4c689133200641938a0d06661c2c386918109d614c44f48e8c941b0c9c1fc8e8d141714c41c9920493331a2400c8327133236042838d8b1b0e14c42758d491ace0fec1128100933300646a48019064e0fe46b380391331280e01a8a3693ff0fe41fb8ee293d30cac277921508de0e2c4d5d21f073d26662778731a32e000c1c7872d169a0e2a392cd750d0a370a380cf591df2358c1118291037e1e92344c3270d1230ec344870d00321c9438085310e6120e601c865a8d3f1a7c3d047318032370c6ab822307f604046ba470180321c02392c5070e0214c46ab866f1b491c06193897d0ca645744f48d47147a35d2344c019064e1b0437384eb0d12140c2988701037e05a411182211dc51c062988d571b8645640d291f48d130c9c27585310d821a243808725037e05a41108e9c8e4b1b0419384eb0e4a1c06193870102fe1cc2392c32709d614c400c8d908d130c9c27585310dce1a24148821704423b62344c6c100320cfc0df8169044239da2bcc327187635ca1f2cd5b147a370a19fcd55147a36ea196c393066104068c1868b064e040200dca7b08de0cfc1c5401989de006c2838505073a20e400c8063135627fa00ec6d322d205ca00dc01d00360c9c7c58039142641d200ec01b064e00747d280390522196c32e86e70a62085c1128eba803b006c00e83271f4e27cc86240198686280c00c41d18dce085a063c2251331006e0e8801b014a0f9400e8343064e031c00c838f065a15e41fe919700723bc47b4872519b515e65008f96865b280473741d180360f9400e8327006e4664344865b0dba1b048a584ef03a20cb41fe9197071e0e2c23d85a308de3fe47f88f69052e15e2196d09f1fea07042988a792075074619380370cb61b747588e831d5a07042988a7903a1006e50583e5003a006c1a1801921223fb4754838f044e0ff4196908c9417006c00e83e514160c9c01b865b0d823fb475491f503824232505cfbf14aa1b7480b90f1038214c453c9058810b0ff4042478180720c9c2779227141519c627785a98e2e1c343a6453b89de044c086846f0b5248ca1f2c01d06860f9400c80c7071e14ec0528781141a28fc1fe82250ce20cbc14886d8947f280473547818f0228047ba47818f0228047e78a3d240e0cc23c0ca011cf914ee00e834307ca00641c7801b064e14ec50690130a62480c3c04a0d84460c9c198870f0d861ba40b491590c87068c001453ba02e43c4198870f0d8628f476a43e58a760f940528a0d064e00dc32d86e70c860a4410c8217044a3a041208e548c8739ac7b38eed044a190a506c327044600dc32d913b0dce45640d284ea87cb14ec052801d064e13c42778a0d180e3dd4789803705222954096914b0dce1a845d08113205a11bc1f2838b07ce0e3c57f4a0d814a007419380370c9e196c88c86e7141a0a4410c8217044239941208ea0941b3bf47c28241157d279e0ec91f8939f14c40db453b8036405400d801d13ce0c9c506822507fa14ec7dd829114aa273a506ce89044600dc89d81c11da1279e19390171daa088401b913b038243c23c7cc3f0bfd19c6776867119b107461938e951ef207447ed4781868600641c78330810b089404246798d8617fa2dac3fd044e14ea0e8c3fd006a29548cb91990d820e3c34485a2803b00740e88679071e16d45218a8e8b6b074433c838f003a0cc43878327244e3dca0e8c01d0036405200ec327000a07442da867922ca00744f387810cf20e3c27783310e1e28fc361878f044217fc0b48187038234a23c7c327244e39ea00ec343064e007452d87819d7a430c83b8a0d0f1d19e61a184ef07160e2400c867908f2018c3c045b5803642e400d8a490b6a0e3c198908f0e1e1b0c8778a3d1da529261a18a5b003917fe110816683a3140c1a18327152629642ff801903a241cc7d08a4f217d07461c78503064e29247c881d1066129261c78503064e292423f8a8b14ea31b453849e7814a13c427789e7071a0ebc54d4aa9848205f461f816694930d0c0318019071e13bc5244a9b9362101c18d83e69527140c00d83271f72422c52790ea952300d432e4a8f864e2a3c19889ef1ed52a3e1939202947f0c9c4e286c3244e3e4c51f8cda95173f2c76f8a47220529d67e28a411ced1e3e0e0878e94b3140c1938a5914aa425c538c6e70a0629c4110899894b329647e24a719cee293c76c4a6b806e070489d4a5b864e13bc61989c494b314c4529c0370cb9282e2ac8719071e2a4c36749c58e321c3c3a6c6cf15360cc2391c40707cd0f5e23f838f1491006e2778a530036141c8be839d07420e2c23783d7138a408c7b88ff107f608943a643d789de006c1ce834307ae45f41d0850714a6) (ReplayFast.packedGroup 6 0x2b1a036c1d900d914ee29d8213003237f45608fde8a7700dc19282131d1e452c350865b0dce30cc3878f73025a3fcc148853a8d0f084c7b9453b8a76085a2d1c531145513660e081b48427084c2d184d900720ff419280031555136626c8eae8b47006426c8f8d0b4600dc56345a389b239bc10983fd044e0c9432d864b2276465c3608687071e02d42d180431ad5136626c8213064a1a7226cc21309b21b5419287590da61b9c32d80370e851d6610984d90daa1d6401b8ac11bd91d6610983250c9639b41fe87588dab0c9434e80191f61136610984d90daa1d0e2b48ac10e8502ce07280b28dab1b54535c241137b07044de46d58dca00647be44d984460c9453542138daa13641098ab19582387a36ac2130032420a26cc4d90426427226cc2130a622b12109cad309b200e412083250cb61b34373817315be0a3c11082910425136656984d915621b545608e1095c339042818e4695632b4c26c86d5148e2b046e74a1b830e17fa36acae120c116b65c2830289b32b4c2d68ae3064a2ac400c8039052207042988a1b245206dc11086d51baa32ec574838f072613646a84ae380324134570c03515bf0c9432d86dd151714c45454ab180322ac4110829124522b7686b850321c10ea61d883a905452b6e21d83b106a12b4e7c18f9515a61b1473d4ad39f8e140c7ea4acb89da0d4491184f1075648da563cac11bdd1b1e3638abe8b5b006486f404b838a00c4025432f8e5a465c2d6921480970e4c08b804b065d2b161928ff32072070409a4ac3864a48ac5554ac189de13b452d4abd93a211f44ea4abb864a465a55cc29304312ade351811295633b2c2818ec493a30e344e8838a94b746741d691f114b52aae38783328e4b0c943924a93865e16b41ec4a8f83b21942545c1c10d6d29d62db8a7185e2322a52dcc8f0719296679480a520e1293679880a5211929261fd83d8946f3cd4052909094633cbc052908a85d30ba40a44a139f1e02947784a0b9d52029472c49f79ede029477649c79ffa029478349bf9cb6029475b499b9cae029474c46e58a621b9233cc6790ca51e067df80a51df91dde7cf80a51de51d6e52685070a0a44023a3ca3104311b960e082910d6e1b948ac472587f231ea384c039226d1c067dc80a51ded1ade01c87768d130c9c4df46019caa029474445e19da2029473045819f76029477c454da0260294787432d865a3d4a2a4d0230a06406219fce75014a394a080c10121d50cb62818f58851f1d1c7714081864e44bc4fb401b806600e46b54019803600cc01c80191aed006e00d83270102284c7f84081864e196c373808100360a3c19682250cba085c29882911ee10cb65098fff0a0e408a147c3270036284c74641858386273a040c3270006020208dc0351ae1020627789c48037006c00c8081030a28dc08d80a514e9046e00c801b0102061451b811b064e3aa411383e4830b046c0408019064e088c0c280a507ca088c2b48d5d052248a438041858236088c00d8019064e0f941118d71052248a46d9411b8102006c00c833f146e00cc0df811b014a3bc479a8e590a0e045c7948f3107260cb4025c6010095046e00c801b01020cfc51b81bf14b63e3c2f0908d065a48240df80330a620e4c1968b310e1209940c28675224a1d6c58f804b036e15242a682b3022e046c1478581239d1786848850321150cfe0408019067e17840528a5914e22a2c0df85798522266a19fc08100360cfc0df8689014a15e40b486c10d7e1c348a9821705220cb477c4579844215e47304689837e1a240b486c10d7e1c348a9821705220cb47dd468984423b442bcc32714150cfe0408019064e0cfc0528d5d149e358a19fc01900360c9c6b88a4f1b65020600c8327067e02042bc86b700660f94344865b044e1b04917817f1d29020619f8019064e15e452480330d12196c360922f02fe0204283903a8af30c9c2778a930af119c684a8503213d15e619f8019064e13bc6b5922713890cfe00c833f064e088c1f2869d138e35d21f2c033037e44ea19fc019064e0cfc1f28033037e196c89d822109d614c477043e5864e0f9441c8d790a0e35b21f2c6c10dce0f9439285071b490f9651e83e50a0e353a19fc32709de2a4c00c833f0ce21b343c081731ad10cfe2bc86c1067d15e6193865b007235e42818578867f0cfc28183e48bc3006c00c8327151e1784019865b09d614c454dd0b70a0e43c2547c32709de2a3c549c03300062712547c01b003219c43608db3147a354a545ce5b0a0e3992538cefd0a0e3bca52dd0910a0e41c251bcd99014a357a377cd53014a3512040c3270d12144c1a184ef000a3e2c7528031022e41d48a5864b038a19d48ae8165140a012c02281771a060e3c0408389005a0f0c23583708d131a2428385051f223aac84c86ef21291a267c590731d4a00c4281864b20ea41e48ae86888ddf089c37746c582e605fc362915d0bfd1bbe01881c5227517866db85071b45100e7e285031f9d040628190f08037006c0808019064e13bc6bf80330bc2141c7418f691fea100c7f845e18202178400d8fe88807070c2988403022e25f4237867307160e3c025401b8bc2040400c8a370a0e072c52d8a7100461bbc11383fb2422006c7c946ef80660c9c3778eac94eb00cc19386ef1e6129c619386b79b3a07042988d4d0d6e))) (q (q (ReplayFast.packedGroup 6 0x4a2653c2010575081e0168273040d328e163822c9857034c0054207859608d41028207005929ce5398c2a937309c44dc4b0f85222c3c35b4c8f8652196a4bfc50d0a01259e4b3897e9913486c1ec4b7d96fa410482383fb1d2d2df66448b7d1d3132261fe83f920b132061548c80990b166c78a4c8184ca1bda63dc2ed040608d263bc4690bad31d62b0840907d531b627b84f507da0fbc22dc45b1329319e22d84ad0545316617782509893487c8f9838c987f0af41164c3b98e60c6c1c64bc5868231cc1f64b5d8046234a564cac906612d360ec90568eab232c4478543119d19460e086de835709040d586510ea9160e16d858296630f0c5a64a93864e196a11bc48f046d1ca61948728868b0c9c1a240498a6201222a7c63b0a9d1e4e2998c588e6714d4399460b8ace182a0c4c53303111d1e2988792837314cc0dc41ef877207ba267c561099d1cc60ec8e088e57076401b82128357197434381ab04251a4615f829a82171cac52d41078e622cc41928a4f20c1041620f82410d22041408581070e8d1a46120841f23321ca434886868e8744945454731864a1d0c7f245af896a16ea197c41d187e1d9a0b4c32f0e6205a429a85ae865f0cbc61d49f384862afa398ce7b065f27cc398832f1d591cc61fc81690a6a1cc22d7c3f90b5d0cbe01c8a9316ba05a429a832e96bb2f1454981690a6a2d725e2cbc521bd196601c8659160d30fe1d08de095272a4c7474ac582160f6a549c325149e3b82504c72d0e1e0fdc549475584821d5432e9155223206a40ba46918d2204240624105883e04141ed473180720c9439847358a16470a0b4c1690a5a282456287251cfd05a65048ac502d23dda2d7c73507421d9a0b4ca09158a39fc1fc8f9b044230fc2d78c1f0d8605a261fcbc514122b147db832f1cfd05a60d3816897df05fc0304ac5958a2fbc296872498772f147d94c2b82a205540604bef958a14cc2d74ac59cf628265628bef064a3bac504852d158a00e4197c3f9064a137c1974c1f8e1e1cb454949e9864a27a24e5c14300f117be29789ca8a9b454c38d82170a9a17ba0c4c03903112fbe01c853314552b165e28ac50a66439a5e2c3d112d12f0610580a0973b12dc3174b358a663d824b4c085148a4272328c1af035a194233fc46f230d02160428643948a43ba042c9690cfe02141928643166a3dcc3ac86e9160d2cd6522902496630c943a14a7184e6094233fcc2b1f0619fc5228fe294af47248c3476787f21d9c1c449ef87f20eb48ce8767871a0e3c2378766931b0a441218a8e92d3291477047678ece4852042c66d01091c2e1fb83328df3143c53846d980122c2233fc2210e15190e11087590ac71b0c37481690c86085a042c0850a1e069419280090df227bc28085630aba1b644c68a5b14ae0a5419285330cfe00e44b48e3c94af375c4ffc5330cfd263676b90fd044a0ff44c646d9867e3f0c3c0822507fa0ccc14986d893df14b437c8a45064a27bc2c046f98a1e29140d280090df214042b1855d14b6295c4ff8b31231a469a598c3251dca2cc47244a5794b6295c73d8c1f1fa9295e1928e7f166a37ea385ca570eb11be6296832513de2e7233fc2930df10a7e1858313053e19fa042cbc50a1e06940048bef178214042ae870b20ba266c04290588e17291474f83f906661c2c8c091a720c930ae5228e9c97df2f1428781a500122fbc280855d1efe39b47c48f85183f1d641128bf38dd20a4c10b4bef8a5a2e725e2c009034a143c2b18501178314b45228e9d0e4a41525ceca451cf21c942c04b71a2de1702522c531158a29120dcc039037129165228f94958709143b749f9800a27e2522cb7115860c945224a3d8d8628f25b8c9f31cf52dbe11182fa96c70eb41a847998a62070401c87988d53088c3544ab7806a04b455b919894eb29d42d84b5f8b120b241164b5d87f22d722d7c3f90b5d2d7629885ae969b135c1e48481070d2c162ae8b04967b14a44c04b3598661d62598d22b0eb12cae8da8b29827e2c7e1c887ae961314d48e14b058b8e163a57fc5c70b612bc628690ec95d3103c2c74839843220e43734ae78cb22e82572c2931f1129c62db85b114e20d42571c2eb0c6d2b1e2c8858904fa2f0255ec53515792b0e4f98f7295572f042c74085852a02123b7ceff04823e1a2a6c6070a9917c629a85670a01153610d85908a3b449428e4213848245020d2c019034a084c7638213003206947438ea71ce60c945274213834a0064109876f1f61084e00c854d034a420400c854d034a084c79580a520fe0fe42f84a4d844a40320d2c1a51d5e06943b78f930ede06941098a4d034a0fe45608ac31c391dbe55581a504261dba0d2cac71cf62b941108ae30eb21ba410b86c302d206943924ae5958e3dca571cac704262b7e77d80a51f792b4e0bf85fe958f27cc770854d93e60a442a687590dd2085c110902092d308944b4454d842627cc2a68221052200e44b4c32512d12b1619289ee93e70c944f94aab8a621c923acc3f91555168e3a885168a77090453042138a76084c00c83250b463db47f5874380720a44343c24123bd168e10985a3006e00e45608dea8b4714ec2d1824104260c9432d86e70e86168c29d83250cb6084c29886870dba0a448d186d5958238222d1c6d50b46084c7f84743a28a3dc236ac0370072) (ReplayFast.packedGroup 6 0x21e6148829317c9003600691648f3301145d947758062059a39fc3a10d011b660228bad08462f8207cc0f90cb51b2e1938657a25a05c22d3cbd109cb2e3c08b8b4487ab0f544ae8c14893b057c0ac83d5093a07644ba8067142d12760af815912de25dc0328a1e87ab05f40c08bfa808b011439f4137991e1b32042c97b234501168f5846f010a057c0ad849d18520ca402285ed184a459409b841517120fe432b83d487b71384272834306e501160428bc9093a30a4237815902ba2d040228c2502d227a4396896507b501160428b4117921274614832909b612048f585a70d96309c8f8835916c22c6c041914b0cea011408b8b888d9702145f88085168214d4189831d038e0d0c0428bc909c20c640af815b062613940ae8b89045a045c4ef8963103e261c1138c350abe1b2c58d801713b21a641bc46cb8632057c18e815d001e00b434c81928d4f277c4c380ad13c5169e0e18c2c8aa32e24271d1870d42452a24ec0850d4e309c05291eb02b2057406d841502cd0236189830b08fe1272042c08d010a1a9c052815902ba036411c8bd118a61e645fb4411844229820b3c3270ee9023604280a502b20c4c185815d01b208e404686e7093a0c9c8f5865a811b085410c828500aa11fc046822117520a545bd408d86320c4c18e830b181a0a545de408582ce0214046423187ee297a0b3c167010a138418c8313082208c45cd83fb044a21e45ed429f96120a7a0b3c085190502361898319046213842088c690d962e42042c1670632057c18e815d010a003c016836b032502164fa84e3010a0c6418e8191011902162708085068613941bc44e3810a0d0c2714167853e02141a1816713121394270808506860dc40ae8159053e059c06d841501b208e428585030abe02141a184e106261394185829b16120154003846f06e6169c4c2917905222f0a0b3c085068600640b384e30a161b62271c4e109b60c640ac830b02ba110412880de82cf02141a184e509c20dc2042c08502ce15440048169053e315c271850f08ee311a271cc57010a15440b3831902b20c2c0ae825101be00244cb834d09c5265e0b48c469313138426d815902ba2e024b2c41501b51546042815902ba036c20a855112c906665c6822117e9059e04284e1082206645c78b7b173e0c4c18c823102b2056c18e8b7f044621e41fb8b8d06b22c341ab8b930336061c50c89db02ce03e464786c092cb015423791eb0e510666042819917a22f7c1fd832906260c2c14d91f100aa21542379230833302140cc82250442301a0ccc313063208c4270841102be056c18e815d10f20fe41fd8c4b18b60d6459389971312259400b81990b19265e0af815b022e17b45a8487982b2056c4f68a3501fa03ec6284085810a313a365c22517a6056c189830b02ba0a6c14889ad156a02ac4f544e3853e11de29a8664853f136c14f408586320564185815d09c630440428bd318821b2c63582510486037c608815f06b22c7418c8159063a0d5c23b834b18c201e40c08b0116ce21e463f86cc8d970574271808518820d6458e8b911822056421f835701be318411c8b010d96454c10a822117f1169e270831902b20c4c0ae80d901b608e42d38415087e3044627899717f208b45f78ae90a0631824c2c15f02ba26124cbc15f02ba003c4c2c9850059264e20f842318d526461208247187126160bb806092f7446c55f4135864a04d23c9c2450f2525be0af815d135225ec00b8a6292db076436f495f842205d24aec18703022faa28ec51d0311256e5a08b33166e0a4455b4559871e15624acc31902b20c4c18e830b16ae2e1c5d48b7916f6076414b812d145d255e8d0818890ab00e401b8b5a8e7f01542a8c31306160a6a0dac53103691346237828500a9127614d805488ef0d640ccc35703310c0623283ea85fb118423383ea85970a5c1498f68829f0bbc06e8146828b03740a440978e7e11da00fc09704ea007c17780cd049d034e268830105fa13242a88c2f0c49007e04b801f1825025e0aa801f02a605444c280d305de051400f815302aa05444c280970fc230aa04bc15302aa00340e58097130d034e0a98155003e055c4ab80d3130e023c04b40d382a6055400f815712ae023c0e5401f803e048a04bc097180206fc5a5401f803e034c06682ef093a13540a440d3801a007c177815502ae053c047802d0f76002c0698149097a450c163c1ff03b9053e00f82ef029e01440a584b3097a0e1a103c7f90015053e006801f05de05540a78157040e00b44ad82f912ba067465d895e81930674426401f803e048c047807705da47a418881dc812f07040e18b38803f0b2c4ac8025003e2f74091809712de032418291e8854b215400540c984ea0a940a78151047208d416380c9033e067442a8857143a25b451940c984ea0544424800b0192093a4b7c9590246025c5ee815123d20c14163896f03c228924b7c95902460b2c04b91e9060a09d4152815112de07840d18a2e92df0b2c4ac8025003e048c04b815104720c140f08a17109a213c516896d801605840648a73175d25665ee815702a225ac4b68959025125b60ab8151001a2f744b5805712b331c4182831112de06740ed896c859705540ab815112b22644165804f025126460ab815102aa25644c88cbb132e0674653899299770b048dd4cb980a2)) (q (ReplayFast.packedGroup 6 0x52a2acc5591acd0b2e16587108e5328447fe901707fa3a22388cff905223dda36cc6dd0d4a044233fc67f0442089c84c467f9dba088c7554209859a08240e446458c8a088450646459d5a088c77145ed837e36422acc03b038615622d3c5a721420a5c7c945a785260a447e945599ee215460df81c11ae914be10791dc8a4333ec69282431a0d007e289801f162e2fa40c08b1284db09b428a85c28a3b07ec04544e5895e03da022c0db01c2119c022417582ea46a406244e18dc6449c5ac44db859e47a2268c4d119d233c41128cb289a313446858227196d1346111822119850036204800c893b14d452d400d87d600345e24499801a31ea22dc00d08b511160068c48881700344ca43db801a31b21eac00d18cd0ea600689b88727003461d431f801a48d218dc00d07510c560068abc86270034565430b801a2742151c00d0e650a8600689b0853f00344ea4235801a102a0cdc00d2471061600691cc82bf0034639415d801a31520adc00d0a410086006802082b3003418f412f801a0c6a086c00d0629041600691f281ef0034151408d801a08d203ec00d09da0d442579223133a0a8a02ac3990711011613a80f6801b01f40cd8105001a057c0ad8313061617b40228c8d17c231745a983270062452c3508ba30542015414b867e808b00340ad815f0bda0434046810509c2011426d819b08921e640ac815b02ba169c3f1881b017620da046c08d033600340ad815f0bda04345a280310cb6066c03e91ff021b1e6404684230072059a046c00d02b6057c2f68b370066066c5e883270aa201f6082807d03362f4436c8327001a056c0af85ed025e14d4046871117a501f6006815b02be17b4097810503361e64086808d030a31ac62e841f053e1b7439f800d02b6057c2f68b5302b201f40e9849918f90616082810d011a1e64006815b02be17b40978159030a264c8eb8680830b066c046800d02b6057c2f6812f0f32313c2108c4f001a056c0af85ed168a0a7c39486dd08de0154142818518a50736007800a821b00340ad815f0bda04bc0cd879902b20e4c096810d07aa0734272881a839b00340ad815f0bda04bc08681cd07ab1e642118166821b00340ad815f0bda04bc082819b18ba0c9c08643938f3200340ad815f0bda04bc29a810503362d945b983270846000c34083a1063a0d245b3431d8a6a11fc1c6410d96a62dcc5d18117021904be01c812e8633159c1f341cd83362f442d3810d16c9066e0068357001a0d6418c831d03360734189830b05360154022810504a6138426d83d5072611fc22241cd86260c2c14d81cd00a90e4e1ed849c839b11bc006830b020a47c40ad815f0bda011418c825306b21e6418e81e116d607340ec8991117225e41c9808316490f6e1ed879887ab0f545908b1502fe2c6224ec79902b2057432243db87b602fc05e898e87b71e640ac815d133e02e4510429f8cb6323c1938c4e839b0c2c18982a10f320c640ad831d02ba2cfc5c38b1917061474072898a820b0c2c189829b00aa47ac237800d020a13b428284e10632141c2ee84f1008a093c2db8415039a1ca463241e38f9a05b43e34105820a073602283190616093c18e81e3039a077414f41cd839a315a0f1c56509b60c2c28784350b76023431a41cd864e00340ad815f0bda47f418e830b03c60114189829b011a2dac5a78bdb021a045c4ac41058f3207341938bdb18ca306c0828c30853f057c0ac8076839b07348f88c56839b0c741898799001a056c0af85ed0ab22dac1ed8313001a056c0af85ed063a0734185829b00aa0df42ac81dd0632315c1ac850f053e06441ab84d1170614bc5ad849d16211566189830b053601542378319063a0e4c1948b468a5f0c7418581dd022e2e0c5ab849d161913460ad882b103e0674411405d800a0f841a0400d988e01742ac8039001a04be0198b36801b003409791f110a906660ec914d14f104363cc91990d46043202ec79906260c7402e803b03320f6e5ed812d039a13420ccc05d03321e6418c8313063a0c2c2978b5b23e22f5c019847b17a211bc1ed8b948a5f06640af8159063a0c2c23d852f241a2d9a297c52f23e22daa297c7990a5e107c62b452f833214d41c5846f00ba00c439444d192ae1e42086c12d021a1344297495782be05640ad8957139200f44b8495782be05640ad80430082258243cc32500051e460af815902b628a44e0803f12d5180e0df8b23245d01760af815b06260c745a781c900b915463018be48a5f04b45cc451d97860a5c61143db883e1ca21c9c04512b62cb20ccc31306160a741c9851d00aa47ac0af815b10f2066459b8bcf17ca0174192853322a106660af815b07b62d0c626805d0a6606ec0cc8b0e87b701542378799064a14bc5aa800d07b6317c55b91f116ed14be3cc805502be056c29781bb00ba15443738ab904822cfa2a8d1eb23a514be192805523d6255a28ec31306160a7402a91eb02be056c6128c3d16822f2402e81bb0a390e4e189830b053a01548f5846f0726309461e8bc9064a0a5c2a8439390f214bc5e7803b06260c740e6839317b114be43c805508de1e44626852f0376062436e8b8d0d4a461a3c8c87900aa11bc192803b23d60c4c18e81cd0726138c5cb43938726070c544452f8f3201548f5815902ba310c626852f03861e4451380b91345) (ReplayFast.packedGroup 6 0x9f43f88007061e0c5c1c781f50af6200c02181c90fd6016c0b081290f2235220fac7bb061e0c5c40881f506f707243f541f5871e001c0dd81610082151c02d8d8683e708dc04785c90ba2174c140827d04ee096c18783170f3a21dc43a887f0f820eec0fa81c710de0ac40f9837b10fa010422b857b1116151c6c88d9d0486371222bc875110204a422b80ad09162074597876086f713e41e480f706f60de419b83511102057c25c84b708ae2214423888d0906164a0fac2810f3a21fc11b827d10ea09dc43b808f0ba2174c27c830f062e0c1c3d9887d079203dc1bc83510ab6072424884b9110e21bc8f288470c8207d4158858310e51ece003830f062e0e3c3ed479d8f3a08dc04785d10ba6001c13e8277061e0c5c18380170f9a1f2c3d987c30fb7072402d47c38fa21f3427c830f062e0c1c1e480f706f20d442ad81c9092212e43ed87c323ca1ef432081f905621f1c2c1c06b0b051ece3e581c70f86058429f821105361f3a3cec237029f023c2e485d10ba60a0413e827704b60c3c0a7857b0f6621dc43a88810f3a02b465b47b38e3a1ecc3ce87e311e202b465e817f19651ece38e88d30f9623643d988db077607dc6808cb508ae091405580e9104a1a6c094866715b1053e27f84f309fa164440f8409029e20be1e48388903f13f454f840e8f3b1f8c121879d19e51f8e673822119691ece46988750a42090c0bf8cf28f3b08841218cc48e8b05fc65a471d99d233dc0bf8d068dff03ec778461390e6058444742378ba613f411b83cb01ee184c376c4b307191bae12082431ccd184e047823707960c1c18b80eb0141161e2588444892308ac07b43c5895a0e321dec877017a220a1cbc39711ea02e442f4397817602f4429430382fa32ba16cc0ad015220ca11bc4fd071108ae25c80eb83ba01fa047c5c90ba2174c2b48009000e0a0413e82770506096c1878317002a00b41e780f7092e03ac2bd822b046e0dc41958337081225bc06e82d90606023c4a18811111602f4229818b01d205b434a88cf0d5e4794037806310d60b6c09f408f800e00b41878317056a0ef404787fd0ffe12441db8043078a184c1cb871d0f390f162a085470ab607244d340438076071c09487eb00861f821dec30f062e24ac4928491076e0ef4309879d0e3a0e5c01d81c70252228c0218834877b0c3c18b85410a8e156c0e48a98811f055400a825b061e0c5c05e8453031603a438283bd0922125443e882f02da04a445f808f23c90ef631e87450ab60ef449083b9124d0ef61db83bd125d0c0e3fa88ed11fa23d4477815509220edc31e82b508a61bfc90986130a82151c2ad81c915090b6627e920e80e701cc8f24237800e00b41e780f70fc60d64207422b800e00b41e780f7002a13e412d88d30fe221d4472822b06e208dc45a816d05b20d4446e84bb0496239a16cc8e509fe13f425684b70bf6237c47385e320d508de18b830703b908ae31e87f102aa234c24b801500120cdc1ac840911ae25bc24880dd11ba02f422980e90e0a062c3a2816d076e0ef445a88d9078a23820c5cf1b1e4e107478e414f81ee0dc43f1840e81d7174c1418007050200b41e780f70b9217442b484f304fa09dc12d830f062e21540a78341046e023c8f2818b05b203ac11588d3116a1ecc43a882502da013c8178893034206748ab422b800e00b400a83030fea08ac43b430386060ffc0568ec104863a921ffc7e902da1fba181cfdd1d2e088481742d9800e04548c740eb8ad203ac114d1e9104903ae003802d002a0ffc43b87e910e620740aa8457015a0b6402780eb10de1a5c63182b103d21bac1818229170a090c5d243ff84561fd43f087ef02da013c3f581611d020fe47f0422b82aa115c05680eb0d2e318c375822b0562161c2d6816d1d2a087c740422b845605842c381eb07fe16b644b804f104d161e447804f10450ffe0b682d90b59062e01d8007005a005447888db1102200c49188c502aa07ac0b682d907fe20cc027889f02c20ac45f6818a87ff0acc054849302422e148d883fe846f17441418007050200b41e785d309e609dc13e85c9029e0d041b884fd062e46742c3414f8012001c01683cf01ee215400a856904b60c3c18b814f0b0e071c09486ed06560d644b8896f01ba08dc49988f111b6227c4018833017a02a40b08e54846f002406e8975046e209c40f8825106a05843c880bd1ca925d63f887eb100a1e440b08e93142a3a22376c4fd09f2296c1b8414f800e00b41e780f70ad2096c01d805300a2023c8f2814f0012215400a832b06b225c44b780dd0dda231447888db100624cc419816d015225d2376c00901ba1bb44118827104a20d43f0816d0f2225d605e8e568ddb123c11b87f10fd61e440b086ec92e322043f48237103925be25c80d9088d25ae14584ab05220a4c4b2c13b163e188a4b1c64103f21bda4b0c4a5095625124aec56f04d217024adc2e5181125661488fc092af13fc004846308ba0faa45cc00901b6303c070485589fe00241f584ad07d91f8e27f800909f210c41a884af07dd1b2e0be86ca8f33005400b88750a5206523c8c0af015a1f8239fc4ff09e6008c13d8b5e8e670024003890f01fa0a920a7c3c9029e0dc2388c00901ba24dc499880311e202f4642430b840a06420a7c3c901ee13f427c83ab0616057c1a8414b829e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d63fa88d3072e12420f1c053031f11a4090c3c301ed03ae12291da80a7014c090848503e600f413e8277050611a407b80d9062e0c1c0ee80eb0fe222d40b68f23017202f442884b911b903ae0758fe51fe6090478840eb81d605fc33f40eb81d6419a029c03d04fa09dc469805320ce3f94075c2232071014e14182770fea23bc13e812101d612140f9803d000e0a0412d830f062e0c1c0c7802d08d231dc07b81e303ba22dc029817f0e620c5c18381dd09fe13e4115807f097e16ea0f1c31723b9063e13b827d11a603ac25341218a4604820c6c3bd15f23352090c1e3050609dc13e8281007a07cc075818d0a26096c1878317060e0774190837900a605b446581f9077204840c786d10ed6154c30e81c90ea904860b688b50392184a029c8d311f222dc0fc81ef0ee21dcc356864d031e058444b81c700a600ec2d688ed056602a42498120831b144c07581f304ee096c18b830703ea23bc29188f903f20634368876b03de077445b41f583c612142ea80f70b9a03ac0f9803d001209dc1418317060e07d41b5836106f625bc209885486f7077407b84ff00120dec258891104950dee27e838c849710345be880312762314125893281b3002406c84b901b907d600480a119ee07d4665814301b1078e24285d501ee173407581f3007a001c140827d04ee0a0c01681e319ee08dc469837b03ea47944e58cca83c712142ea80f709fa078c3768078877b07d41238d0c83c707cc13b91e503c609dc0f991e506f20a0c1408007005a03ac01e827d077a234c45b8069195632741118ca0877b13441bd437991de05b4460432187fe1fd2075c48503e60a0413b828308d203dc07583790fea1ffc3dd83bd23ca0ffc19043bd862e0c1c0ee807a8643479419080691c250de6242846901ee03ac1e2801503e600f400484f904ee0a0c00b87cd06f2173424b84b9045603643de91e501720ef41904497802e1f3427f800909f20d4406e87d5017a010c2ce87df096212fc1f78079031647940b6832086f3175c1bc844188760d42075c317090a0054050830701d613f437643c5802a12140f9827d04ee0a0c18b87f10f321f2c050846901ee1fc44698009062e0c1c11580dd11ba02f40ee88b5077b05b4791422b862e0c1c115437b8f96236445a807b02da01a464f43218fde005c3e3429da0be061c7f2423799ee33fc1118ce683e700f4003828104fa09dc141887506f60a740f984d70882061426841f3850207cc14e803d08d20a0c3f4827d10ea09dc43b800909fa03dc19080dd11060ef4021859d046e2232190c7e910ee002425c80d9108e02e47998f230486010a0f9c46904fa0a0443a803d04ee0a0c1e181f2853b0dec13e828110ea0a0c01e800704ee173c14e81f3078e125a14ec5cf04fa0a0443a827710ee00f4187830709360f3c07b83c50c5212c425f8619053a2214423888b064221ea1e2c5cf09360f3c07b827709fe13f427c83c50b75129e01e84d089370a041bd827d10ea00f40038283092f00b42684491999233341118cd286f70dec245c3c3090b13f4417444189ae1fa443b8009060e037444183bd0086167431b888c86f711a413e828110ea0a0c3f4827710ee00f427f800909f203dc0f9837b08820d4406e8883077a010c2ce888d09620fbc0c5824308af3cac20e8f2c888311a41bd8281050609dc07b87e910ee002425c80d9108e02e47af8f3304863c8a1bdc28304ee0a0401e827d10ea11a40f980f7002a17341bd843b06f10dee07b84ff09fa13e42dd823789620e320f9c0f709fe13e408285af0fd221dc00480f7020a12f425a888d01b20e5c441808f8b3a010e79b8f1504463d8a01ec4ff001213f4140827705060c3c18385d30b9200f4021861f011e21dc3f483c301ee12bc25e84b5110a0fbc06c8847072e220c2ce8f371ea225ac1e9887b11020a742bd85fa811f00f404785c90ba2174c13b8283062e0f0c0f941f5848a090468041f3801203dc25e84b501b207cc3fa87e5100a02fc0a741f381ee12d425e8397029e060c00b87cd06f20ec40504183830633420a7c14f0a42060e664817f1995053e0c1814f1e0606ee0c38f1e829f05f40dd4043807a023c2e485d10ba60a0413b8283060e010c0a780f7020a205447f8379097a21b418b83070762077405088d10fbe05b40328017193d053e1e1803c8087321c446403d8b92174c27f84f3050209f4183803d092e03dc021887f094e128424d888d1106221431985f30b220f742208353081d010e2e9803d092e03dc26484c7098617242b4827d04ee096c183804311a62364253849b11ce237c31984850be6177c46a88e505a60abc30787a10e060f3c0fb87ca8087174404782770502172401e85d3092e03dc183825b050609f42b4804303e60f3c0a741f3802e060c0f984a709360f3c3e687df0fb2084424287ce83e70f3c3e841bb8302090c80e41838a7e05f40c390348087132426384c3092e002400387f50fe21fa43ff84a7093620544038633090a17cc2ef82071022084416982a90e3a183c29f87a103061c0a01ec283061e0c5c0f9837b050607cc11b80430ffa09f404785d10ba613fc279803d237a164201ec281050607cc3f4827d0fe205840dd82370f76001c187857b1006015c01e41299d020604745403d82521f843c8803d1a91010e14182810fd2) (ReplayFast.packedGroup 6 0xa4470f40279206236443f88c103d6320200fc82f0bee13e48ec878f007a13fc2dd85950bbe093c05b8027003e05444b0802b01a618ec17187610f5a1e8c35a813f00c6077c3108783059e02340f3811d0a7e240c640887e823b22ec640887281a724744738843111a0b5415482cf04ca034c10484990191034e4988151129e258c357813f00c601ac0ef88d08057007c41784f923b200f42ef802b123a210c167808d040a07fc064c8b301170674468402b92c213e427f85bb007a093c05b859505c61d843d686b5027e018c17c84db0c41007e27c91d9105e1e3c01e84ff0b76165400480070bbe0a9442f886d1032214416b84a3059e188c04687a3003e211c10281ff0192212200fc1e70c760b5c6408157003e034c3de820f10cd009e00484f909fe16ec8ec803d049e036c05b882f0bee165400385df023a20cc251802b004e16542ef82e30ec203ec3d689030d6a14fc09f88bb00c6077a015c5df0b2a02dc41984a30012036c27c91d9000e20c4013c2a505ae188c3d5866710b21e5c0158015004e211c3de8079077607dc0ef808b00d2213208ec82f09f213fc2dd91d9007a093c00480db08da25144368931023a113c49d857b092e19243cb411d8bee247407d82d50bbe0ab427c84ff0b76476401e824f016e2514252813b0d621bcc14c91b10d5e1ee40a982390eaa24a424983b7023a047c37e803308222efa419c85f121603ec418482f89f2476401e84ff0b76002427e85fd0bf60b9412780db08da1d54417483192c20b8c4b2482f89f2476427e84ff0eba17ea399c733020603ec431481f896e2b8a3d9c06709510c0e72b83031ca91d161728250867b0bdc03f415582aa128405d833c82531d143d98128903b04ac20a8397017e1fd2310c843104614fc41844ab89562ca43104815895a03da1b8c46906e12046210824711e9168679d85a1199d1ff6236848901c212cc07b42498492116463780e68aef15dc10b46d195ae1b423f5cd3b0386381a3f1c291044615dc8ac47e18756063a3efc47314ae469a36cc189052e1b623edca7723e91f6613d8b74846b0a2411a83408f9707fc17681dc89b300dc26c43d788f614d41eb47c380f227f403d47b382fa061c74d479d9cba1e7473343fd87fa399479f83f91e9d0ff63d98e5f07fa3cea3e0cf131e0a089472a47b387f60fdc72d46278b3a189a3cec41d1cbd1e6611082271e691e3e16488648f07239c46c8851116a14fe16f853e8b0f161c07b40a9815202ac46d4745997a1d1465945b98c7616e2141c46d0506176a3bec773053a33f23b9c17d02fe348a3b8d1051db60fec876476d9a2233041fe8d2c8c4f0b74313476b8c760b5c3c18c808ec30b8c311475d871211f40c7475588fa0562221c4d709ba110a398c39901ed142629a917d23260f0c284471d895e12cc03f46eb865225f2368c32709d501561d280548d5b10c407b42b7856e0ea2349c4ef09f6163a335c4ed09ee163a220c50f088119361e183cf00f119061d383888c67464c1ce862589de0e22061c64f0d1e030a062c12d0b3e0314349877c8c33091c0ba41e386a20d4c0f146138966305a2eec031064e138a2ecc0050baf143c21a83ef0bab0fac1a89223095e0c7a29bc2a9042214dc37982988ba72df40be87288ba3098405e80e682bb0b9c0ae43a9857a0ea22e7c4af0b9b0f0407b45cb88d217622e4c50b15fd142629a8235066e11f41c540b3842a142405944cd899a1d745d041cf806a04b420f81ce8b5f090c58045ad8eda2812126c03d049a16da024c083009116860be8ac88b2710dc03e458388b60fb203ec4f100fa0fba2acc351244604122a9c47f07d9154619480312331151e09783ea85670bdc15943d589460f52140c4a305010bfe17f82d5094a02ec34a86af027508361068273011914fe255806b1655149e13f819089530b6c254813e83c30c1418881e08a430e9407b40eb8dd603ac72b451d8a0e158457b44c9844208947ba44c782fa130e121878e894f39cc77a8f6d1f5e3e343628f7c89370f9c1f484f115d9022689480890495104e1068412892f15ec2ee44918f5a189222ac5cb01ed104e293855a87630ec41b943ff85aa04f21d8c3b10cd50f8e1d6838687ab165c31143c58af61762057c0af134202ac53d40af815e02a44d243bf8aa215621dec06503da022a1bdc45512b90de60a883bb00ce12a419e4321850611b407a431b819a0ace25f814885031674311424b877e147211bc2372012070c6c14237838206fc6d5422b87c607d605d80e883e7101407b41e3a3260f5490b40a1821a0e2a047c32714de2d62039d21f086e0eac18f83e880a716845d0403d84fa09dc141800909fe00f40f9805303c6135c26a84af097a12ec25a80d907de07d411584ff09f216ec03983970fca02fc402407380e6028400b87f1102a023c40240a18fbe1f5404787ca80e7005418b807301420c6c11b817d02da3c54468859d118d08de0c58f031e323c9411188dc8457005427f84f90b760c5c3fa88f5072e005c3e680a10636062c0be8f1083eb078c26a803d04ee014c25d84ff09f212d42dd85d7001212bc1f7828301b212f40f98007050209f40fa802d06d601cc206822b0fea23dc47a88f1072e0f4c7a6422b89fe13e42dd824b02da0c8445a88d1118e0e5c04741f583ea063411b89671995)) (q (ReplayFast.packedGroup 6 0x177c47f88f5103a13fc638882701fa23dc2fb81ef11fa421c24a841f0832153c84983b505fa0082069c4ff09fa17f44748f9901f6136c413402b803e010c81e811d09fe002427e85df04aa02dc45c80db04ea1d1412885fd05a2034c0fc80fb117202dc81e896100561d843d686b5027e076426d882281a7002412a80db04ea094418282d10e8a02dc4b0883102762474358822d0de6239c15482988087047400f80090086034c0a981e5050a002427f83eb12c2177c12a811f11fe23c447a881d0ec21eb435a81fb23c6085420f83d311ee07bc5479050842b2a3c82d41fb801213fc1f590f900720a1410c8c8f0dcd054e0048043023a007c00384f3047203840a980b9017e090440281fb020e04b48248e1506820f2423580f708fa0ebc26041fb803e002411c80e10edd054e00484ff07d6054c3b7821503ef00e43b240d3801213fc02183eb023a007c2ef80d304720b6c070815306521dbc0fb8f2703f60a4401c81d3223a08562988f5a83ef02fc148890a83df11ac14140d389fe002402183eb003e034c19489590f6d034e069815d803e3f5a069c2911071010e08e896109fe002427e85df008605742fe81ef01c223fc47a87610f5a1ebc3d186b511d225ac40e87d911a60aa4171863b02a20a448f1806316ea096c13f91e50e06075c06941ef89fa13fc0ae860508de17f402183f1023a007c00485df04aa02dc45c80db04ea119c12883c505a20c1418481ef03ee07ee14881f9923a22ec0ec84aa83ef3f9c14890630392070444c41ef92c20544418813b128a234448e89510d661abc31f845123aa1ce421383d90e5a1ba410a82a904d21bdc2e081d504463f9a0aec01f001205740f2c1f701c105761428043023a258400f85df04aa23fc3b087ad0d6a047c0ae91e3151e3e1a0aec043003e095408e88f5103a1f64469815d1fce0884751415d803e00e412a87b50d0d047e4b0825511fe1d843d686b505c63c9c09f806303b2057445b4043823a054400f800904720b6c07081ef128a02fc793823b03f2079445981fb0086047c47341fb9e2a07040de8bb90bbe15a40fd895305722f5430641e59e4e0afc348830706120b9c0e388d102da07644468de903ca06420fdcf1505860a6c7ad830903822a9a0fcc4ff09fa17f448e821103f2239a0f7c3f112c213fc27e85df0ec21ea48ea81fb1e4e3c5441881ef047625ac2fe890b0c0e1f8c7b1857b122e11442e041fb817202fc12088051fce1f6407588dc83df25843b087ad0d6a0b6c7938f15027e018c0ec811f02ba03ac45a415d85ce078414d411f857a0a6c183822c823b007c2ef885f10da047442e811f04aa214c16e859d05021ea438281fb03de05743f2839708a609842e880e91e4e3c540be8221108e214413c8c3e82bb007c436811d10ba047c0fd81ef10be177c12a885305ba0a043d7859d0c761f6442882f904aa214c12e8bb71e4e3c5410f870303aa06f40bc884d1092211c13f815c85f3217c12a88530b3a09047f380eb844203aa0f7c85f04aa214c2ce80091e6e0e5c3f2846705ae421c20f86fb03dd0b5e27c9223059f0d4410ec3ab01ed07ee42f85df10da007c08f825510a60b7414087af0b3a047442e863b09fe002400384fd0bfa0a9410e83970fca1f6442882a904ba084461b903d1fee1c0c0f381bd02f2212442382090a4e009443381fb0f790a0e27c922309ca0d4210ec009000e0a9412a88531e6e084442881f98b0a008a08fc11d10ba21b431d885f0946007c27f8009000e13f42ef80b71172038406d884d047209d423382e10e8a17f430282a5078a11bc434859708a20f543d487af23aa1ce421390a507b21cb4374821504d20aa42e08c0b04461c0c0ea8fe6823b21b442f801f09fe002427e83f107d6047c08e860510c60f4c0f7825503ef2a743a241ef90be002407088530b3a424c0a9d05b04823d4208fc86d10be007c27f800909fa17f4435811f007a1d1407088530b3a054c2b48571139a21420a9c3f109fe13cc0a98c3f0b21047e43583f110be13fc00484f30b1221a42b58597023e054c4ad80e082a742a483682551ec60904429411f8012036c3f28255072e3d8a08ec00909fe0fc41f5885f089e21b400f80070bbe17dc15282d7023a21a42cb83d50f524754382837b10a2047c06d87e504aa0e5c265826f1ea20fec073411f87e21cfa08ec86d0012001c2fb82a510be007c01e811f0b3a0474429411f8f1e214400480070bee0a9427f83f107d6217c00f811f01c2214c1088f3721260e5c20f87e5210e0a0c1b08320823f002400385f7054a00f400f811d84aa094445c8305061221340e4819d1091009e1d381de803f007c27c91d9105e13fc27e802705861814257818e804f13e48ec84fd004e1d741c54027803e13e427f85bb09fa0df48dd8604803f13f41c684f923b220bc3c784ff0b76165400480070bbe17dc00f82d106120bb403f8027054a217c436885910a2213425186230f561da408e884703d61dac5b481d91831047601e81930a2614940f78866804f00f401385290325009e4b081510f1e009c48e893111ce223446881eb00d62db464086af07fe03ec015c4db1085009e0a8863b0ec21eb43d186b5004e034c035802b1c12384c70f88d510f6087c0bc821d0ded034e45a8873023a07e40f888cb0412223a015c06b07fe) (ReplayFast.packedGroup 6 0x10e01580991282007c02185f301e6242c4a182af0c7a047c12a88f510be0b540a88f371e0a3c64795823d1de203ec41a80fd01ea1abc37b81e7037a2c0c45140fd80c6076446382f52262076c100892b00ce1f5207ac03904aa23d442f84a90d0103ce12a80f281d702e4075404384aa23d4485885f127a010c08c80f48133095447a804f0056242c42f801f01fa02642f9893d008604660848ac2813316f412a88f5121613fc2798943023223742c582110ada026208cc94310be095447a80b9100a16f448584ff09e61f6465189330b1220d42b580fb15863e5a07ec04f0056242c42f801f01ea17cc08c80fd19461bfc41a40fd928616f427f84f301fa237208cc25511ea242c42f821111ba328c41a80fb010d03d612a88f51216217c49e80430212021e77782431dfd013e42f802b12160b540a884ff000e13cc27c8307062e0c3c12d803d128203d4402808711ba09c413c88f5072e16dc441811d02320ab415582af106a228c4a181c7009e0824016852b029d04760f581dd118d046622c863f0e0605343c58015029e144c01185690b89021e07a8805007a250431f8317060e217c015890b05aa0aa408c825504e6165444181dd118e07ac04385130a2a156c49f4119843603d4402803d128200ac485801f09fe13cc27c88f5072e16dc10880430be6250c07ec58b230903d601e89410056242c00f84ff09e613e413a827b11ea16dc46e8211008617cc4a1858b0ada3cd404cd03b048e42a2021c90b10be24f40848f991de2091c7bc402b803e17d44a1802b01ea02641cb880501fa00f413d804281fb00ac00f85f5128603d404c8397100a15a44e688dd0ae22dd449940f590be007c17585f9127a025c24f85f51286121c2ef80f5128200f412788f505b630fc46e82b504ba009207ac02b10be007c17585f9127a025c24f85f51286121c2ef80f511ea0e5c16d8263100a03f401282a7056a08b446e40258c7a054430787950f421abc381813d03ce018c0eb802481fb18f40a8827b04fe237444182b50c1e1e543d086af0e0604f40f581f100c6231c0fe88a281eb17d44a1863d05d6054412a844b049e09cc2ca83a903ba096c13a888311ba231c40282b505be07ac8b784ca81e70e5c075c4891009026612a844b0b4a0ea4021c9410ada2372015c85f003e0bac2fc893d012e17d44a18043005623d204bc0fd05360b0441a402b85b6127c24385df0055010e2fa894309fe13cc12a844b0b4a0ea44a088dd0b1615b47ae402b8276025c3584025811a0784463401f89fe002427e801f0056010c01289450132095447a8243048a16644a0803d01d623743c785fd0bf60a144e6846f0afe0fac78e8a3b042d03ae12a88f5048a090c0754099823a00944a282e30086258400f80090bbe02dc07080db04ea1d1404c890a819323442cb88cc80af24742cb8916804b010c015811d12c2007c012825503ca057406480f50b3a046402b856901e617dc2bd88f711e2113c1e9848302a61cbc20080ad09121fd20a9c5df0e7a11d2079c25503ca057407a859d0232086c02b8569007a13fc27985df0b2223f423280f318e220743fa8827032e1a7c26941198b3a07940ae803d187e234a07ac25503ca057401e84ff001213f447f8243048a03ac47389cd0f1e15fc2fd83eb023e062a075c0eb1e050326015801f004a09540f2815d008613fc27e85fd0f1e032447f891d0422239a064c02b003e009412a81e502ba13f427f8605023e17f43c7811d0012167402b857b07d61224045c25511e2234c40e87f5015a1e7202bc03d0b950096021802b023a258400f84ff001213f42ef80b71172038406d82750e8a09442fe82d1060a0c240e48057011600943c7809911a900960458151013222ec44c81e9056204642dc87ad04ca1ad443d91b9032200943e74099852204ec35a84908117032448e405783de015c2cb808b1239015e48b819d11990116022822104463b2a022ca4d1d0d010e00f811d02a22584015804301ea054c45c800901b6038411c82750e8a0944182830903aa13f427f8605083a07240f7800901b613fc00380571fe242340df83eb05fa00840228d9c80af002406d84ff000e07040e18fed1afe0fac17e8021008b015c04c804483df22cc2cb88ac83ab13f427f85fd083a0c9c00485df08da1e3c1e283eb211a07247f69033038214c44598899111e224c0ea876b0cd1054e20e842300121bec79640f5808600ac08e801f09f203d412a815306a207943f0815c83cb165c2cd88fe82bb25442ce88fa82a709547958153103a23fc2cb848911f503d600f84ff001213f40ae40438056047400f84ff001213f402180f502bb038406d82750e8a18140f7908281eb251427f84fd04aa23d42cc81531282047c01e8469130217ec1e283610f1e24cc07a88dd100a02e40568e6282a73cac1239030823f11a41414043823a2514015801f0012047c02188b901c2036c46382750e8a09444858305061206740e488a28087251412a88f50b32250401e80430172002437d8f2d1e6214c4047411f81a6095447a859908d22502069c00908d6036a021c0f3100900ae08e801f0012010c01580e11e6e0e5c06980bf100a11ac16b908702ba00e40968e2309fa1a041d0838d071201e423e83cb01ed034e021801f1f32007c08e8043005600240708f3701a6))) (q (q (ReplayFast.packedGroup 6 0xa448fd418388d203ca0bdd0a51e66423c4089038828f007c077814709f212720aec4ff09e6008c11686150b1103f608e80a90fe103be00f84fd097a1bb204dc09b061e0c1c245801f177603f407b80ef0291054e4018881002e1f4a0a8cee72146053e1109026827b047c3f48889015a15bc773411f96fa1ca42e9817f09a20dbc33f411988c621d446d85d30e522df40bf877106de1db204dc11904e20c3c01e848b003e13fc2798bbb0136163c18f80fd89fe13f425984bf0c09026e00f830f1776046427f84fd0c3a03f4159809b06ed04763c882d9100504661878307003e13fc27e8119096612fc5d54119860e007c004814481fb0c3c18384ff09fa45ea065c77d01963f940c0901a8107345c6d680831c6903d60e08dc081e703cc0ae894081e707944a2859911e903ae17982c681a709bc12440cb99de1dcc67e409b89fe13e4126409984060772045c2d30a6d01de03b884d00d21ef203bc06b00ce1f1a030cf2703b237a202dc077078e01fa00fc48b003d01060c5804120a2107c82d40418842108c82540258486091c22b401f804a007c27e846b0b0d009600f84f900b600941ae8558804b026400f804100b601842898025009e002407085df0136022c2f985f9096203dc226846306ce0dbc06987f511f623c447e88e904de0abc246856b0195034e27f84f30b12062c069818d01d603cc49b87111272166c0be856d04623d02079c0d306460fdc1218f4081d73cd41218f6281170094020804f003e016c030800901c2026c0c580990a2613f4222838d0716118c1b3836f22620e3c04580d3031a03cc1e98807128e2324130859b02da3cdc0758f1481e724dc38888030b36098c0be8f3701d7092419a8f408117062c42988f711e2022c1e9821b0b423c2a069cf5104863cb204cc01f09fa11a42c3409783ba077c100807880c313fc27c862908aa16da02dc01f00b60184314809588d203da030c03d1301016e0128041009e002407084ff09f216dc02d8061032a21dc42388890fd20b6c228859b04c6335479b8f271e2a025434a877f01ce17041108569004621d204ac4a50d5e1cdc09f8429006e0764365406189f213fc02085b7004a013c03084f909fe01042db800901c2009402780971eae3cdc02d8099002a007c04d80d31ea23d1c20b841b012a21dc42388890fd208ec07581f4812b106c20b80150052025411d80f310d21f940748c630f1217042b4822301ea2142079c23b0836105c0798519101a1f743b181f50e2e1a5436786af0f6503ce11d823f01d607d43dd80f30d6647542e0856904461fc407ac279174e064a079c13f2372019c3f791310ffd03ae11d823f0d2a318c3578789027e04ec2e081d90522088c0b89169042d025642987f511f60254137822a812f005402d84f909fe01042db8025009e0024070801f0136034c04b845681a713e41af85588137002457589570041026600a84f909fe16dc012804f0012038400f8f151e0a025e12188530fea23ec43b84a508a609bc0fa86950d5e00a404ac8530f9a46e445b82f5226207fc03c81da80b713e427f80410b6e0094027800901c2001c0bb805b005a018404a8f151e0a3c3412188fb0a2a23e4107855a812b0024070804f00b6005427c84ff0b6e05fc0bd8f571e5e090c42987f511f6114c0fa8c630f1217142b4822316b90186004804101c2009400f84f900c2156407b818b09622baa030c35f12ae062a02dc183012a016a027c81d072e1f92020c025003e00240208317007a09cc138827501b6095431480f712ae13fc279804f06ce118c1b7858f00c20ff446d88810f821e64181406181321ca45be876d02fa211c05d87e8809f13fc27991dd009e01841b484630b1e025c04c8b7d0ee205fc394409990ba02ec401409789e613fc2c783fd11b624dc49a87c10a2a19fa030c77d00c102560be81ba8127213405d87ee80c3016c04980bb10d201844334093901a202c030c5152035016e0c18f0303023c32027c8470fd202ec7888875111213fc27984630b1e22043cc856f1cc9010600f82f10012093c12880db0c5200ae23580f6804b007c004802b01c2036c178827504a218a401280d301ed009600f80090056038406d8275004a0bc412885a50132231c0208191110601842ad804f0c9a016a030c3cd09cd010646380610082220c049805b0aaa139a02dc05b03b20a7202dc05b0302061c6fe4093812a01da046c1d920bd016e702817d1c1d010618888c710be001c106820b040a24fc3ea807711460f24032892500b615140208d4080c3231c27c92230472217c046817704161f5403b8065193e0184652408d809e1554610404f9106250427984f9127e14ac28a8d22804b026446380250126010e70f81d92071009642f801f001200ac07082f101b609d41288099118e0b7c2d289410bbe010c48585f50bf20adc4a1893d11ba121c15a856d093e025c1348024808700541da89410c7e217c0a882d505220a1c0ce88a3058a23741348043011a079c04d865f0faa199c1de404391ba250427f84f3059a250c2c5856d099239f2015c85f003e13fc27c804f008618ac12788f50b6e03ac0154093812601da04cc64d03bd00ae7998043009e007c315824f11ea00ac485885f0422237477d80fb194620d2021c02b1216095447a8099128203cc0218291010d) (ReplayFast.packedGroup 6 0x2c42838505003203e47d78e770e020fec011835906760654533817d19bd03e60638a6b0181031e06080b10a0e14140638fc90162141c282867f1375031e09c80b10a0e3f540bf80c10162141c28280c701f205ac19c835906aa0cec0ca81a50046399407882210bfe163453286bb09b61d4453485410a2d06960588507014a291c76a416b8162141c00c90d3014a3d1207cc0c102e61d0c36440c78162141c00c90e3018205fc058850700460ca42828359032a0ce406382210cf217fc53286bb0a72168a063c0b10a0e3b9a060c0c10162141c88540c1818e076c0de8139044605fc07c8239048603040d2816b035e085c8ad86e32232068488f41af852239e20d2c17f01f208e412180c11cf21afc8a986848183088c27884ed07f617fc36086bf23061d7c0608ad10aea071c7e840c783b602c42828139034a088c06390eb014a3f147a9853b006a06ba063c0c7034b02c42838505034a07820edc0b10a0e14140d283290272076c0f0d1011536029477186c51eb1076e19481bd018f00740bf85e10b0217fc8af80c6837b02c428290fe836f00040bd8652835f02c4282801921ae2b04720417b835e069c3d241399d3e418411089bb1f0502c60d281b7014a05ec09c81bd0162076c362904483b7069480041d7848603e20eac17f03a906f60d28f3c836f069485c81bd036e00dc19481a50cb60ca452184ea83ab44f42ff4137826e447a0e4c9f11491071e20a868c837b2b040de40b58a6202d20dec1a5003242b20dbc1a51c5905ee0d29076816b0fec1138039038247d40bd86c10d7a1a2c89280b5020606da09cc1a51d7903e68b38aac81831afc8a986c10d160fec64480b4816306f428181a5003202c406090ab03ae42ba060c4ed034a071c0de80b106c213c428f800909de1a64060835d016e03c428180230a06069407c81391a263afc072817d0e9504e60d28223027205f466e82230a06069409c817d039103e628181a520863dec3729046818308e4120824523564122058c5030046069400c8ffb20063dac74282251fba090452e86e30dce1a3c3458e85016e0d741b08ceb01e203943f980c101f202c20e3c1a503aa071c1208fdc83ab071c12081a52086071c12081bd0a0606940ea904683af1b947ce41d5834a1b947bd41c7837a140c0d281c703aa42dc4de90ba83ab071c0de81a50032140c0ea81d7137a28e475f41d78eb619146878ebb07f602ca0eac1d506c242aa0eac3290a6207044c18b6f13f5072668986e51a1d071e0de8503034a071c67590031d0a1ca411280b2838f069400c83611ff506f60d290c0837705a42c0419d9c5a065e0ec904482bb171c0ae85b705e2095a0c9c4bd0295062e09e83370315064614986090aed062e26b83b080e7029403940878316021a0c6c0390db102be05786a6831702dc561412788c6049a0c3c53109b105ee1fd87da82bb15742e44153881214720a8c5670aa5053e23283c482930b945f341478aca17620a2c0a50b2504f62318158824b143c56d411f8b8e1574281858905922c1208ec3cf00522f0208cc5bb0b66110c25c845f01ed03f601b80331a6d02761e7809c81d31934601409b838a2b3200ac01508ba026a028c051073d026e00a84fd01d2026c26b80fc820f070472240fd890a03da077c7eb037e07046a040e981ee12b420540e7844a053a069c4fd025e0e22056c45d079e03da054c243048a3c8a04dc12f0029024621780f680ef39ec75e8eaf020e398a032c07710b21f4403288c0808b047407e8824802b002437d8014803f0114842401589f213fc00f809b01de122c07b81470292024423485b108d60d7c1ae819506aa118c279815d0b1e005408c4091803e05ec17b84f909fe026c077848b01ee051c0a48009028a16dc18d80a9002b0054406821b09fe13cc23188030b1e15bc0a840158436007c17b84f909fe026c077848b01ee051c0a48009028a16dc18d918900c6165405b844d000e13cc133831f0b1e034c056801506de0da401680e90122318c2ad813d0f1224d449b826d110102b604d848b01de03dc0a380b7003e05242ca918900c600240a282f709f213fc2db831b063e034c10d84f30b1e13f426880e7023a02b4091815300a201c41c440e784ce11340738c630f12047c1bd85c31102144c094411f843613cc27f858f126e222408f83670251034e133844d0826061c0c8819506160c44105851323d2047407380d30d2e46c4092418784ce113400a802906de03a40c986970d36318c18882052362199c3c491e9023a04941bd893504961f4a092c93710761f74456848f024902a600f817b013603bc24580f7028e052400481450152118c0ae88da8153007c0bd82f709f213fc04d80ef091603dc0a38149001205142db831b0b2a02dc1f8815d11c61fc40c387cb116a02a40c98311040a2eec449819d11a902a6289836f01a6064405483110451061e04d8009003e03bc24580f7028e05240bd814502ba0bdc27c84ff0b6e0c6c3f884f30b1e21d40c5818706ce04620c5c3690231061e00384f306ea04a41a080a9104a060e1ce8122828b0bdc23685a5028905ee00f809b01de122c07b8147029213e423491d88293002462c8756828f002437d814709fa13fc00f82b301de0ba4302846f09f2052417785bb091603dc0bd81831fae41a48728f5f21f2)) (q (ReplayFast.packedGroup 6 0x1ab211fc353086210ac39881f9070d085602a81f907090416014822b020a034e023801101a6002a082c1050652014c87d82971f7904161948177000213a410a8105202908566d986032025082e87781c31b690816102878c81a70e7406941c7808e45ca014c029047a04761928329217210dc79e4105800213a40e34029864a0ca485c823d016e10c4082802907060472014c431016e00a41d2811d823a05d605687c2805310c421580b702ea0eb43e18387041600a415080a282eb02dc0298325180a07d4068821510ad041611e8431085614840828a5b016e047660281df023a0c947d281751c590416218842b016e0d3c0824215842a3e92082c325071a0e2408287c303be30140ce88c30f92213c0338e2c847b0c9419390ac829304b40a4423b83b219420bac12d10b61efc034884e81e322ac457851510e1014e07880530a6a05d42b38431086a11fc59d881f15e9024621d809081e308ac2b380f100a62cec23f822a846308ec7d6422b864e0ca4868415186ca03da078c4b701e2470407884b70546029422e84488293045c40d40f18b560054584801906520c9c15190d080a7014c00c82a302e9014e29a80f1096e157c00a85010b56014c8e082290a6a03c425b805508ba03da029c0150a6a157c28080f108fe08b422d847f0b5614d430f8325064e10540a880a5071a0d3c7ce90b120de3ce4148805281e3157c00a8325064e05d4115853508fe0a8c2fd8605003202941ef838d09b617c4205834f08be11840788eb5216241bc79c858f048a05243fb88f3015620a2115c22b046108ee09181cb022e2082118c17508f605d429a847f135608b61c981528457141c2844175864e0ca4868845d02e9086e3e180a317fe0c245a44175843610f4256843b0652105429a8a5121f238ec7a68fbd02ea415a024d0eb1c6e36c468e808d009105d6123817484530c9419490b8844f05fc261421b8a6a0c9419480f700aa42e210ac12d1c59083e06888bc841b204c2f188168413131421b84f706a107a6286922303d107fe194913283fb46b44be819f0d5507ee7a590f51c7241540f8908c83f311e407b41f594960a5c1498f8a83e30a4c4f341ef8de203ec30840ed806e03b20f5c0370cc507861a8843d02b106d60f081b483d30d7407b41e584420f920f1c61b08fa1e9a0bac12d03b205d20f0cda7038a40020edc01909e2076c18f854683b700642788c78838f070432a416b87f2355a042c53304860a4c0424145883a0d22080c3250ac501f603e81db003213cc080867d02d504062a4875b064a071c1f240c3837e152a03ec1e315c2079456e828f03c21d6c03e8759020101f63ad83250032051403e8403065a105406141e787f2307a0f2c1e10e1e1c643ad84ef0e99078e0f0870f0e321d6c27784ed14b61d3456e41e18eb60c94913840283b734ac2818d20838f19c4110828e82d7370c2818dba821f118440a410587962052050c03703b2195a040c0330cb9011e00c839d2326011c1c3846306a60872023c019033613d41c181e2804305ac80084f500320014010839d014245f2010c005020a3dcc0108019038e0fc41a0838f1d1e0fec0ed81e117fa36147f780310102045c1f983f506521dd41a291990c960f4c351867309c6043c023828d06f107860108f73020a071c1f88e8f07f6076c28584f520520ca420e84e116b20d243ba87151afa35fc8c08003158a458a0edd0071b063f7c806850b0a3619ac807821b0aa2454c5c58fea838f0084805810508e204147b984f503b6142c0e38d8c83b704147b984f51b0a071e01884df068a1cb45504105820a3fca0dec019232645f40d7c463034b0ebc07b410582d604147ee8fe109ea00640d29193073a0f841c541a5804204147ef8f73203602942858fe71e0635f42118774820b0084805901502d640040d781a51ee613dc27a8019000a0a24082834123260e4c1f3846f08fe11e407b83671d16407c6c282950bb9041614480a504aa090c27b84f508120f842028023071a041459d83a10522034426687c1155d06be81481a58a16406a0b5cf732036142c8148ff3064a19647f240f1880e039e21683e680430084062d021148a4002060c355088203da058c1691ed500861ab901a8033031400c8021018240540528f108033006407880c10162141c8138f7301ce06bc1fd81a481e303047474021804203160608ff2818704b401a80e50185006600c80c12015008606080192016030405885070a0a409c80d81bd01e240a41228021202a06bc21080c48043030405885052036141c81385bf02d613c42768e8f044a297437186e10ef21d242cf85750ae610541f8860924460f9c8158355004103c605885070182409c2768505184202dc0b584f106aa1c8480a8023086a3a3c9118359044a0ce419d8cef01e20f9c07280210c2e26bc4d98541136906f60608f72835f030436a41a58652280a0b5c0c12041031e01c80331add030606380190182420a063c0c1018e2ac207cc0f902d62a542b88aa482d715bc2b68a9681f329fc53e856b14f5031e0608eaf018242740638531018207048fa86bd224a29e481c40c7818202c428390a28183031c06080f90dca39ea07cc0f9027205fc063801d018217fc35d9119223e45740b583290c9606b44be416b8dca2b7a07cc139018e030437280c70446) (ReplayFast.packedGroup 6 0xf0c0ed40ab874e0692037c1bd22e500a60148001064a0ca419390ad217201bc23c819d010746741d6806709ea47dc0ba406f864a00a419390ad000201bc1f18e2c80df00a41928196805301bc01481d306520c9c868808307e2102487190df064e3b2419490d1013a439c84182250321020e193832921a202ac0008507099e054c8c984ad025e02b403d808281570c9c86f832921a2402c04e90e721c61aa4841409d800211ea037c029064e003c000832921a22bf4871836906ca07e41c3832700020ca486881f9025e126c1f890831d920894037853521be0644873406f864e000419490d103f20e2a014c06f00520004194806700a100a61ac806f00520d5c04e832901a643bc82b8d1f202a36d40e281810461028e0df80b2813b0ca4876406f800201561aa806f00aa087410a406f847e13d427784fb15de10141a982ce80cf03e48ce4051969a38ea011c4f7003e176c187827d22fd007e27b866b00461622000c0010146041418e801f064a01440fa80d1064a067445e40518002028c03d800101460f2c03f80630002028c04e8105063a007c02880b7028603dc22680d1064a0ca419381f5120a243425084250e761c7c1d14051864a0c9c15980d103ea22f448f8905121a0b8425083a30dea1eb48da86270b2a165c475891905de09dc129400181460274082831d003e0c94193814900a23e74859806700020f2c5ff806f009a41bc14a80ab033224343db8857017e002c0528f388003019c00f80a3013a041418e8325064e01448598f9d0292074c000906f052a01e409581b90dba1a94089846f12020392055c31d01a1019e00f80a3013a0414192832700a23e740a48e25022e0f24480837301ca11ac30980670f7e04b479c80a501b5019e04e80a30292045c00f832500a20c9c71281051202039430980ab1f3a0c74859906f052a0f241b9846b00ce06641928327047202f406f8f3880cf1f9c0338800822f0f2c3cf40518792041404e80a3064a045c23c8149063a007c0fc844d03be018c5b184f70a1a46fc234846b07d602943e182010a5e063402881dd03ea0344168882d1212241448689190ff6245442b848f077218fc0aa4149820a02741e48149003e08f20ccc1d3000213a43c3418d80de305a0a4c35f03f2045e08181de820b08a400fc337003d012620281f8803f007c051809d02b6012423c80e480930274051839d003e056c1ac810506ae0e3c0244105820612cc07440498652012419484e921de36d471d8d1f20ae070c0c081988207294407cc4f516c502ae3eb892d00ce218200fc09d014608141ce8123020a0c7400f813101a2185c0e580aa815f02bc1488297211102be7c682931f6d02ae19388a91042226c45881030bce3eda00fc09d014608141ce8123020a0c741cc847903f21014068801f014a11a41b4846b043625cc0e588a51142208444d87ed115e212c055826f01f60bfa011c2c90c35007e051809d040a0c741cc81f9080a0e74091810518ea185c00f80d1064e072c011889b015e08cc767401f864e11b40e5802301f2007c44a4105864e0e7411b40e5820a0f9a059c1170319028e072839d01660df404e80a302460ca419390d11b5a3b247d981310df6045c30b824b1081028e072839d01460ebc25e80b306520c9c8688dad1d9238d405281231f6605247a14131881215841f340a381460396059823c814702cc04e837d073a1cc4115840506d2063c23583e906320f9c05285650ac2185c09183270c5e028c8748daf1d9e07ec7db40a382460c9c09881e101ca028c6d68ec9022e3eca072cd1901ca3b320f0c3271e8502ce1d5815b013a0eac05981e083d3143c2b287e114e907860f48325218104c6106880881670eac1e080f703c20dfc1be813100e60c9404e8f3d0a260c9483b8d1101660f9c2b285611d7a432463b90c701ca11ac2df880e81670c941f88407218e3af48228225048202ca0fdc117014507861d5835f0b9904c6194832521720eac0ad411d8c6e03c618282eb0261028e41b88450b2e20f204ec329064a03c4051809d00a6047486590b9086210d421582a12192369c3c9907681e3027411e40a386520c9404e81e103823ff4051809d064a07840e1843101e10786192809d218503c621582a11b4d028e04e8325064e42ac0e08ffa813b0e6422e8731097204bc051835706d60e74074809d0105028e051822b08ba1cc41ce80a3066e0ce401480530866078463b86170aae008c19381cb046e03e407890da83c31584563861b061e0b2455540a3847e1174051843b0e61028e19490ed01460ca42ab839d0052082c0e580f08147117439884b9069a0d2c0f08329073a0d641c7802900a6260418b81cb014647b402481fb202a070451188708463072c4384205864e0ca480290cf073a36a40e282311d8500a6097802883c7072c11b824b116100a622e8028820b13ec1c64029820a00a40298249073220543988433096e081428384090ac208b4068824d03c60c3c1648b3d0d2509368e28ac6840b041401482490e6212dc1cc8815073a08fc0298617064e439c86f8dad0496070c4aa894b116217ac102891a8497439c86f860921c50926124838681070c9c0e5823701061f12124c0290c4a041411f8327095a0f748c981cb046e048c01fc0ad113a20843e2803f1b5908fe11f842b074a)))) (q (q (q (ReplayFast.packedGroup 6 0x144c065404388ba00fe0558026805700ac01381d301ae04bc03f402b83a6009c00a80d100561fe4230803f0972011407b403f80fe016c25a80f68057074c01380e30056036422e804301ed00ae00a80d111d200940048007005602e41208245054a12e401f804501ee10b4834404583a6009c021c4fd0c820e9c1e5807a807f0acc01384ff0012001c27e84f902160464223400d89fe002400384f3001900ae00080151ec2270c77d4027804e04bc03b802b004e014425e81df007e010c022403f804e01440ef83ab007e12f403b802b002a034403588bb1bce07640274051804e13fc004811700c1010e0218025002a0a44028406b8012001c035820680c3009c030806907650186004802b029601dc013801501a213fc00381df031e1be4317825501e6019410388bb072e018203bc02b004e002403b812f004d01de0c980da80d7242c05d82a480a301dc028402b80d6009c25e8c170056020c7c1801501a2076403288ba80d7077c0158027004a005427f8009010602440288077109a01ac17e803f024101ae000802505160054165805100d201ac08288c9111e127c4eb88cf01fe1d041c8872b0275024600a80d1117607647c14083805637e203bc29303b237ea028c025002a2b92015c051004e13fc004802b05fa0482015c05100d200aa028c0250522009c00a80d109fa135425a84af097a00fc485890f0e6620ac1c581df117601441e989070306103a035c4af00ed01a600a84fd09ae120490f403f89fe002463c402780ca009c27e838d007e121403b403f802a0344013890309fa0e241c681df117601a448584f906a211bc0128009000e11e425884b3123a0a940358e35007e38ec05b841d0a7d01de00a84ff0012120417e80f680d3043c1cd83cb03961f3c44c806901dd0196012801505220a4c7ec4045804a0a44012801505263c02021c093118d009e012801501a213fc00484fd09f20e34013848113a612c4259835101b601142dd80430082242c47a8291010d010e022801509fa009c4e98009071a120425980db004a010c03b4045802a13f401389d300120e3424084b301b613e41a884b109aa135c2378389004a13fc12a844b0b620aec01e824f060a00fc0328cb9013e0e741b8815d008901de27c801509fa274c1a8838d08de077c012801501a200fc7b0829303b222ea022c40d045e011403b404f804a00548358f83209e415c7918293039d010e1cb8241009e26da01fc0151c6a393c71d8de71c260a4c8fd402789fa0e341c4847912ae0562012c0250086057c0488015004a074c38e8481004e002427f8116804f057c00484ff0122005401281d30e3a12041f584fd027a0e22012c091004a13f40aa812f004b005406880251176024427f8009010600fc257802709020c0407b403f804a0244041803f09fa0e2423483c903f23e54847853303fd020e00a80d1004a22ec048808309621e12041c01501a2009448588bb012200fc27f84f90b62015c7cc81b90dae1b7488c870d010612bc01384810193255c07b4083a07a3fdc27e8389071e05c488f833102fa426c83d836b1a190096048803f09fe13f427c814902be05d41c480df0966020c01285b1117209540798180804b009410185230ab5009604884fd0712037c259847909ae13e41a8803f002a13fc0ef809700f20c141768cb915aa16ec06485a7004a17944a785431165009600480e1128623f441f886b0082009407d8f98819300f4048803f00121e3c0a787fd008a08ca041c001002a0524041803f11a203242f485e5119e275c3c7888f116a05848d6903882eb057c0ba40c982be231c0a4803f09fe13e42d880c903030a5c7cc4175802a0244257800909fe120408bc11707d5057e097809109fa05520a4c09109fa0524097815582be0e220a4c091002a12c424084ff001213f41f580df0712045e1e1831e81bf00540488481001213fc09e83ea8123005406880df121e020c27e838d007e041445389d712921794048894c81bf037c01f8f9508e6423a048c44509760242082c0150382169a048c09109fa0e3400a84ff09f218bc04ec46914e9024627e921f007e00540688009000e045c082810b0122027208bc00109fa0e3420a83a1007e14cc895410581be00fc00a80d11f1a02bc83f80f988e6243a06fc4ff001213f42c183ee813b2e7402181df11a223242f588ba8107005416540538296036a01fc015214d00a632e8001807e08ac000802900ce0eb41c384ad08ba03dc000802900ce00fc0298b308053077c014803f03960272014c02903be1ec40e38082816733e468e817f19d90276014832904162242041c329064a42e401fc001007e020c04e847b0165027603383ad013902ce000803f00aa077c014832503ea083a04ec3dd070d020e000803f08f6015419281f5000211ec04e8479007e020c01480d103be22f204ec0010716000401f84fb070e0d2c1f3403f81be02740148001064a0c9c27480b3007e42cc8558f9d03720a5c36d871b01f213bc27d838708de17bc857854d20dd03e60008388807f037c05986330166037c000838708f20c9c09181cb046e0e24000832709de13ec01f8aee8167027400080df047a034c30b8327016600440f140df81be08f404e84090c2e0c9c068824b1235037e04e8327015d034e09784ce817f0a5410b40b38682) (ReplayFast.packedGroup 6 0x1ba0a4c4ed0335049e0b4801c811b13b48c9917d051206ba004c08d024e052429a814f15e205448ce800882a305fc1c78db5006248bc0df86c10cee44e4769414f89da14d40cd8643217100266da80091c75053651f915f160d052e05d90ee8293049c868414182fe0282093c08d024e11ec27b850f0266047423f8535071a487c1a7801507cd047623f8535062a182c26a811c826713dc23f81330a6a0e3490f821c826710ac39141278a6a11fc093812d07160e3c1c684f7026a102c05583e7215a38d41f88132826b13dc203812f825e0f9a099c035157504b61168130824f11fc27b8535025a182c1c58511024e16ac1f3412d88fe13dc29a850b0c160e3425d811c825700e4014408d811a04ac868849d1c7604b405e90f9131a423a096c505217243bc29881c102690236046812d093a04ac71d81d9223e1b24892818721dd04b6868812b81920064151408da1b212748768e4308fe04ac0648f5500320c4c0968133082a441c0468618827f39c43628776827b1ddc3418fa88277015c36e412b8ace0112045c21117962f1c04541219aee007467140258ac2009208cc1c100ee19844e7411780ae0742089c5c70aba191c21f8a74821f015c366406f80e2457433d4001800207f2003c00700dd042e00081e4820b001c0e340ff80021d4a040c001010103ee000854a81f300040ea40a180020282079c00708ed03ae00086c681c7000433c40c38002030a070c00115cd037e000911c81bb001c0e640db80022a3206cc0010cb1035e0008212819f001c39a40cd80021caa065c0010d0d032600385f0817b001c58440bb8002293a05cc00113fd02de0008a9080db0004036409f80020f9204ec0010d3902660009226812f00049154095800e2aca049c001186502460038ace8113000432740838002192a03fc001229501e6000919880ef0004329407580024582038c00112f901ae00084ea800700040014069800e1992032c0010d71018e003879a80c3001c8b9400b800e002a02dc0070a0100ae11f802a809f001c02740578002196a028c00122b5013e66d867d1ad5011621b84c5014a1752021c00114a5010600081aa807f088c554403d800219a2012c007004900b600082fa805704c426783550b9e0d42013c00117c50096281897e803b001c33e401786d2054200ac567073e10242028535088a2cea006cd491aaa35346a5801d1ab500260df896c800f0194013801501a20024015890b0082005c01680070c5e2474006804311d203842ce8f5e801b0054068802d000e18bc48e802b1216003402b859d007a3164474400d800204ac0168015004a3f5c88a9029007214cc51584eb22b643243529111001a044c23990f8800f00b400b8041002a0344015890b004e009427f8009007e23a4022891d0b3a001c259814307de243c0438f6508e63d42003c001002a0344015890b002e00fc4748027005a011448e859d120601040128009000e038415280870a7e00e459a911c808b005425f863105ea01fa016c0170056009c27f84f9005a00fc2dd84bf0c5a025c03f403f804e010c0a1804e805b005406880170056009c03184ff0012001c27c803f0b7616c402182ef009e03341038051031a1f2c04c87cf10f600b40224051804e005c03d83cf012900fe00a86350f0a0cf200bc02b002a13fc27c8017007e29d42dd84bb031d00fe01383af002a0344015890b002e23a402d891d0b3a014401f80270156005406888e9008200ac01284ff001211b423280dd07d6021c7b28f51090203e202dc4bb0c5d014600a82d105ba322c48e403f802a034400b8917007e1fe4015890b11d2166c1318451004e0094004805101c201d403888bb0f9e055c81481ed00b602ac46a84670e7d016e31f8223043e2dc2028c01501a200ac485801711d2166c0208f5e807f0054068802b121623a42cd80410012038c06e8f5e802f010400a80d10056242c01380250012001c01f807500e20bbc02788bb0f9e322c06681ed123a081c31d82e100a20944538803d04e221ec016891700ae235400b814d043e33ca028c015005600fc25e84ff09f2063c53a403f802a00ac01384ff001213e401f805114ea00f412780db08da02aa028c0091546095201fc01501a200ac4858009000e0a942528041004e018c16882f1027e1ad43d6805104aa036c235803e80a3247448584a50b2a46d2027c25509fe13e415982ef0b6200f4127404380a201fa020c01501a20094020824111d2009c27e8043009e0e3424084b30e3a01461768096809f02dc00a80d1004a010412088e904aa00ac01384ff09f202ac53a803d08da093c177806a808702dc00a80d1004a010412088e904aa00ac01384ff001213e41f580430156119453a4043801213fc1f78479004e13f40284041816e0054068802b1216009c27e80430082013c028c3890f860f2c064404f8056002427f80b700820fac00a80d11216009c00384f901560bf4232820714ea02f412a88e88083009c015801501a2242c0218007001213f408584ff09f201042408069071a027407b4043800e002427e810b09fe13e41d7838d08f212cc258871d0082025c17685ba805700ac25684d509fa102a015c45d01ee0f3c00a80d1008600ac45d802700c6002400387c300f21f3c0a080eb019e02640c2887b040e011648980170112)) (q (ReplayFast.packedGroup 6 0x18e29a80631b8216d46bc40d9875a1d9c6a340bd815639ec0858f94811702ac6bb80ab1bf200cc02b86dd0d9a06fc2ef81d901422afc0d881790116027a059c0331a7102ae0048039029e408204ec35f02b101661aa83148097143c05e400d8a624082004c00d00b2023402582a3001214d426e81bd013a290c09540918a6a11fc1c68567026a0244078860a812314d423f838d09aa142c09a86370c15012e0068059009600240488535000e42e2048c53501220e841c4838f1401024601c8344811b14d40558389071a11f4150405980b2012c0068009011a02cc23d839d05460294048809d1c52378c3628dd2816702340f580b300ae1b740508a8b02fe43aa059cdd701f238da046c535021a02341518019019e024404e8a43033a097c71840918a6a159c23f838d0686487c1d984bb0c0a0a1401a8a93020e1b7452191a2811b14d40f58057011a02cc04880ce8167036487c408d811a018c077407d838216b202cc04b001a002429a814500b201f423f847b014a0e341ce8e171e520e84036407d80b20024006804b01ea07ac0a280570d8219b429a8a3114b2282c0bf814900d23a4451b40598096003415181eb001203d40a2853500b2015c360807d1bae389c71b814900d205fc7488e3c80fb07ac02b86cd0a6a01b40ec83a1223e45f485a4059801a0a8c004804b01ea051429a807d1bca0164713407d83d6076436580a1003a02ca02cc011073a45f41e1807d072a01620a2c09d0a6a07ac093c879138903d6006804b001203d429a810d20ed03d6847809d8072041a03ec01d014a386452a81d90dba061c846404b80120034025853500fa001c14880390132323c37382170442271475e4007a2fa0f0c003407d801a14d403e8011073a45f41e1838b00b211f400b839480fb012c006807d013a0a4401c80090a6a026464786e7042e088409480a1138a374a04ec2910072323c37382170442049c75e407d852200e42898535013a03640fb8c8f0a621b9c03e8217019e0884774404b801a14d4025917d0786001c006804b073a14d41c5847d22fa0f0c00483430765012e7579077013214d40f3400d82aa03d4004804b00720514006814d1b3203e46d8400d8a6a354c23f82a3025a00343774145807214d428280cf00ae05343738d99160e36e207ac1450072055464786c11b7a05fc07a8164828b055402580090a6a14140678099028a371a0aac04b001200c40ad8155029a05720aac0090096056c01885350a0a033c0a6803100ae1b0436e836b02aa036454590f2829b466c0a6415b8062012c0048c8f00fe1b0433a81bf147e056c0b19139071e2f5c2379097052217720b1c00902b600c464786c1147e3b6a0adc031191e1b740df853509be05143608505019e0dac0b5899902b605f40b18221214905ae0b78eb28097012c6d3804b02d6002401c81071b6905ae0258da7013207dc29a853102d6307a03dc3f9065d012e004804b00f505d656685a90d8101ee01880570d821b743738175037e41dc03d922e82eb00c402b86e70dba1b0408381bf245e423c03dc29100f5041e29a847f0ace11ec083838c8097012c004415b8a2634bc03180cf1a162a2c03e404b8062323c360804b02b614d401884df028a323c36e86c102ea144c4cc90c900c6033c83c8a8b0eb505d6752816f813a05ba025c0310a6a137c0a2870f191e1b743608a0902ea28fc0258a8b02163b620bac66f02df3b9c0318ee882bb00c402b86c1147e43b20adca3f21810556846809b1a09053623f856708f604dc585414182fe480209bc39908fe0052025cd9b1d560fe40259094820f0e3c1d080f795762ec434040ef9c32027471e40918dba1b340ec815f030e0274846408d9c32036471f407b843205b40d8404d94b61434026400982a203bc18a80090a6a00e403d809114b602341af804d1a22430c0e080fa809b0d7c1d6919d009a1d9c094409180f600e40a880ef0012024407b8ca9020e03ea07bc7730141024600e810502d206740488039026e38a2048c0a102fe430203dc15101de002429a850d093a043403d819d1c5a00e464786dd030e430a03dc039191e026429a80911412056a026c38f09aa05a4005804d00f61f0c0e98757066208e40b7870681df03bc0a880f7093a00e4004814d0012054407b849d0072323c077853501220504725809d1c3d05060a0809d1b3e030c68440ef82a20d64004815101ee127401c8c8f0d9a0574077819d223e4302077c00902a203dc24e8039191e1b7436680990e1e1c2c0778e4b03b2447c6df81bf02a903be0a880f7093a002429a855f00b6057c077817f1c85057e0ec8187223e01f20aec00902a203dc24e8039191e1b7404c870f02ba06740da90c282bb14d4048849d0e16056e72581418a6a024428986dd03b2061c03e80bd2222263485140f782a2002429a850d01ee05048ce838f02ae056c01c8099191e1c3c3608a3f0662369a0adc039191e1b043b9922f1b79055e29a8a5108fa056a0a6cc8f0d8205340bf8a3f0142350a0a6c7730142390a07bc1510a6a0504528847d06b60d7c07b414182a2143c00481570282387c726814d1a8503be01c8c8f0d8203bc0b24157807214347218c8f0dba14340ec8155037e36f20aac1b10522425a086c011073a45f41c585050219054601c90df029f14c4014406f8a62) (ReplayFast.packedGroup 6 0x2fe6f980311a7d02f628384092325008e2998022817343540b490b2816f0a4c08c407580ea02fa02bc0570e9e01aa058c013202902a600c819a813b00bc08d409180723e52024c2911516012410b4075a2a614cc03a408d8a0e10242b08c75158e186c164845d061e176c349408986c607e2042c013009501ce73d805921dd017e00282970072062402f811080cf00e40a74059947a019202ac03900b1014e0069004809700348054025806606fc012404984423982022c9ef07f213d42be8b62807f0eb41ac810501d100f601480390066359a011cbf300ed003600687091ee5005e1108b8a8027008c05284370026005c5b1806709ee02441f54017804610dc0098103002e019a015c03900ad008e01184350026143c5b140258c7201da011c0251f2a00e40118015214d00960128f231ebe090c01380231ec1009601290690482009c0119114804b02a40208023004e41aa011c013075a0c7200bc4790139004e009802500aa005c0228359073a09540268357032a008c30b8e131c1200ac57d803f1bd100ae4ee803d188a29b429e8e44804b004c0158025002e3c440038f73205602247f940258056004c00b804506ae009485280411ebd00961ac8045000e008c0128f330486012c0038f60804b00940468f94804b0094044877303ae3f52012c007004a3f62015c013005641a4022c23f00aa0e74026835303d20302015c01300aa0e7402680171f0641ac81c80b71e45005e11f8353014a005c27b84c500920faa00bc0a5002d008e283802b08120d5401140158a6600a2009c0451c3e011400a80531e6600140094053808a00540a38005214a0a8c8539039048e012e29980ea808b0054002804b008a004c6f34045802a051c02580050546393412280271c9d004e02284f509ee004c1ed404b802a051c002804b0546014c03984f509ee0f6c0588013010a3d7a009c479000a004a058d115131a3f62039c0050546051c0228f5f010a3d82029c015000a012c03984f509ee0f6c7918479002710dc02982fd03f20a7c1ad801280e7005402580451e45012e06680150096051c834404b8096005400282a320d501160028017886e011491191f709f60eac03980b103f1005600a80171c3e429c81c8f950072076429980bc811b00d402b86cd048e2ed48ba817d212e0d846844017802a005c704902b1fca02e478880a5011a021481440b983e2382205bc035052a038200bc0150016030c05280b701723a7c00b8f82816f41ac7ec80251ec1022601a82950195009601a8089223201e48a981730da6442488980250a5a02da064c221017d031e8a98074818738b45228e4480970a4c01b80e0802f088401a8295022d0056025853508fe0a8c00c838d244a11ec0648017002a0c6205ec29701bd00fe7118e51195a00fc70640b188d6014a041c6730105007e276801e815704540f7407380e60822050c0b113ed027e2868112812706ec7d1409188c6062a046c5650bad017600c805c811713b411a407f80720a44110811680fb05fc00081a7035a1b7a03dc17f01fd0086034802080db00cc061406982fa00040d681a715e5018e08081b680430084014405982761ada010c0fb03421b2a004c10f0b5d001e29a8009000e11fc02c804b07160e74010806900c5008600380590546002400c80c90042144c23f804b0ace0234288842d08c60f9a034c00708fe14d402c838b073a002403483d7200101a60038059054611fc29a838d0742029402580091c0201b478440639eda0f5c7b540598a6a001c23f8bd7243e0e7c026c56708fe14d423d838d026e04ba00bc4b5069e0eca003c009000e02ac7b74009809a005c00480070a6a016423f8567054611ec1c6921f14a200641d780c900c601ec03483a10032033c2e683671ada3e74019813c80f7018c00b853500b211fc5288009054602940268fb30082041c0198d5c80c7005c29a805908fe294400482a3014a0064064838d074211ec1c7804d000e02341ce8091094e307403140698a22018c0f980e70e61018e09f8fa080b300240038fbc802f00246fc80070116005c025804d0546002423f847b073a14d41c683a1071e02942b381d9006e016406b877680b303dc06b8ef480970a8c00c80c90ace012c099811c809b00247ca4017800e00246f9803703b201fc89281871f75001e03d80630a6a0134003853500c601341ce838b08fa005c08680ab00b245f41d0806902fa02846fb807d1be901a664d8ce10476337a02cc535073a0e2c0a4806908de043402c8faf1f6a05fc0e48e72809b02ac031804d01263e9204ac22102fe02f2049c03b0a6a027c0b48120809b02ac7d28063012602340558535009a3eca049c0ab012603b46f8805703b21b740c38fa2812702ac03180930a6a05a404a801d1936027e2d4817d02ea049c366819f02e1025629a8037024d024e7ca8fa51bf214d401b81d90126022402b8a0922321b744f9818702be3f440258fb080c7018c03dc0ab1ee50196298807680c701ec03180ab077e02546a38d6b1aea08842988064812b00cc04a809f0abe053c32240bd81f205ec07140958a6a00cc26f80830e3245745ac8a3f1fae02547e3407b8116018c0ab80ab018e053c7d84063811602ac29a80bd1ada03646b78d470a6a0fe403d8d7b00c635cc0bf89c5061a467c26f819f223d))) (q (q (ReplayFast.packedGroup 6 0xe0028037000a01040014005800a0214009c13900d600ac7bc40058cda000e00a80050006004c05280171f3e06ec7c78e751ede001c5208fc2802f005400280030026029400b8a59137e271c003822100ea42f200bc0150006030c00b860100aa178200bc0c3002a006c0618015000a000c00980a500fa4014003801f0171005600980a50006266c00280171efe01fc7f040058026029400280031fc2004c0528003000a41547bf9033148e266a002c0050036006400a8013014a000c0394019802a000c00980a50295005600980a5000a000c02940058026000c0528047000a027403340038006005481c4005814a00140ab803e802b00540018fe4802b000c00a801906ae00bc02880311ad2042c736403180f600e4148822101960d64094402f8032011c00a40038006005400980a5000a0064003803f00b600ec0238357019e01dc8ae86e9005e00c40648dd91bb6050469b403180b6372c04a8df4805f005400c800700d601dc0018013014a001401f805b008e0d5c04b80db1ae602546a34003802a004c05280050032001c01f804706ae033c03b915d006200bc001403180b6386c69e81411c39006602481691fba004c052801702d23a5c03f8f7a802b011400a804b00323de40218f808033011400a8169003200c482280a9232614d41f8803d1d2a013481f403d808a005409c804a8063012c022801502d2411400a8051006240dc2bc8e9c80630054028800501763a546c780b500ae00941428297207e03cc2af808f006240f41c7803d0115013614b847307b21f7c3938d8f0d4244941ce805e802b01b4024804d1cd6001c73f80151cee0dac0108cb0809b003401b80591f99012601b816900da39c47b58059012501160a880d51efa39cc0038f6d1f6229047db402d844200b2009c013010a029a009c0131e32010c79040139e2200dc0538045000e0f4400980770cc21ba402487810b021aa47804045808a01b4779404580da011478080071ddd011603680a102d20cfc50982210045007e05880c8802f40cc0b4902e8027026420a80170bbe15842838409002602f400f804502a60174069846f095a013402580ad011a10e43e180b300f2059c05784a7018e0222022c0170bbe007c05e8123013210542b0840900260e041f680a508ba1cc421984b7097209542ef80d10096072c04d80370396021c0228083046d021e0e583bf010e2a0c54085eb150d026e2ef80d100a201147c14099802e177c2b08507081204c404c8aee81133a9c0518d96809b0d9c0444017802e01340099053017a41947c48d93038602fc81f404d817a0132022c0ab0de2278408489e4802f001c01b8013002e40447678409013601141b58d1b0182131c874409b8026404411386c521d210e47a440178ac2102405e801f002e1c64585838104b2133a04cc381003d005e36186e901ae026401b80172056467c361817d179a372404d910e802f331c69a801719e9026606084090872026436180d71f9600dc06c8cc719ea1b1466b40d9a33e1b0c58082411cd2286c78b40d786d6026473f8f771f362b4c7e540d5806e40c202bc06d1f09006e02b801a804b015c012400180ae0002047c057011d033e02b86ea8197015c32a40c780ae153205fc0570d1100b602b802c80e3015c0d94051838217b2014c05700a201c4014915d034647d2058c057018d01de02b80768107015c368408180ae28aa035c05700d501f602b8708806f015c01b405580ae070402a801a80f7015c587406d8072019e01480578a621d1c003906080770d5c19587471dd60d64815804f01c600ea027c17f02fa349a022c00721b9005603e8014808702ec02c8e6c807b14d4314847d0c0900de01b803b008a015c021804f007a05a400e8ca8809f00a439280fc808b00dc01d801b009e015c0b4801d008a33040be806f1dc1015e00d803b0026190a027c01b006e00ec0278057008a0d846ac807b1db5015e00d80370076013c009836100ae01ec8764057817e006a027c013010200f464a8045192100f60be87128077006c01b803b007a0414014803900fa0d847d0403d820a00a4000817d141d00ee00d80370076020401e83591b4d00f601e804f00da00f4027817d00de3692027c081192500f601e804f02fa01dc000877a809f02041ab8c96807b01f4014403b803600ec0098359217100ee00d80132172006c01b81050026032c0be80ff1b6900de00d80b1006e016c0228e8e806f00f408290008037420c02b800d003600dc01d80770656008404c8083009d00de0408d990e4a353200dc057003600dc515401b80ae003400d803b004201dc0358a2b013201f40008177009e3e4466d89f908d60db40fc80668037006c02b4037806e00e46f740678e2e1c341a386cf066610541d083f101c9006e00d8a2a80af012c067908300ce015c03e8f9100420dac66d40c18a0e102406040918e9e024401440839f1e05a47c540318062020c8c540cfa0ea14c403b80991f1500fe005803f028603542408102816700dc05940cd807200cc6b640cb8026347a05fc0131b69027604e80be8187004c4b4405b9c123f9400380c2803f15842838409025a016c13581f908d2007a061ca07008500d61108100805f00d401740b3807202ca060c5c70ac2162408f861a816f14cc05b406780ce4272017c02f1ad5) (ReplayFast.packedGroup 3 0x9a005c007012200140058cc7006a3452008c00901220014003806700220004009817d0052331a009c0050012001c000801702fa005466b809f1a65004604880050012019c007c29300ee000401180270cc200360b0802a800f001c004c013000b012c0628005001e004402d8009024a0d4c1d6802e80130314006804506ae003402280c500163f946c49029203600cc004835919dd00260048036805f191c10d402d838200dc14980b7004e01940008661005705b4038401f80ee02048cf81010352257a00ec00100cd006e121802c8007000c06e40198006007200bc041006d0056003804e8017000c03040058016)) (q (ReplayFast.packedGroup 2 0x32005c00b002100360028009003a000e0488005001201dc33086e900ce000c00f8063001a0862001c003019900460488009000a0044149802d004a019c004800500d23262008c009000a01b4008817d00de001c7e94011800e3392005c011008a0244002800900ee019c00080210cc2002c1498023001a) (ReplayFast.packedGroup 1 0x19c04880050012003c0028009000e000400c8002800f00140048007001601a4663400b81220014003800b00b2443c048800500360022005c00b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28940 : (runProg 6 (evenMask 217) (s28940,get4 s28940 0) p28940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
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
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h69 h74 h77 h82 h83 h85 h89 h100 h101 h110 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s28940 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R (R (R Z7527 u55 55) u82 82) u119 119),(R u1 Z14 1)⟩,⟨(R u96 Z1235 96),Z5145,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2159,(R (R Z6381 u82 82) u118 118),Z2159,Z2159⟩,⟨Z3155,(R Z7086 u82 82),Z3155,Z3155⟩⟩,⟨⟨Z353,Z4286,(R (R Z7700 u89 89) u118 118),Z353⟩,⟨(R u96 Z1457 96),Z5443,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6686 u118 118),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3395,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3395,Z3395⟩⟩,⟨⟨Z627,Z4511,(R Z7834 u118 118),Z627⟩,⟨(R u32 Z1639 32),Z5871,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6816 u83 83),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3619,(R Z7306 u77 77),Z3619,Z3619⟩⟩,⟨⟨Z999,Z4900,Z999,Z999⟩,⟨(R u101 Z1905 101),(R (R Z6180 u74 74) u82 82),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2989,(R Z6949 u82 82),Z2989,Z2989⟩,⟨Z3859,(R (R (R Z7418 u77 77) u83 83) u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4131,(R (R (R (R Z7557 u55 55) u82 82) u118 118) u119 119),(R u100 Z180 100)⟩,⟨Z1315,Z5202,Z1315,Z1315⟩,⟨Z2205,(R Z6444 u83 83),Z2205,Z2205⟩,⟨(R Z3233 u55 55),(R Z7125 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z404,Z4343,(R (R Z7726 u89 89) u118 118),Z404⟩,⟨(R (R Z1516 u77 77) u85 85),Z5503,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2406 48),(R Z6737 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,(R (R Z7224 u74 74) u83 83),Z3445,Z3445⟩⟩,⟨⟨Z697,Z4590,Z697,Z697⟩,⟨(R u96 Z1657 96),Z6006,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u100 Z2670 100),(R Z6869 u118 118),(R u100 Z2670 100),(R u100 Z2670 100)⟩,⟨Z3686,(R (R Z7327 u83 83) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u21 Z1046 21),Z4953,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1977,(R Z6224 u74 74),Z1977,Z1977⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6989 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3879,(R Z7447 u77 77),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z263,Z4183,(R Z7590 u83 83),Z263⟩,⟨Z1374,Z5259,Z1374,Z1374⟩,⟨Z2236,Z6542,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7158 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4390,(R (R Z7755 u55 55) u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5652,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2453,(R (R (R Z6760 u55 55) u74 74) u119 119),Z2453,Z2453⟩,⟨Z3495,(R Z7255 u74 74),Z3495,Z3495⟩⟩,⟨⟨Z767,Z4682,Z767,Z767⟩,⟨(R Z1763 u97 97),(R Z6058 u89 89),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2748,(R Z6896 u118 118),Z2748,Z2748⟩,⟨Z3741,Z7360,Z3741,Z3741⟩⟩,⟨⟨(R u21 Z1102 21),Z5058,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2058 112),(R (R Z6296 u77 77) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3075,(R (R (R Z7027 u55 55) u118 118) u119 119),Z3075,Z3075⟩,⟨Z3986,(R Z7472 u77 77),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z299,Z4231,(R (R (R (R Z7623 u55 55) u83 83) u118 118) u119 119),Z299⟩,⟨(R u32 Z1419 32),Z5312,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),Z6630,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3328,(R (R Z7183 u74 74) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z564 u67 67),Z4454,(R Z7788 u118 118),(R Z564 u67 67)⟩,⟨(R u32 Z1581 32),Z5743,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2483 112),(R (R Z6788 u77 77) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3553,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),Z3553,Z3553⟩⟩,⟨⟨Z894,Z4751,Z894,Z894⟩,⟨(R u100 Z1854 100),(R Z6126 u89 89),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2927 113),Z6922,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3794,(R (R Z7394 u55 55) u119 119),Z3794,Z3794⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5091,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2116,(R Z6342 u77 77),Z2116,Z2116⟩,⟨Z3107,(R Z7057 u89 89),Z3107,Z3107⟩,⟨Z4050,(R (R Z7494 u82 82) u83 83),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R (R Z7534 u82 82) u118 118),(R u65 Z31 65)⟩,⟨(R u96 Z1242 96),Z5173,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2170,(R Z6392 u82 82),Z2170,Z2170⟩,⟨Z3163,(R (R (R Z7091 u55 55) u82 82) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z377,Z4302,(R Z7704 u89 89),Z377⟩,⟨(R u21 Z1474 21),Z5455,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2352 48),(R (R Z6698 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3417,(R (R Z7208 u74 74) u82 82),Z3417,Z3417⟩⟩,⟨⟨Z634,Z4527,(R (R Z7839 u55 55) u119 119),Z634⟩,⟨(R u96 Z1645 96),Z5951,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R (R Z6835 u55 55) u89 89) u119 119),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3635,(R Z7311 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z1008,Z4908,Z1008,Z1008⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R (R Z6190 u74 74) u89 89),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2993,(R (R (R Z6955 u55 55) u82 82) u119 119),Z2993,Z2993⟩,⟨Z3863,(R (R Z7422 u77 77) u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4143,(R (R (R Z7562 u55 55) u82 82) u119 119),(R u100 Z186 100)⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨Z2214,(R Z6506 u89 89),Z2214,Z2214⟩,⟨Z3249,Z7131,Z3249,Z3249⟩⟩,⟨⟨Z471,Z4351,(R Z7730 u89 89),Z471⟩,⟨(R u32 Z1520 32),Z5537,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),(R (R Z6744 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,(R (R Z7241 u74 74) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4618,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6020,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2674 100),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3703,(R Z7343 u89 89),Z3703,Z3703⟩⟩,⟨⟨(R u21 Z1056 21),Z4971,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2010,(R Z6230 u74 74),Z2010,Z2010⟩,⟨Z3037,Z7002,Z3037,Z3037⟩,⟨Z3883,(R Z7451 u77 77),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4194,(R Z7595 u83 83),(R Z270 u2 2)⟩,⟨Z1383,Z5264,Z1383,Z1383⟩,⟨Z2240,(R (R Z6556 u55 55) u119 119),Z2240,Z2240⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7166 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z541,Z4402,(R (R Z7764 u55 55) u119 119),Z541⟩,⟨(R u96 Z1558 96),Z5686,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2460 48),(R Z6765 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3501,(R (R (R Z7261 u55 55) u74 74) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R Z773 u77 77),Z4702,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6076,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2756 u50 50),(R (R Z6903 u74 74) u82 82),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3760,Z7369,Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5064,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z6306 u77 77) u89 89),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3082,Z7036,Z3082,Z3082⟩,⟨Z3995,(R Z7476 u77 77),Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z310,Z4242,(R (R (R Z7628 u55 55) u83 83) u119 119),Z310⟩,⟨(R u32 Z1426 32),Z5350,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6642,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3337,(R Z7187 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z590,Z4470,Z7796,Z590⟩,⟨(R u96 Z1601 96),Z5749,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2500 49),(R (R Z6795 u82 82) u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3561,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4763,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1859 100),(R (R Z6153 u55 55) u119 119),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2946,(R (R Z6933 u77 77) u83 83),Z2946,Z2946⟩,⟨Z3827,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3827,Z3827⟩⟩,⟨⟨(R u32 Z1203 32),Z5104,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2131 u97 97),(R (R Z6349 u82 82) u83 83),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3120,Z7066,Z3120,Z3120⟩,⟨Z4058,(R (R Z7512 u82 82) u89 89),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4114,(R Z7538 u82 82),(R u65 Z68 65)⟩,⟨Z1255,Z5186,Z1255,Z1255⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6422 u83 83),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3182,(R (R Z7102 u83 83) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z385,Z4315,(R Z7715 u89 89),Z385⟩,⟨(R u21 Z1483 21),Z5478,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2362 48),(R Z6714 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3427,(R (R Z7212 u74 74) u82 82),Z3427,Z3427⟩⟩,⟨⟨(R Z643 u9 9),Z4535,(R (R Z7849 u55 55) u119 119),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),(R Z5970 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2626 u83 83) u119 119),(R (R Z6844 u55 55) u119 119),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3642,(R (R (R Z7316 u55 55) u82 82) u119 119),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4922,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1937,(R Z6206 u74 74),Z1937,Z1937⟩,⟨Z2997,(R (R Z6966 u83 83) u118 118),Z2997,Z2997⟩,⟨Z3869,(R (R Z7438 u77 77) u89 89),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4158,(R (R Z7579 u83 83) u89 89),(R u1 Z199 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5235,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2226,(R (R (R Z6518 u55 55) u89 89) u119 119),Z2226,Z2226⟩,⟨(R Z3259 u119 119),Z7135,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4363,Z7739,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5592,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2430 112),(R (R Z6749 u74 74) u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3462,(R (R Z7245 u74 74) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z737,Z4646,Z737,Z737⟩,⟨(R (R (R Z1735 u2 2) u36 36) u50 50),(R Z6036 u74 74),(R (R (R Z1735 u2 2) u36 36) u50 50),(R (R (R Z1735 u2 2) u36 36) u50 50)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z6880 u55 55) u119 119),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3708,(R (R Z7348 u89 89) u118 118),Z3708,Z3708⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4985,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2021,(R Z6276 u118 118),Z2021,Z2021⟩,⟨Z3046,Z7016,Z3046,Z3046⟩,⟨Z3919,(R (R Z7456 u77 77) u118 118),Z3919,Z3919⟩⟩⟩,⟨⟨⟨Z288,Z4202,(R Z7603 u83 83),Z288⟩,⟨(R (R Z1408 u83 83) u89 89),Z5280,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),Z6580,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3320,Z7170,Z3320,Z3320⟩⟩,⟨⟨Z548,Z4418,(R (R Z7778 u55 55) u119 119),Z548⟩,⟨Z1572,Z5704,Z1572,Z1572⟩,⟨(R u48 Z2469 48),Z6773,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,(R (R Z7273 u74 74) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4726,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6090,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R Z2865 u55 55),(R Z6908 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3764,Z7381,Z3764,Z3764⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5069,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2083,(R Z6314 u77 77),Z2083,Z2083⟩,⟨Z3093,(R (R Z7042 u74 74) u89 89),Z3093,Z3093⟩,⟨Z4018,(R (R Z7481 u77 77) u118 118),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z335,Z4255,(R Z7690 u89 89),Z335⟩,⟨(R u96 Z1440 96),Z5368,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,(R (R Z6660 u55 55) u119 119),Z2308,Z2308⟩,⟨Z3359,(R (R Z7192 u74 74) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R Z613 u74 74),Z4486,(R Z7824 u118 118),(R Z613 u74 74)⟩,⟨(R u96 Z1605 96),Z5837,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2508 113),(R Z6803 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,(R (R Z7296 u77 77) u89 89),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4775,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1865 100),Z6158,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2965,(R Z6939 u77 77),Z2965,Z2965⟩,⟨Z3831,(R (R (R Z7406 u77 77) u82 82) u118 118),Z3831,Z3831⟩⟩,⟨⟨(R u32 Z1212 32),Z5126,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2136,(R (R Z6358 u82 82) u89 89),Z2136,Z2136⟩,⟨Z3133,(R Z7072 u77 77),Z3133,Z3133⟩,⟨Z4070,(R (R (R Z7517 u82 82) u89 89) u118 118),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z4122,(R (R Z7552 u82 82) u118 118),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5195,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2198,(R (R (R Z6433 u55 55) u83 83) u119 119),Z2198,Z2198⟩,⟨(R Z3206 u118 118),(R Z7121 u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z392,Z4326,(R Z7720 u89 89),Z392⟩,⟨Z1489,Z5495,Z1489,Z1489⟩,⟨(R u48 Z2402 48),(R Z6726 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,(R (R Z7220 u74 74) u83 83),Z3434,Z3434⟩⟩,⟨⟨Z678,Z4543,Z678,Z678⟩,⟨(R u96 Z1653 96),(R Z5978 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z6854,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3651,(R (R Z7321 u83 83) u89 89),Z3651,Z3651⟩⟩,⟨⟨(R Z1040 u83 83),Z4932,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u101 Z1951 101),(R (R Z6216 u74 74) u118 118),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z3006,(R Z6985 u89 89),Z3006,Z3006⟩,⟨Z3875,(R (R Z7442 u77 77) u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4171,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨Z2231,(R Z6526 u89 89),Z2231,Z2231⟩,⟨Z3264,(R Z7153 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z518,Z4375,(R (R Z7750 u55 55) u119 119),Z518⟩,⟨(R u32 Z1534 32),Z5624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2434 112),(R Z6754 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R Z7251 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z743,Z4666,Z743,Z743⟩,⟨(R u100 Z1750 100),(R Z6045 u82 82),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2737,(R Z6886 u77 77),Z2737,Z2737⟩,⟨Z3719,Z7353,Z3719,Z3719⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5001,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u48 Z2038 48),Z6287,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3050,Z7020,Z3050,Z3050⟩,⟨Z3971,(R Z7468 u77 77),Z3971,Z3971⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4222,(R Z7615 u83 83),(R Z295 u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5304,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z6588 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3324,(R (R Z7177 u74 74) u89 89),Z3324,Z3324⟩⟩,⟨⟨(R Z559 u67 67),Z4438,(R (R Z7783 u55 55) u119 119),(R Z559 u67 67)⟩,⟨(R u32 Z1577 32),Z5720,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2475 112),(R (R Z6779 u77 77) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3521,(R (R Z7278 u74 74) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4734,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 Z1848 100),(R Z6104 u74 74),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R (R Z6913 u55 55) u74 74) u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3771,(R Z7389 u118 118),Z3771,Z3771⟩⟩,⟨⟨(R u21 Z1160 21),Z5073,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6330 u77 77) u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3101,(R Z7047 u74 74),Z3101,Z3101⟩,⟨Z4030,(R (R (R Z7485 u55 55) u77 77) u119 119),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4267,(R Z7694 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5432,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2332 101),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3380,(R (R (R Z7197 u74 74) u77 77) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z620,Z4498,(R (R Z7828 u55 55) u119 119),Z620⟩,⟨(R u32 Z1628 32),Z5862,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2514 113),(R Z6811 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R (R Z7302 u77 77) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z990,Z4814,Z990,Z990⟩,⟨(R u100 Z1869 100),(R Z6170 u74 74),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2978,(R Z6943 u77 77),Z2978,Z2978⟩,⟨Z3852,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3852,Z3852⟩⟩,⟨⟨(R u32 Z1219 32),Z5141,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2145,(R Z6374 u82 82),Z2145,Z2145⟩,⟨Z3147,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3147,Z3147⟩,⟨Z4078,(R (R Z7521 u82 82) u89 89),Z4078,Z4078⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4094,(R Z7528 u82 82),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1236 96),Z5146,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2162,(R (R Z6384 u82 82) u118 118),Z2162,Z2162⟩,⟨Z3156,(R Z7088 u82 82),Z3156,Z3156⟩⟩,⟨⟨Z354,Z4290,(R (R (R Z7701 u55 55) u89 89) u119 119),Z354⟩,⟨(R u96 Z1458 96),Z5449,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),(R (R Z6690 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z628,Z4522,(R Z7836 u118 118),Z628⟩,⟨(R u32 Z1642 32),Z5872,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2550 113),(R Z6829 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,(R (R Z7307 u82 82) u83 83),Z3620,Z3620⟩⟩,⟨⟨Z1001,Z4903,Z1001,Z1001⟩,⟨(R u101 Z1911 101),(R (R Z6182 u74 74) u83 83),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2990,(R Z6950 u82 82),Z2990,Z2990⟩,⟨Z3860,(R (R (R (R Z7419 u55 55) u77 77) u83 83) u119 119),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4134,(R (R Z7558 u82 82) u118 118),(R u100 Z182 100)⟩,⟨Z1316,Z5203,Z1316,Z1316⟩,⟨Z2209,(R Z6446 u83 83),Z2209,Z2209⟩,⟨Z3234,(R Z7126 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z405,Z4346,(R (R (R Z7727 u55 55) u89 89) u119 119),Z405⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5505,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2407 48),Z6738,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,(R (R Z7225 u74 74) u83 83),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u110 110),Z4594,(R (R (R Z719 u74 74) u77 77) u110 110),(R (R (R Z719 u74 74) u77 77) u110 110)⟩,⟨(R u96 Z1658 96),(R Z6012 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u100 Z2671 100),(R (R Z6870 u55 55) u119 119),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3697,(R (R (R Z7328 u55 55) u83 83) u119 119),Z3697,Z3697⟩⟩,⟨⟨(R u21 Z1050 21),Z4955,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z2003 u37 37) u55 55),(R Z6226 u74 74),(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,⟨Z3031,Z6994,Z3031,Z3031⟩,⟨Z3880,(R (R Z7448 u77 77) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z267,Z4186,(R (R Z7592 u83 83) u118 118),Z267⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨Z2237,(R Z6550 u118 118),Z2237,Z2237⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7159 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4391,(R (R (R Z7759 u55 55) u118 118) u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5658,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2456 48),(R Z6761 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,(R Z7258 u74 74),Z3496,Z3496⟩⟩,⟨⟨Z768,Z4686,Z768,Z768⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨Z2749,(R (R Z6897 u55 55) u119 119),Z2749,Z2749⟩,⟨Z3756,(R (R Z7366 u55 55) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R u21 Z1105 21),Z5060,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R (R Z6298 u77 77) u83 83),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3077,(R Z7028 u118 118),Z3077,Z3077⟩,⟨Z3990,(R Z7473 u77 77),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z300,Z4234,(R (R Z7625 u83 83) u118 118),Z300⟩,⟨(R u32 Z1420 32),Z5332,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z6636 u118 118),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3331,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z565,Z4458,(R (R Z7791 u55 55) u119 119),Z565⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2484 112),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3555,(R (R Z7284 u74 74) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4753,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u100 Z1856 100),Z6130,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2930 113),(R Z6927 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3799,Z7395,Z3799,Z3799⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5095,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2119,(R Z6344 u77 77),Z2119,Z2119⟩,⟨Z3108,Z7058,Z3108,Z3108⟩,⟨Z4051,(R (R (R Z7496 u82 82) u83 83) u118 118),Z4051,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4106,(R (R (R Z7535 u55 55) u82 82) u119 119),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u96 Z1244 96),Z5183,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2176,(R Z6393 u82 82),Z2176,Z2176⟩,⟨Z3175,(R Z7092 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z378,Z4306,(R Z7712 u89 89),Z378⟩,⟨(R u21 Z1477 21),Z5459,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2359 48),(R (R Z6700 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3418,(R (R Z7209 u74 74) u82 82),Z3418,Z3418⟩⟩,⟨⟨Z638,Z4530,(R (R (R Z7843 u55 55) u118 118) u119 119),Z638⟩,⟨(R u96 Z1646 96),Z5956,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2603 113),(R Z6836 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,(R Z7313 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z1010,Z4910,Z1010,Z1010⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R (R Z6192 u74 74) u89 89),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2994,(R Z6956 u82 82),Z2994,Z2994⟩,⟨Z3864,(R (R Z7434 u77 77) u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4146,(R (R (R Z7563 u55 55) u82 82) u119 119),(R u100 Z187 100)⟩,⟨Z1333,Z5217,Z1333,Z1333⟩,⟨Z2217,(R Z6512 u89 89),Z2217,Z2217⟩,⟨Z3250,(R Z7132 u118 118),Z3250,Z3250⟩⟩,⟨⟨Z472,Z4355,(R Z7736 u118 118),Z472⟩,⟨(R u32 Z1521 32),Z5583,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),Z6745,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R (R Z7242 u74 74) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z724,Z4626,Z724,Z724⟩,⟨Z1712,Z6026,Z1712,Z1712⟩,⟨Z2676,(R Z6875 u118 118),Z2676,Z2676⟩,⟨Z3704,(R Z7344 u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1057 21),Z4979,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z2014 101),(R Z6232 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3042,(R Z7004 u118 118),Z3042,Z3042⟩,⟨Z3884,(R Z7452 u77 77),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4195,(R Z7598 u83 83),(R Z272 u2 2)⟩,⟨Z1385,Z5265,Z1385,Z1385⟩,⟨Z2241,Z6558,Z2241,Z2241⟩,⟨Z3317,(R (R Z7167 u55 55) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z542,Z4406,(R (R Z7765 u55 55) u119 119),Z542⟩,⟨(R u96 Z1559 96),Z5692,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2461 48),(R Z6766 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R Z7262 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R Z774 u77 77),Z4703,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u100 Z1796 100),(R Z6081 u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2757 u50 50),(R (R Z6904 u74 74) u83 83),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3761,(R Z7378 u118 118),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5066,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2071 112),(R (R Z6307 u77 77) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3086,(R (R Z7038 u74 74) u77 77),Z3086,Z3086⟩,⟨Z3998,(R Z7478 u77 77),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z320,Z4246,(R (R (R Z7629 u55 55) u83 83) u119 119),Z320⟩,⟨(R u32 Z1430 32),Z5357,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6646,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3339,(R (R (R Z7188 u74 74) u77 77) u82 82),Z3339,Z3339⟩⟩,⟨⟨Z591,Z4471,(R Z7818 u118 118),Z591⟩,⟨(R u96 Z1602 96),Z5813,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6796 u82 82),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3564,(R (R (R Z7289 u55 55) u74 74) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4769,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u100 Z1860 100),(R (R Z6154 u55 55) u119 119),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2958,(R (R Z6935 u77 77) u89 89),Z2958,Z2958⟩,⟨Z3828,(R (R Z7401 u77 77) u82 82),Z3828,Z3828⟩⟩,⟨⟨(R u32 Z1206 32),Z5116,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2133 u97 97),(R (R Z6350 u82 82) u83 83),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3121,(R (R Z7068 u77 77) u82 82),Z3121,Z3121⟩,⟨Z4062,(R (R Z7513 u82 82) u89 89),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4115,(R (R Z7547 u82 82) u118 118),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5189,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6425 u83 83),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3184,(R (R (R Z7103 u55 55) u83 83) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z386,Z4318,(R Z7716 u89 89),Z386⟩,⟨(R u21 Z1484 21),Z5480,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2363 48),Z6721,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3430,(R (R Z7213 u74 74) u82 82),Z3430,Z3430⟩⟩,⟨⟨(R Z644 u9 9),Z4538,(R (R Z7850 u55 55) u119 119),(R Z644 u9 9)⟩,⟨(R u96 Z1650 96),(R Z5973 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2628,Z6845,Z2628,Z2628⟩,⟨Z3644,(R Z7317 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4923,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1943,(R Z6210 u74 74),Z1943,Z1943⟩,⟨Z2998,(R Z6970 u83 83),Z2998,Z2998⟩,⟨Z3870,(R (R (R Z7439 u77 77) u89 89) u118 118),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4162,(R (R Z7581 u83 83) u89 89),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5236,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2227,(R (R (R Z6520 u55 55) u89 89) u119 119),Z2227,Z2227⟩,⟨Z3260,Z7136,Z3260,Z3260⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4366,Z7740,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5597,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2431 112),(R (R Z6750 u74 74) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3463,(R (R Z7246 u74 74) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z738,Z4650,Z738,Z738⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),Z6038,(R (R (R Z1736 u2 2) u36 36) u50 50),(R (R (R Z1736 u2 2) u36 36) u50 50)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6882,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3710,(R (R (R Z7349 u55 55) u89 89) u119 119),Z3710,Z3710⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4987,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z2028 u119 119),(R (R Z6278 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3047,(R Z7017 u118 118),Z3047,Z3047⟩,⟨Z3923,(R (R (R Z7457 u55 55) u77 77) u119 119),Z3923,Z3923⟩⟩⟩,⟨⟨⟨Z289,Z4206,(R Z7604 u83 83),Z289⟩,⟨(R Z1409 u89 89),Z5293,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6582 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R (R Z7173 u74 74) u77 77),Z3321,Z3321⟩⟩,⟨⟨Z550,Z4422,Z7779,Z550⟩,⟨(R u32 Z1573 32),Z5705,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2471 48),Z6776,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,(R (R (R Z7274 u55 55) u74 74) u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4730,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1845 100),Z6094,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2866,(R Z6910 u74 74),Z2866,Z2866⟩,⟨Z3765,(R Z7383 u118 118),Z3765,Z3765⟩⟩,⟨⟨Z1148,Z5070,Z1148,Z1148⟩,⟨Z2084,(R Z6322 u77 77),Z2084,Z2084⟩,⟨Z3094,(R Z7043 u74 74),Z3094,Z3094⟩,⟨Z4022,(R (R Z7482 u77 77) u118 118),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z336,Z4258,(R Z7691 u89 89),Z336⟩,⟨(R u96 Z1444 96),Z5414,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,Z6664,Z2314,Z2314⟩,⟨Z3372,(R (R Z7193 u74 74) u77 77),Z3372,Z3372⟩⟩,⟨⟨(R Z614 u74 74),Z4487,(R Z7825 u118 118),(R Z614 u74 74)⟩,⟨(R u96 Z1606 96),Z5849,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2510 113),(R Z6804 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R Z7297 u77 77),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4779,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1866 100),Z6162,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6940 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3832,(R (R (R (R Z7407 u55 55) u77 77) u82 82) u119 119),Z3832,Z3832⟩⟩,⟨⟨(R u32 Z1215 32),Z5127,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2140,(R (R Z6360 u82 82) u89 89),Z2140,Z2140⟩,⟨Z3134,(R Z7075 u77 77),Z3134,Z3134⟩,⟨Z4071,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4123,(R (R (R Z7553 u55 55) u82 82) u119 119),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1307,Z5196,Z1307,Z1307⟩,⟨Z2200,(R (R (R Z6434 u55 55) u83 83) u119 119),Z2200,Z2200⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7122 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z398,Z4327,(R Z7721 u89 89),Z398⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5497,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2403 48),(R Z6733 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,(R (R Z7221 u74 74) u83 83),Z3436,Z3436⟩⟩,⟨⟨Z680,Z4547,Z680,Z680⟩,⟨(R u96 Z1654 96),(R Z5986 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u100 Z2662 100),Z6855,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3672,(R Z7323 u83 83),Z3672,Z3672⟩⟩,⟨⟨(R Z1041 u82 82),Z4939,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1954 101),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z3009,(R Z6986 u89 89),Z3009,Z3009⟩,⟨Z3876,(R (R Z7443 u77 77) u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z247,Z4178,(R (R Z7585 u83 83) u89 89),Z247⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨Z2232,(R Z6528 u89 89),Z2232,Z2232⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7154 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z519,Z4378,Z7751,Z519⟩,⟨(R u32 Z1535 32),Z5633,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2435 112),(R Z6755 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,(R (R Z7252 u74 74) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z747,Z4670,Z747,Z747⟩,⟨(R u100 Z1752 100),(R Z6046 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2742,(R Z6887 u82 82),Z2742,Z2742⟩,⟨Z3721,Z7355,Z3721,Z3721⟩⟩,⟨⟨Z1095,Z5007,Z1095,Z1095⟩,⟨(R u48 Z2039 48),Z6288,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3051,(R Z7022 u118 118),Z3051,Z3051⟩,⟨Z3974,(R (R Z7469 u77 77) u118 118),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4223,(R Z7616 u83 83),(R Z296 u69 69)⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨(R u112 Z2269 112),Z6590,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3325,(R Z7178 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R Z560 u67 67),Z4442,Z7784,(R Z560 u67 67)⟩,⟨(R u32 Z1578 32),Z5727,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3522,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3522,Z3522⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4736,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1851 100),(R Z6110 u77 77),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2892 u118 118),(R Z6914 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3773,(R Z7390 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5075,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z6334 u55 55) u77 77) u119 119),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3103,(R (R Z7048 u74 74) u118 118),Z3103,Z3103⟩,⟨Z4034,(R (R (R Z7490 u82 82) u83 83) u89 89),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4270,(R Z7695 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),Z5436,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2333,(R Z6680 u118 118),Z2333,Z2333⟩,⟨Z3385,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z621,Z4502,(R (R Z7829 u55 55) u119 119),Z621⟩,⟨(R u32 Z1629 32),Z5865,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2515 113),(R Z6812 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R (R (R Z7303 u55 55) u77 77) u119 119),Z3616,Z3616⟩⟩,⟨⟨Z991,Z4818,Z991,Z991⟩,⟨(R u100 Z1870 100),(R (R Z6174 u74 74) u77 77),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2984,(R Z6944 u77 77),Z2984,Z2984⟩,⟨Z3854,(R (R Z7413 u77 77) u83 83),Z3854,Z3854⟩⟩,⟨⟨(R u32 Z1221 32),Z5142,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,(R Z6378 u82 82),Z2146,Z2146⟩,⟨Z3152,(R Z7081 u77 77),Z3152,Z3152⟩,⟨Z4079,(R Z7522 u82 82),Z4079,Z4079⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R Z7532 u82 82),(R u65 Z21 65)⟩,⟨(R u96 Z1238 96),Z5147,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2164,(R (R (R Z6388 u55 55) u82 82) u119 119),Z2164,Z2164⟩,⟨Z3157,(R Z7089 u82 82),Z3157,Z3157⟩⟩,⟨⟨Z356,Z4294,(R Z7702 u89 89),Z356⟩,⟨Z1466,Z5450,Z1466,Z1466⟩,⟨(R u48 Z2350 48),(R (R Z6692 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R (R Z7205 u74 74) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z632,Z4523,(R (R Z7837 u55 55) u119 119),Z632⟩,⟨(R u96 Z1643 96),(R Z5887 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2551 113),(R Z6832 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,(R (R Z7309 u82 82) u89 89),Z3632,Z3632⟩⟩,⟨⟨Z1002,Z4904,Z1002,Z1002⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z6183 u74 74) u83 83),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2991,(R Z6953 u82 82),Z2991,Z2991⟩,⟨Z3861,(R (R Z7420 u77 77) u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z184,Z4138,(R (R Z7559 u82 82) u118 118),Z184⟩,⟨Z1317,Z5208,Z1317,Z1317⟩,⟨Z2211,(R Z6494 u89 89),Z2211,Z2211⟩,⟨(R Z3235 u55 55),Z7128,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z4347,(R (R (R Z7728 u55 55) u89 89) u119 119),(R u65 Z447 65)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5506,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2408 48),Z6739,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3447,(R (R Z7238 u74 74) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u110 110),Z4598,(R (R (R Z720 u74 74) u77 77) u110 110),(R (R (R Z720 u74 74) u77 77) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6014 u55 55) u119 119),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2672,Z6872,Z2672,Z2672⟩,⟨Z3699,(R Z7329 u83 83),Z3699,Z3699⟩⟩,⟨⟨(R u21 Z1051 21),Z4959,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z2004 101),(R Z6227 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3032,(R Z6996 u118 118),Z3032,Z3032⟩,⟨Z3881,(R (R (R Z7449 u55 55) u77 77) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4187,(R (R (R Z7593 u55 55) u83 83) u119 119),(R Z268 u2 2)⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨Z2238,(R Z6552 u118 118),Z2238,Z2238⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4394,(R Z7760 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5662,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R Z6762 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,(R Z7259 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R Z771 u77 77),Z4690,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z6066,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2750,(R Z6901 u74 74),Z2750,Z2750⟩,⟨Z3758,Z7367,Z3758,Z3758⟩⟩,⟨⟨Z1114,Z5061,Z1114,Z1114⟩,⟨(R u112 Z2064 112),(R (R Z6300 u77 77) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3078,(R Z7029 u118 118),Z3078,Z3078⟩,⟨Z3991,(R (R Z7474 u77 77) u118 118),Z3991,Z3991⟩⟩⟩,⟨⟨⟨Z308,Z4235,(R (R Z7626 u83 83) u118 118),Z308⟩,⟨(R u32 Z1424 32),Z5343,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2280 112),(R (R Z6638 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3333,(R Z7185 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z567,Z4462,(R (R Z7792 u55 55) u119 119),Z567⟩,⟨(R u96 Z1599 96),Z5745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2485 112),(R Z6792 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3559,(R (R Z7286 u74 74) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4755,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1857 100),Z6134,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2933 113),Z6929,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3813,Z7397,Z3813,Z3813⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5097,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2122,(R Z6346 u77 77),Z2122,Z2122⟩,⟨Z3109,Z7061,Z3109,Z3109⟩,⟨Z4054,(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4110,(R Z7536 u82 82),(R u65 Z62 65)⟩,⟨(R u96 Z1245 96),Z5184,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2183 u110 110),(R Z6398 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3180,(R Z7093 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z379,Z4310,(R (R Z7713 u89 89) u118 118),Z379⟩,⟨Z1478,Z5462,Z1478,Z1478⟩,⟨(R u48 Z2360 48),Z6710,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3420,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z639 u9 9),Z4531,(R (R (R Z7845 u55 55) u118 118) u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1647 96),(R Z5962 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2604 113),(R Z6837 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R Z7314 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z1014,Z4916,Z1014,Z1014⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z6194 u74 74),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2995,(R Z6957 u82 82),Z2995,Z2995⟩,⟨Z3866,(R (R Z7435 u77 77) u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4147,(R Z7564 u82 82),(R Z188 u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5222,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2218,(R (R Z6514 u89 89) u118 118),Z2218,Z2218⟩,⟨Z3256,(R (R Z7133 u55 55) u119 119),Z3256,Z3256⟩⟩,⟨⟨Z475,Z4358,(R (R Z7737 u55 55) u119 119),Z475⟩,⟨(R u32 Z1522 32),Z5586,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),Z6746,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z735,Z4627,Z735,Z735⟩,⟨(R (R Z1733 u36 36) u50 50),Z6030,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,⟨Z2681,(R (R Z6878 u55 55) u119 119),Z2681,Z2681⟩,⟨Z3706,(R Z7346 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1058 21),Z4980,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z2016 101),(R Z6234 u77 77),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3043,(R (R Z7005 u55 55) u119 119),Z3043,Z3043⟩,⟨Z3885,(R Z7454 u77 77),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z286,Z4198,(R (R Z7600 u83 83) u118 118),Z286⟩,⟨Z1396,Z5266,Z1396,Z1396⟩,⟨Z2242,Z6566,Z2242,Z2242⟩,⟨Z3318,(R (R Z7168 u55 55) u119 119),Z3318,Z3318⟩⟩,⟨⟨Z544,Z4410,Z7767,Z544⟩,⟨(R u96 Z1560 96),Z5697,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2466 48),(R Z6768 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3505,(R Z7263 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z775,Z4706,Z775,Z775⟩,⟨(R u100 Z1799 100),(R Z6084 u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2759 u50 50),(R (R Z6906 u74 74) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3762,(R (R Z7379 u55 55) u119 119),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5067,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z6308 u77 77) u89 89),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3087,(R (R Z7039 u74 74) u82 82),Z3087,Z3087⟩,⟨Z4002,(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4250,(R Z7630 u83 83),(R Z326 u3 3)⟩,⟨(R u32 Z1431 32),Z5361,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),Z6648,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3351,(R (R (R Z7189 u74 74) u77 77) u83 83),Z3351,Z3351⟩⟩,⟨⟨Z600,Z4478,(R (R Z7819 u55 55) u119 119),Z600⟩,⟨(R u96 Z1603 96),Z5816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2506 113),(R Z6799 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R (R Z7293 u77 77) u82 82),Z3566,Z3566⟩⟩,⟨⟨Z941,Z4770,Z941,Z941⟩,⟨(R u100 Z1863 100),(R (R Z6155 u55 55) u119 119),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2959,(R Z6936 u77 77),Z2959,Z2959⟩,⟨Z3829,(R (R Z7402 u77 77) u82 82),Z3829,Z3829⟩⟩,⟨⟨(R u32 Z1209 32),Z5120,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2134 u97 97),(R (R Z6351 u82 82) u83 83),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3127 u57 57),(R (R Z7069 u77 77) u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z4063,(R (R Z7515 u82 82) u89 89),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4118,(R (R (R Z7548 u55 55) u82 82) u119 119),Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5192,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R Z6426 u83 83),Z2189,Z2189⟩,⟨Z3191,(R Z7105 u83 83),Z3191,Z3191⟩⟩,⟨⟨Z389,Z4319,(R (R Z7718 u89 89) u118 118),Z389⟩,⟨Z1485,Z5491,Z1485,Z1485⟩,⟨(R u48 Z2364 48),Z6724,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z671,Z4539,(R (R Z7851 u55 55) u119 119),Z671⟩,⟨(R u96 Z1651 96),(R Z5974 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2646,Z6847,Z2646,Z2646⟩,⟨Z3647,(R Z7318 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4924,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1946 u37 37),(R Z6212 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2999,(R Z6982 u89 89),Z2999,Z2999⟩,⟨Z3873,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4166,(R (R Z7582 u83 83) u89 89),(R u1 Z205 1)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5240,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2229,(R Z6522 u89 89),Z2229,Z2229⟩,⟨(R Z3261 u119 119),(R (R Z7141 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4370,Z7748,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z5601,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2432 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R Z7248 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z739,Z4658,Z739,Z739⟩,⟨(R (R Z1737 u2 2) u50 50),Z6040,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z6883,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3715,(R Z7350 u89 89),Z3715,Z3715⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4989,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2030,(R (R Z6280 u55 55) u119 119),Z2030,Z2030⟩,⟨Z3048,(R (R Z7018 u55 55) u119 119),Z3048,Z3048⟩,⟨Z3927,(R Z7458 u77 77),Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z293,Z4210,(R (R Z7613 u83 83) u118 118),Z293⟩,⟨(R (R Z1410 u83 83) u89 89),Z5298,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6584 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,(R (R Z7174 u74 74) u82 82),Z3322,Z3322⟩⟩,⟨⟨Z551,Z4426,Z7781,Z551⟩,⟨(R u32 Z1575 32),Z5706,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2473 112),Z6777,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3517,(R Z7275 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4731,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1846 100),Z6098,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2885,(R Z6911 u74 74),Z2885,Z2885⟩,⟨Z3767,(R (R Z7384 u55 55) u119 119),Z3767,Z3767⟩⟩,⟨⟨(R u21 Z1149 21),Z5071,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2105 u9 9),(R Z6324 u77 77),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3098,(R Z7044 u74 74),Z3098,Z3098⟩,⟨Z4026,(R (R (R Z7483 u55 55) u77 77) u119 119),Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z346,Z4262,(R (R Z7692 u89 89) u118 118),Z346⟩,⟨(R u96 Z1445 96),Z5417,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2316 u37 37),Z6668,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3375,(R (R Z7195 u74 74) u77 77),Z3375,Z3375⟩⟩,⟨⟨Z616,Z4490,(R Z7826 u118 118),Z616⟩,⟨(R u96 Z1607 96),Z5852,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2511 113),(R Z6805 u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7298 u77 77),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4785,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1867 100),Z6164,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6941 u77 77) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3842,(R (R Z7408 u77 77) u82 82),Z3842,Z3842⟩⟩,⟨⟨(R u32 Z1216 32),Z5133,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2143,(R Z6362 u82 82),Z2143,Z2143⟩,⟨Z3135,(R Z7076 u77 77),Z3135,Z3135⟩,⟨Z4074,(R (R Z7519 u82 82) u89 89),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4126,(R Z7555 u82 82),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨Z1309,Z5197,Z1309,Z1309⟩,⟨Z2203,(R (R (R Z6436 u55 55) u83 83) u119 119),Z2203,Z2203⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7123 u89 89) u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z401,Z4335,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),Z401⟩,⟨(R (R Z1514 u85 85) u89 89),Z5501,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R Z6734 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z694,Z4550,Z694,Z694⟩,⟨(R u96 Z1655 96),Z6002,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u100 Z2664 100),Z6863,(R u100 Z2664 100),(R u100 Z2664 100)⟩,⟨Z3675,(R Z7325 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1044 21),Z4940,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1957 101),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3018,(R (R Z6987 u89 89) u118 118),Z3018,Z3018⟩,⟨Z3877,(R Z7444 u77 77),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z261,Z4179,(R (R Z7586 u83 83) u89 89),Z261⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2233,(R Z6530 u89 89),Z2233,Z2233⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7155,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z522,Z4379,Z7753,Z522⟩,⟨(R u96 Z1546 96),Z5636,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2436 112),(R Z6758 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3491,(R (R (R Z7253 u55 55) u74 74) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z748,Z4674,Z748,Z748⟩,⟨(R u100 Z1753 100),(R Z6048 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2743,(R Z6890 u89 89),Z2743,Z2743⟩,⟨Z3733,(R (R Z7358 u55 55) u119 119),Z3733,Z3733⟩⟩,⟨⟨(R u21 Z1096 21),Z5053,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2044 48),(R (R Z6294 u77 77) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3052,(R (R Z7023 u55 55) u119 119),Z3052,Z3052⟩,⟨Z3982,(R (R (R Z7470 u55 55) u77 77) u119 119),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4226,(R Z7617 u83 83),(R Z297 u69 69)⟩,⟨(R u32 Z1414 32),Z5306,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6594,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3326,(R Z7179 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z562 u67 67),Z4446,Z7786,(R Z562 u67 67)⟩,⟨(R u32 Z1579 32),Z5733,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2481 112),(R Z6783 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3524,(R Z7280 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4737,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1852 100),(R Z6112 u77 77),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2921 113),(R Z6917 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3774,(R (R Z7392 u55 55) u119 119),Z3774,Z3774⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5083,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2110,(R (R (R Z6336 u55 55) u77 77) u119 119),Z2110,Z2110⟩,⟨Z3104,(R (R (R Z7049 u55 55) u74 74) u119 119),Z3104,Z3104⟩,⟨Z4038,(R (R Z7491 u82 82) u83 83),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4278,(R Z7696 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1452 96),Z5440,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2335 101),(R Z6682 u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3393,(R (R Z7199 u74 74) u77 77),Z3393,Z3393⟩⟩,⟨⟨Z622,Z4506,Z7831,Z622⟩,⟨(R u32 Z1630 32),Z5868,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2517 113),(R (R (R Z6814 u55 55) u83 83) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R Z7304 u77 77),Z3617,Z3617⟩⟩,⟨⟨Z992,Z4848,Z992,Z992⟩,⟨(R u101 Z1899 101),(R (R Z6176 u74 74) u77 77),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2985,(R (R Z6946 u82 82) u83 83),Z2985,Z2985⟩,⟨Z3857,(R (R Z7414 u77 77) u83 83),Z3857,Z3857⟩⟩,⟨⟨(R u96 Z1229 96),Z5143,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,(R Z6379 u82 82),Z2156,Z2156⟩,⟨Z3153,(R (R Z7082 u82 82) u83 83),Z3153,Z3153⟩,⟨Z4086,(R Z7524 u82 82),Z4086,Z4086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R Z7533 u82 82),(R u65 Z22 65)⟩,⟨(R u96 Z1241 96),Z5160,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2165,(R Z6390 u82 82),Z2165,Z2165⟩,⟨Z3158,(R (R Z7090 u82 82) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z359,Z4298,(R Z7703 u89 89),Z359⟩,⟨(R u21 Z1471 21),Z5453,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2351 48),(R (R Z6696 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R (R Z7206 u74 74) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z633,Z4526,(R (R Z7838 u55 55) u119 119),Z633⟩,⟨(R u96 Z1644 96),Z5930,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2556 113),(R Z6833 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R Z7310 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z1005,Z4906,Z1005,Z1005⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z6184 u74 74) u83 83),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2992,(R (R Z6954 u82 82) u118 118),Z2992,Z2992⟩,⟨Z3862,(R (R Z7421 u77 77) u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4142,(R (R (R Z7561 u55 55) u82 82) u119 119),(R u100 Z185 100)⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨Z2212,(R Z6498 u89 89),Z2212,Z2212⟩,⟨(R Z3236 u55 55),Z7130,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4350,(R (R (R Z7729 u55 55) u89 89) u119 119),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨Z1519,Z5508,Z1519,Z1519⟩,⟨(R u48 Z2409 48),Z6742,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R (R Z7239 u74 74) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4606,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6018,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2673 100),Z6873,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3701,(R Z7330 u83 83),Z3701,Z3701⟩⟩,⟨⟨(R u21 Z1052 21),Z4962,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 Z2007 101),(R Z6228 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3035,(R (R Z6997 u55 55) u119 119),Z3035,Z3035⟩,⟨Z3882,(R Z7450 u77 77),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4190,(R Z7594 u83 83),(R Z269 u2 2)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨Z2239,(R (R Z6554 u55 55) u119 119),Z2239,Z2239⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7164 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z539,Z4398,(R (R Z7763 u55 55) u119 119),Z539⟩,⟨(R u96 Z1557 96),Z5679,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2459 48),(R Z6763 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3500,(R (R Z7260 u74 74) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R Z772 u77 77),Z4698,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z6074,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2754,(R (R Z6902 u74 74) u77 77),Z2754,Z2754⟩,⟨Z3759,Z7368,Z3759,Z3759⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5062,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z6305 u77 77) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3080,(R (R Z7032 u55 55) u119 119),Z3080,Z3080⟩,⟨Z3994,(R (R (R Z7475 u55 55) u77 77) u119 119),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z309,Z4238,(R (R (R Z7627 u55 55) u83 83) u119 119),Z309⟩,⟨(R u32 Z1425 32),Z5345,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),(R (R Z6640 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3335,(R Z7186 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z588,Z4466,(R (R Z7793 u55 55) u119 119),Z588⟩,⟨(R u96 Z1600 96),Z5746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6793 u82 82) u83 83),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3560,(R (R (R Z7287 u55 55) u74 74) u119 119),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4757,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1858 100),Z6142,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2936 113),(R (R Z6932 u77 77) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3823,(R (R (R Z7398 u77 77) u82 82) u83 83),Z3823,Z3823⟩⟩,⟨⟨Z1201,Z5100,Z1201,Z1201⟩,⟨(R Z2130 u97 97),(R Z6348 u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3115,(R (R Z7064 u55 55) u119 119),Z3115,Z3115⟩,⟨Z4055,(R (R Z7499 u82 82) u83 83),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4111,(R Z7537 u82 82),(R u65 Z65 65)⟩,⟨(R u96 Z1247 96),Z5185,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6400 u82 82),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3181,(R Z7101 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z380,Z4314,(R (R (R Z7714 u55 55) u89 89) u119 119),Z380⟩,⟨(R u21 Z1480 21),Z5475,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2361 48),Z6712,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R Z640 u9 9),Z4534,(R Z7848 u118 118),(R Z640 u9 9)⟩,⟨(R u96 Z1648 96),(R Z5964 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2615 113),(R Z6843 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3641,(R (R Z7315 u82 82) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z1015,Z4921,Z1015,Z1015⟩,⟨Z1924,(R Z6198 u74 74),Z1924,Z1924⟩,⟨Z2996,(R (R Z6960 u83 83) u89 89),Z2996,Z2996⟩,⟨Z3868,(R (R Z7437 u77 77) u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4154,(R (R Z7578 u83 83) u89 89),(R u1 Z195 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5224,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2223,(R (R Z6516 u89 89) u118 118),Z2223,Z2223⟩,⟨(R Z3258 u119 119),Z7134,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z478,Z4359,Z7738,Z478⟩,⟨(R u32 Z1523 32),Z5587,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),(R Z6748 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3460,(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z736,Z4634,Z736,Z736⟩,⟨(R (R Z1734 u2 2) u36 36),(R Z6035 u74 74),(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨(R u49 Z2686 49),(R (R Z6879 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3707,(R Z7347 u89 89),Z3707,Z3707⟩⟩,⟨⟨(R u21 Z1062 21),Z4982,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u101 Z2018 101),(R Z6237 u82 82),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3044,Z7008,Z3044,Z3044⟩,⟨Z3886,(R Z7455 u77 77),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z287,Z4199,(R (R (R Z7601 u55 55) u83 83) u119 119),Z287⟩,⟨(R (R Z1407 u83 83) u89 89),Z5267,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2243 48),Z6574,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R (R Z7169 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z545,Z4414,(R Z7777 u118 118),Z545⟩,⟨(R u96 Z1561 96),Z5701,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2467 48),Z6772,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,(R Z7264 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z777,Z4718,Z777,Z777⟩,⟨Z1808,(R (R Z6086 u55 55) u119 119),Z1808,Z1808⟩,⟨Z2853,(R Z6907 u74 74),Z2853,Z2853⟩,⟨Z3763,Z7380,Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5068,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6310 u77 77),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3088,(R (R Z7040 u74 74) u83 83),Z3088,Z3088⟩,⟨Z4006,(R (R Z7480 u77 77) u118 118),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z334,Z4254,(R Z7688 u89 89),Z334⟩,⟨(R u32 Z1432 32),Z5362,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,(R Z6656 u118 118),Z2295,Z2295⟩,⟨Z3352,(R (R (R Z7191 u74 74) u77 77) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z601,Z4482,(R (R (R Z7823 u55 55) u118 118) u119 119),Z601⟩,⟨(R u96 Z1604 96),Z5834,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z6802 u55 55) u82 82) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R (R Z7294 u77 77) u83 83),Z3572,Z3572⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4773,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u100 Z1864 100),(R (R Z6156 u55 55) u119 119),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2962,(R Z6937 u77 77),Z2962,Z2962⟩,⟨Z3830,(R (R Z7404 u77 77) u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u32 Z1210 32),Z5122,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2135 u97 97),(R (R Z6352 u82 82) u83 83),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3130 u57 57),(R (R Z7071 u77 77) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z4066,(R (R Z7516 u82 82) u89 89),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4119,(R Z7549 u82 82),Z158⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5194,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2191,(R Z6428 u83 83),Z2191,Z2191⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7118 u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z391,Z4322,(R (R (R Z7719 u55 55) u89 89) u119 119),Z391⟩,⟨(R u21 Z1486 21),Z5492,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3433,(R (R Z7217 u74 74) u83 83),Z3433,Z3433⟩⟩,⟨⟨Z676,Z4542,Z676,Z676⟩,⟨(R u96 Z1652 96),(R Z5977 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R Z6852 u55 55) u119 119),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3649,(R Z7319 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4926,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1950,(R (R Z6214 u74 74) u118 118),Z1950,Z1950⟩,⟨Z3005,(R Z6983 u89 89),Z3005,Z3005⟩,⟨Z3874,(R (R Z7441 u77 77) u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4167,(R (R (R Z7583 u83 83) u89 89) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5241,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2230,(R Z6525 u89 89),Z2230,Z2230⟩,⟨(R Z3262 u119 119),Z7152,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z512,Z4374,(R Z7749 u118 118),Z512⟩,⟨(R u32 Z1533 32),Z5603,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2433 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R Z7250 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z740,Z4662,Z740,Z740⟩,⟨(R u100 Z1749 100),(R Z6042 u77 77),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2736,(R Z6884 u74 74),Z2736,Z2736⟩,⟨Z3716,(R Z7351 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4996,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2032 48),Z6285,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3049,Z7019,Z3049,Z3049⟩,⟨Z3931,(R Z7460 u77 77),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4211,(R (R (R Z7614 u55 55) u83 83) u119 119),(R Z294 u69 69)⟩,⟨(R Z1411 u83 83),Z5303,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2255 48),(R (R Z6586 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,(R (R Z7175 u74 74) u83 83),Z3323,Z3323⟩⟩,⟨⟨Z557,Z4434,(R Z7782 u118 118),Z557⟩,⟨(R u32 Z1576 32),Z5707,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2474 112),Z6778,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3519,(R Z7277 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4733,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1847 100),(R Z6102 u74 74),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6912 u74 74) u118 118),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3769,Z7386,Z3769,Z3769⟩⟩,⟨⟨(R u21 Z1151 21),Z5072,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6328 u77 77),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3099,(R Z7046 u74 74),Z3099,Z3099⟩,⟨Z4027,(R (R (R Z7484 u55 55) u77 77) u119 119),Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4266,(R (R (R Z7693 u55 55) u89 89) u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),Z5428,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2319 u37 37),Z6670,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3378,(R (R Z7196 u74 74) u77 77),Z3378,Z3378⟩⟩,⟨⟨(R Z617 u74 74),Z4494,(R (R Z7827 u55 55) u119 119),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),Z5859,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2512 113),(R (R Z6807 u83 83) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R Z7301 u77 77),Z3614,Z3614⟩⟩,⟨⟨Z989,Z4791,Z989,Z989⟩,⟨(R u100 Z1868 100),Z6166,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6942 u55 55) u77 77) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3847,(R (R Z7410 u77 77) u82 82),Z3847,Z3847⟩⟩,⟨⟨(R u32 Z1218 32),Z5137,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2144,(R Z6366 u82 82),Z2144,Z2144⟩,⟨Z3141,(R (R Z7077 u77 77) u118 118),Z3141,Z3141⟩,⟨Z4075,(R (R Z7520 u82 82) u89 89),Z4075,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z4130,(R Z7556 u82 82),Z178⟩,⟨Z1312,Z5200,Z1312,Z1312⟩,⟨Z2204,(R Z6440 u83 83),Z2204,Z2204⟩,⟨Z3211,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z403,Z4342,(R (R Z7724 u89 89) u118 118),Z403⟩,⟨(R (R Z1515 u77 77) u89 89),Z5502,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2405 48),(R Z6735 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z695,Z4551,Z695,Z695⟩,⟨(R u96 Z1656 96),Z6005,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u100 Z2668 100),(R (R Z6865 u55 55) u119 119),(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3684,(R Z7326 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1045 21),Z4946,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6222 u74 74),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6988 u55 55) u89 89) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3878,(R Z7446 u77 77),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z262,Z4182,(R (R Z7587 u83 83) u89 89),Z262⟩,⟨Z1371,Z5257,Z1371,Z1371⟩,⟨Z2235,(R Z6532 u89 89),Z2235,Z2235⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7156,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z531,Z4386,(R Z7754 u118 118),Z531⟩,⟨(R u96 Z1547 96),Z5649,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2437 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3493,(R Z7254 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z749,Z4678,Z749,Z749⟩,⟨Z1755,(R Z6050 u83 83),Z1755,Z1755⟩,⟨Z2744,Z6894,Z2744,Z2744⟩,⟨Z3735,Z7359,Z3735,Z3735⟩⟩,⟨⟨(R u21 Z1101 21),Z5056,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2050 48),(R (R Z6295 u77 77) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,Z7024,Z3054,Z3054⟩,⟨Z3983,(R Z7471 u77 77),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4230,(R (R (R Z7619 u55 55) u83 83) u119 119),(R Z298 u69 69)⟩,⟨(R u32 Z1418 32),Z5309,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2274 112),Z6598,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3327,(R Z7181 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R Z563 u67 67),Z4450,(R (R (R Z7787 u55 55) u118 118) u119 119),(R Z563 u67 67)⟩,⟨(R u32 Z1580 32),Z5738,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2482 112),(R Z6787 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3525,(R Z7282 u74 74),Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4740,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1853 100),(R Z6114 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2924 113),(R Z6921 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3793,(R (R Z7393 u55 55) u119 119),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5089,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2113,(R Z6338 u77 77),Z2113,Z2113⟩,⟨Z3105,(R Z7050 u74 74),Z3105,Z3105⟩,⟨Z4046,(R (R Z7492 u82 82) u83 83),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4282,(R Z7698 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5441,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2338 101),(R Z6684 u118 118),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3394,(R (R Z7201 u74 74) u77 77),Z3394,Z3394⟩⟩,⟨⟨Z626,Z4510,(R (R (R Z7833 u55 55) u118 118) u119 119),Z626⟩,⟨(R u32 Z1633 32),Z5870,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2519 113),(R Z6815 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,(R Z7305 u77 77),Z3618,Z3618⟩⟩,⟨⟨Z993,Z4854,Z993,Z993⟩,⟨(R u101 Z1900 101),(R (R Z6178 u74 74) u82 82),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2988,(R (R Z6948 u82 82) u89 89),Z2988,Z2988⟩,⟨Z3858,(R (R Z7416 u77 77) u83 83),Z3858,Z3858⟩⟩,⟨⟨(R u96 Z1232 96),Z5144,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2158,(R Z6380 u82 82),Z2158,Z2158⟩,⟨Z3154,(R Z7085 u82 82),Z3154,Z3154⟩,⟨Z4090,(R (R Z7526 u82 82) u118 118),Z4090,Z4090⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28940 ok28940)
